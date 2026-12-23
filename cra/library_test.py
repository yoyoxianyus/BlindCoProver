"""New synthetic targets only after library freeze. No teacher client in the execution path."""

import argparse
import json
import os
import random
import re
import secrets
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from http.client import HTTPException

from .api_controls import control
from .api_transfer import generate
from .checker import check, compile_ec
from .library import HEAD, OUT, materials
from .local_score import guard
from .prompt import bodies, build
from .providers import LOCAL, deepseek
from .run import write
from .tasks import sha

PRIVATE = LOCAL / "library"


def make(i, tag):
    t = generate(3 + i % 2, tag)
    assert t.prefix.startswith(HEAD)
    _, _, hist, _, _, seen = list(
        dict.fromkeys(re.findall(r"\bv[0-9a-f]{6}\b", t.prefix))
    )
    old = f"{hist} <- {seen} :: {hist};"
    extra = f"publish {hist} {seen}"
    new = (
        f"{hist} <- {extra} :: {seen} :: {hist};"
        if i < 2
        else f"{hist} <- {seen} :: {extra} :: {hist};"
    )
    assert old in t.prefix
    return replace(t, name=str(i), prefix=t.prefix.replace(old, new), split="library")


def artifacts():
    file = OUT / "frozen.json"
    raw = file.read_text()
    pack = json.loads(raw)
    assert pack["plan"] == sha((OUT / "plan.md").read_text())
    hints = materials()
    assert [sha(x) for x in hints] == [x["material"] for x in pack["sources"]]
    keys = json.loads((PRIVATE / "inputs.json").read_text())
    assert keys["frozen"] == sha(raw)
    assert all(tag not in raw + "".join(hints) for tag in keys["seeds"])
    return keys, pack, hints


def arm(t, k, pack, hints):
    lib = pack["sources"][k // 2]["library"] if k % 2 else {}
    if lib:
        # Only proved auxiliary declarations. The task prompt strips proof bodies.
        prefix = HEAD + "\n".join(lib.values()) + "\n" + t.prefix[len(HEAD) :]
        t = replace(t, prefix=prefix)
    return t, hints[k // 2]


def preflight():
    guard()
    PRIVATE.mkdir(exist_ok=True, parents=True, mode=0o700)
    cfg = PRIVATE / "inputs.json"
    if not cfg.exists():
        assert not (OUT / "manifest.json").exists()
        write(
            cfg,
            {
                "frozen": sha((OUT / "frozen.json").read_text()),
                "seeds": [secrets.token_hex(12) for _ in range(4)],
            },
        )
    keys, pack, hints = artifacts()
    records = []
    for i, tag in enumerate(keys["seeds"]):
        t = make(i, tag)
        good = check(t, control(t, 3), True)
        row = {
            "id": i,
            "target": t.fingerprint,
            "positive": good["ok"],
            "positive_hash": good.get("sha256"),
            "groups": [],
        }
        print(i, good["ok"], flush=True)
        for k in range(4):
            task, hint = arm(t, k, pack, hints)
            empty, msg = compile_ec(task.render(""))
            assert not empty and "incomplete proof" in msg
            row["groups"].append(
                {
                    "context": task.fingerprint,
                    "query": sha(build(task, hint)),
                    "empty_rejected": True,
                }
            )
        records.append(row)
    write(OUT / "manifest.json", {"frozen": keys["frozen"], "records": records})


def fetch():
    keys, pack, hints = artifacts()
    manifest = json.loads((OUT / "manifest.json").read_text())
    assert manifest["frozen"] == keys["frozen"]
    jobs = [(i, k) for i in range(4) for k in range(4)]
    random.Random(415).shuffle(jobs)

    def one(job):
        i, k = job
        path = PRIVATE / f"{k}-{i}.json"
        if path.exists():
            return
        t, hint = arm(make(i, keys["seeds"][i]), k, pack, hints)
        q = build(t, hint)
        expected = manifest["records"][i]["groups"][k]
        assert expected["context"] == t.fingerprint and expected["query"] == sha(q)
        now = time.monotonic()
        try:
            text, meta = deepseek(q, f"library/{k}/{i}/0")
        except (HTTPException, OSError, ValueError, RuntimeError) as e:
            print("failed", k, i, type(e).__name__, flush=True)
            return
        rec = dict(
            task=str(i),
            arm=f"X{k}",
            round=0,
            prompt_hash=sha(q),
            source_hash=t.fingerprint,
            seconds=round(time.monotonic() - now, 3),
            candidates=bodies(text),
            **meta,
        )
        write(path, rec)
        print("received", k, i, flush=True)

    with ThreadPoolExecutor(16) as executor:
        list(executor.map(one, jobs))


if __name__ == "__main__":
    os.umask(0o077)
    ap = argparse.ArgumentParser()
    ap.add_argument("--paid-synthetic", action="store_true")
    fetch() if ap.parse_args().paid_synthetic else preflight()
