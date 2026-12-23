"""Fixed public splits, fresh DeepSeek first turns and independent Astra runs."""

import argparse
import json
import random
import subprocess
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from http.client import HTTPException

from .checker import check
from .prompt import bodies, build
from .providers import ASTRA, FLASH, codex, deepseek
from .public_pack import sample
from .run import write
from .tasks import ROOT, sha, tasks

OUT = ROOT / "reports/live"
LOG = ROOT / "results/live"
SPLITS = {"dev": 24, "validation": 8, "test": 28, "holdout": 12}
VERIFY = threading.Semaphore(2)


def read(path):
    return json.loads(path.read_text())


def items():
    return {
        f"{s}/{i:02d}": t
        for s, n in SPLITS.items()
        for i, t in enumerate(tasks(s) if s == "test" else sample(s, n))
    }


def freeze():
    records = items()
    expected = read(ROOT / "protocol.json")["eligible"]
    assert all(
        t.fingerprint == expected[t.name] for t in records.values() if t.split == "test"
    )
    sets = [{t.source for t in records.values() if t.split == s} for s in SPLITS]
    assert len(set.union(*sets)) == sum(map(len, sets))
    assert len({t.fingerprint for t in records.values()}) == sum(SPLITS.values())
    plan = {
        "protocol": sha((OUT / "plan.md").read_text()),
        "tasks": {
            k: {"name": t.name, "file": t.source, "hash": t.fingerprint}
            for k, t in records.items()
        },
    }
    path = OUT / "manifest.json"
    if path.exists():
        assert plan == read(path)
    else:
        write(path, plan)
    return records


def request_once(q, label, gpt):
    start = time.monotonic()
    errors = []
    for j in range(2):
        try:
            text, meta = (
                codex(q, label, timeout=600 if "/extended" in label else 145)
                if gpt
                else deepseek(q, "live/" + label)
            )
            assert meta["model"] == (ASTRA if gpt else FLASH)
            return text, {
                **meta,
                "effort": "high",
                "seconds": round(time.monotonic() - start, 3),
                "transport": errors,
            }
        except (
            OSError,
            HTTPException,
            ValueError,
            subprocess.TimeoutExpired,
            RuntimeError,
        ) as e:
            errors.append(type(e).__name__)
            print("unreturned", label, type(e).__name__, flush=True)
            if isinstance(e, (RuntimeError, subprocess.TimeoutExpired)):
                break
            if j == 0:
                time.sleep(2)
    return "", {
        "effort": "high",
        "failed": True,
        "transport": errors,
        "seconds": round(time.monotonic() - start, 3),
    }


def feedback(r):
    return "\n".join(
        b[:1600] + "\n" + c["message"][:900]
        for b, c in zip(r["candidates"], r["checks"])
    )


def attempt(t, k, stage, q, gpt=False):
    path = LOG / k / (stage + ".json")
    if not path.exists():
        text, meta = request_once(q, k + "/" + stage, gpt)
        write(
            path,
            {
                "prompt_hash": sha(q),
                "source_hash": t.fingerprint,
                "candidates": bodies(text),
                **meta,
            },
        )
    r = read(path)
    assert r["prompt_hash"] == sha(q) and r["source_hash"] == t.fingerprint
    if "checks" not in r:
        with VERIFY:
            r.update(checks=[], passed=False, rank=None)
            for rank, b in enumerate(r["candidates"], 1):
                x = check(t, b)
                r["checks"].append(x)
                if x["ok"]:
                    r["rank"] = rank
                    r["replay"] = check(t, b, True)
                    r["passed"] = r["replay"]["ok"]
                    break
            write(path, r)
    print("done", k, stage, flush=True)
    return r


def run(mode, jobs, splits):
    records = freeze()
    todo = [k for k in records if k.split("/")[0] in splits]
    random.Random(2347).shuffle(todo)

    def execute(k):
        t = records[k]
        gpt = mode == "reference"
        r = attempt(t, k, "ref1" if gpt else "first", build(t), gpt)
        if gpt and not r["rank"]:
            attempt(t, k, "ref2", build(t, feedback=feedback(r)), True)

    with ThreadPoolExecutor(jobs) as ex:
        list(ex.map(execute, todo))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["first", "reference"])
    ap.add_argument("--paid", action="store_true", required=True)
    ap.add_argument("-j", type=int, default=4)
    args = ap.parse_args()
    run(args.mode, args.j, ["test", "holdout"] if args.mode == "reference" else SPLITS)
