"""Paired bounded search over public EasyCrypt problems."""

import argparse
import json
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from functools import partial
from pathlib import Path

from .prompt import bodies, build
from .providers import codex, deepseek
from .tasks import ROOT, sha, tasks


def write(f, data):
    f.parent.mkdir(parents=True, exist_ok=True)
    # Concurrent public experiment workers can initialize the same frozen manifest.
    with tempfile.NamedTemporaryFile(
        mode="w", dir=f.parent, prefix=".pending-", delete=False
    ) as tmp:
        tmp.write(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    Path(tmp.name).replace(f)


def solve(t, arm, skill, prepare=False):
    dest = ROOT / "results" / t.split / arm / t.name
    reply = {
        "P": partial(deepseek, model="deepseek-v4-pro"),
        "D": codex,
        "L": partial(codex, model="gpt-6.1-sol"),
        "H": partial(deepseek, high=True),
        "R": partial(deepseek, model="deepseek-v4-pro", high=True),
        "S": partial(codex, model="gpt-6.1-astra"),
        "I": partial(deepseek, high=True),
        "V": partial(deepseek, model="deepseek-v4-pro"),
        "E": partial(codex, model="gpt-6.2-astra"),
    }.get(arm, deepseek)
    feedback = ""
    attempts = []
    for i in range(2):
        prompt = build(t, skill, feedback)
        f = dest / f"{i}.json"
        if not f.exists():
            if t.split in {"test", "val", "train"} and arm in "ABCPHRI":
                raise RuntimeError(
                    "Historical settings retired. Use U (Flash), V (Pro), or W (Flash with skill B)."
                )
            start = time.monotonic()
            try:
                answer, meta = reply(prompt, f"{t.split}/{arm}/{t.name}/{i}")
            except (TimeoutError, subprocess.TimeoutExpired):
                answer, meta = "", {"timeout": True}
            data = dict(
                task=t.name,
                source_hash=t.fingerprint,
                arm=arm,
                round=i,
                prompt_hash=sha(prompt),
                seconds=round(time.monotonic() - start, 3),
                candidates=bodies(answer),
                **meta,
            )
            write(f, data)
        data = json.loads(f.read_text())
        if data["prompt_hash"] != sha(prompt) or data["source_hash"] != t.fingerprint:
            raise ValueError("task or prompt drift " + str(f))
        if prepare:
            return "prepared"
        from .checker import check

        if "checks" not in data:
            data["checks"] = []
            for body in data["candidates"]:
                result = check(t, body)
                data["checks"].append(result)
                if result["ok"]:
                    break
            write(f, data)
        for body, r in zip(data["candidates"], data["checks"]):
            attempts.append((body, r))
            if r["ok"]:
                return f"pass@{len(attempts)}"
        feedback = "\n".join(
            (b[:1600] + "\n" + r["message"][:900]) for b, r in attempts
        )
    return "failed"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("split", choices=("train", "val", "test"))
    ap.add_argument("arm", choices=list("ABCDEPLHRSIUVW"))
    ap.add_argument("-j", type=int, default=3)
    ap.add_argument("--prepare", action="store_true")
    ap.add_argument(
        "--paid",
        action="store_true",
        required=True,
        help="Use API or subscription quota",
    )
    a = ap.parse_args()
    skill = (
        ""
        if a.arm in "ADELHRSUV"
        else (
            ROOT / ("skills/B.txt" if a.arm in "IW" else f"skills/{a.arm}.txt")
        ).read_text()
    )
    ts = tasks(a.split)
    valid = json.loads((ROOT / "protocol.json").read_text())["eligible"]
    for t in ts:
        if valid.get(t.name) != t.fingerprint:
            raise RuntimeError("Locked task mismatch: " + t.name)
    with ThreadPoolExecutor(max_workers=a.j) as pool:
        fs = {pool.submit(solve, t, a.arm, skill, a.prepare): t for t in ts}
        failures = 0
        for f in as_completed(fs):
            try:
                print(fs[f].name, f.result(), flush=True)
            except (
                ValueError,
                OSError,
                RuntimeError,
                KeyError,
                subprocess.SubprocessError,
            ) as e:
                failures += 1
                print(fs[f].name, type(e).__name__, str(e)[:220], flush=True)
        if failures:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
