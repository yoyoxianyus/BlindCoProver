"""Audit prompts and hashes. Recheck successful targets in fresh directories, offline."""

import argparse
import json
from concurrent.futures import ThreadPoolExecutor

from .checker import check
from .evolve import entries, first
from .prompt import build
from .run import write
from .tasks import ROOT, SPLITS, sha, tasks

ARMS = {"test": "ABCDEP", "train": "A", "val": "ABC"}


def audit(job):
    t, arm, prior, locked = job
    rows = entries(t.split, arm, t)
    assert t.fingerprint == locked[t.name]
    if not rows or "checks" not in rows[-1]:
        return None
    if len(rows) == 1 and not any(c["ok"] for c in rows[0]["checks"]):
        return None
    key = t.split + "/" + arm + "/" + t.name
    skill = (
        ""
        if arm in "ADELHRSUV"
        else (
            ROOT / ("skills/B.txt" if arm in "IW" else f"skills/{arm}.txt")
        ).read_text()
    )
    assert len(rows) <= 2
    errors = []
    for i, row in enumerate(rows):
        assert (
            row["source_hash"] == t.fingerprint
            and row["round"] == i
            and row["task"] == t.name
            and row["arm"] == arm
        )
        assert sha(build(t, skill, "\n".join(errors))) == row["prompt_hash"], key
        assert 1 <= len(row["checks"]) <= len(row["candidates"]) <= 3
        for body, c in zip(row["candidates"], row["checks"]):
            if "sha256" in c:
                assert c["sha256"] == sha(t.render(body))
            errors.append(body[:1600] + "\n" + c["message"][:900])
    rank, b = first(rows)
    result = None
    if b:
        result = prior.get(key, {}).get("replay")
        if result:
            assert result["sha256"] == sha(t.render(b))
        else:
            result = check(t, b, replay=True)
    return key, {
        "rank": rank,
        "passed": bool(result and result["ok"]),
        "replay": result,
        "requests": len(rows),
        "timeouts": sum(bool(x.get("timeout")) for x in rows),
        "truncated": sum(x.get("finish") == "length" for x in rows),
        "checks": sum(len(x["checks"]) for x in rows),
        "source": t.source,
        "input": sum(
            x.get("usage", {}).get(
                "input_tokens", x.get("usage", {}).get("prompt_tokens", 0)
            )
            for x in rows
        ),
        "output": sum(
            x.get("usage", {}).get(
                "output_tokens", x.get("usage", {}).get("completion_tokens", 0)
            )
            for x in rows
        ),
        "cny_upper": round(sum(x.get("cny_upper", 0) for x in rows), 6),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--continue-run", action="store_true", help="resume an unfinished audit"
    )
    ap.add_argument("--out", default=".local/replay.json")
    args = ap.parse_args()
    f = ROOT / args.out
    saved = json.loads(f.read_text()) if args.continue_run and f.exists() else {}
    locked = json.loads((ROOT / "protocol.json").read_text())["eligible"]
    jobs = [
        (t, a, saved, locked)
        for sp in SPLITS
        for t in tasks(sp)
        if t.name in locked
        for a in ARMS[sp]
    ]
    results = {}
    with ThreadPoolExecutor(max_workers=2) as pool:
        for out in pool.map(audit, jobs):
            if out:
                k, data = out
                results[k] = data
                if data["rank"] and not data["passed"]:
                    print("replay failed", k, flush=True)
    write(f, results)
    for sp, arms in ARMS.items():
        for a in arms:
            xs = [v for k, v in results.items() if k.startswith(sp + "/" + a + "/")]
            print(sp, a, len(xs), sum(v["passed"] for v in xs))
    if len(results) != len(jobs):
        print("Incomplete", len(results), len(jobs))
        raise SystemExit(2)


if __name__ == "__main__":
    main()
