"""Local-only request integrity checks, usage and cumulative ledger reconciliation."""

import csv
import json
import statistics
from collections import defaultdict

from .live import ASTRA, FLASH, LOG, OUT, build, feedback, freeze, read, sha, write
from .live_cover import DIR, QUESTION
from .live_play import advice
from .live_query import payload
from .providers import CAP, LEDGER
from .tasks import ROOT


def cost(r):
    u = r.get("usage", {})
    if not u or r["model"] != FLASH:
        return 0.0
    return (
        u["prompt_cache_hit_tokens"] * 0.04
        + u["prompt_cache_miss_tokens"] * 2
        + 8 * u["completion_tokens"]
    ) / 1e6


def tokens(r):
    u = r.get("usage", {})
    if not u:
        return None
    return (
        u["reasoning_output_tokens"]
        if r["model"] == ASTRA
        else u["completion_tokens_details"]["reasoning_tokens"]
    )


def metrics():
    log = []
    amounts = {}
    classes = defaultdict(list)
    records = freeze()

    def add(k, s, r):
        gpt = s.startswith(("ref", "ask", "extended", "cover"))
        if "usage" in r:
            assert r["model"] == (ASTRA if gpt else FLASH)
            assert r["effort"] == "high"
            if not gpt:
                assert (
                    r["max_tokens"] == 393216
                    and r["reasoning_effort"] == "high"
                    and r["thinking"] == "enabled"
                )
                amounts["live/" + k + "/" + s] = r["usage"]
        classes[s].append(r)
        log.append(
            {
                "key": k,
                "stage": s,
                "model": ASTRA if gpt else FLASH,
                "effort": r["effort"],
                "failure": r.get("failed", ""),
                "truncation": r.get("finish") == "length",
                "seconds": r["seconds"],
                "reasoning_tokens": tokens(r),
                "input": r.get("usage", {}).get(
                    "input_tokens", r.get("usage", {}).get("prompt_tokens")
                ),
                "output": r.get("usage", {}).get(
                    "output_tokens", r.get("usage", {}).get("completion_tokens")
                ),
                "prompt": r.get("prompt_hash", r.get("digest", r.get("hash"))),
                "cny": round(cost(r), 8) if not gpt else None,
            }
        )

    for f in sorted(DIR.glob("*.json")):
        r = read(f)
        assert r["question"] == QUESTION and sha(QUESTION) == r["digest"]
        add(f.stem, "cover", r)
    for i, (k, t) in enumerate(records.items()):
        d = LOG / k
        f = read(d / "first.json")
        for path in sorted(d.glob("*.json")):
            s = path.stem
            r = read(path)
            add(k, s, r)
            if s.startswith("ask"):
                q, _ = payload(t, f, s[-1], legacy=True)
                assert r["hash"] == sha(q) and r["query"] == q
                continue
            assert r["source_hash"] == t.fingerprint
            if s in ("A", "B"):
                continue  # retired slot pilot, only billed
            if s in ("first", "ref1", "extended1"):
                q = build(t)
            elif s in ("ref2", "extended2"):
                q = build(t, feedback=feedback(read(d / (s[:-1] + "1.json"))))
            else:
                q = build(t, advice(t, k, f, s[-1], i), feedback(f))
            assert sha(q) == r["prompt_hash"], (k, s)
            assert "checks" in r
            assert len(r["candidates"]) <= 3
            for b, c in zip(r["candidates"], r["checks"]):
                if "sha256" in c:
                    assert sha(t.render(b)) == c["sha256"]
            if r["rank"]:
                assert r["checks"][-1]["ok"] and r["rank"] == len(r["checks"])
                assert r["checks"][-1]["sha256"] == r["replay"]["sha256"]
                assert r["passed"] == r["replay"]["ok"]
            else:
                assert not r["passed"] and not any(c["ok"] for c in r["checks"])
    with (OUT / "usage.csv").open("w", newline="") as h:
        w = csv.DictWriter(h, fieldnames=list(log[0]))
        w.writeheader()
        w.writerows(log)
    stats = {}
    for s, rs in classes.items():
        ts = [tokens(x) for x in rs if tokens(x) is not None]
        stats[s] = {
            "n": len(rs),
            "received": len(ts),
            "failed": sum(bool(x.get("failed")) for x in rs),
            "truncated": sum(x.get("finish") == "length" for x in rs),
            "median": statistics.median(ts) if ts else None,
            "reasoning": sum(ts),
            "total": round(sum(cost(x) for x in rs), 6),
            "check_timeouts": sum(
                c["message"] == "Checker timeout"
                for x in rs
                for c in x.get("checks", [])
                + ([x["replay"]] if x.get("replay") else [])
            ),
        }
    write(OUT / "usage.json", stats)
    return amounts, stats


def budget(amounts, stats):
    old = read(ROOT / "reports/followup/budget.json")
    v = {x["id"]: x for x in map(json.loads, LEDGER.read_text().splitlines())}
    new = [r for r in v.values() if r["label"].startswith("live/")]
    recs = [r for r in new if r["state"] == "complete"]
    assert len(recs) == len(amounts)
    assert all(amounts[r["label"]] == r["usage"] for r in recs)
    unknown = [r for r in new if r["state"] == "reserved"]
    prev = sum(x["cny_upper"] for x in v.values() if not x["label"].startswith("live/"))
    assert abs(prev - old["peak_no_cache"]) < 1e-5
    high = sum(x["cny_upper"] for x in v.values())
    total = sum(x["total"] for x in stats.values())
    max_unknown = sum(x["cny_upper"] for x in unknown)
    assert high <= CAP
    summary = {
        "previous_estimate": old["cumulative"],
        "previous_unconfirmed": old["unconfirmed_max"],
        "receipts": len(recs),
        "live_estimate": round(total, 6),
        "live_unconfirmed": [
            {"label": x["label"], "upper": x["cny_upper"]} for x in unknown
        ],
        "live_unconfirmed_max": round(max_unknown, 6),
        "cumulative": round(old["cumulative"] + total, 6),
        "peak_including_all_reserves": round(high, 6),
        "cap": CAP,
        "conservative_remaining": round(CAP - high, 6),
    }
    print(summary)
    write(OUT / "budget.json", summary)


if __name__ == "__main__":
    budget(*metrics())
