"""Reconcile all usage receipts without exposing keys, tracking IDs or balances."""

import json

from .followup import OUT, entries, price, tasks
from .providers import CAP, LEDGER
from .run import write
from .tasks import ROOT


def main():
    initial = json.loads((ROOT / "reports/budget.json").read_text())
    ledger = {r["id"]: r for r in map(json.loads, LEDGER.read_text().splitlines())}
    # This reproduces the frozen pre-live ledger. The live audit adds the new experiment.
    ledger = {k: v for k, v in ledger.items() if not v["label"].startswith("live/")}
    # Lost responses may still be billed. Never release their peak-rate reservations.
    unmatched = [x for x in ledger.values() if x["state"] == "reserved"]
    settled = [x for x in ledger.values() if x["state"] == "complete"]
    assert len(settled) + len(unmatched) == len(ledger)
    followup = {}
    for arm in "HRIUVW":
        calls = [
            (x["label"], x) for x in settled if x["label"].startswith(f"test/{arm}/")
        ]
        files = [x for t in tasks("test") for x in entries("test", arm, t)]
        byid = {f"test/{arm}/{x['task']}/{x['round']}": x for x in files}
        assert len(byid) == len(calls) and all(
            byid[k]["usage"] == x["usage"] for k, x in calls
        )
        followup[arm] = {
            "requests": len(calls),
            "price_cny": round(sum(price(x) for x in files), 8),
            "tokens": sum(x["usage"]["total_tokens"] for x in files),
        }
    for fam, prefix, k in [("api", "D", i) for i in range(3)] + [
        ("library", "X", i) for i in range(4)
    ]:
        calls = {x["label"]: x for x in settled if x["label"].startswith(f"{fam}/{k}/")}
        files = [
            x
            for f in (ROOT / "reports" / fam / "evidence").glob(f"{k}-*.json")
            for rec in [json.loads(f.read_text())]
            for x in (rec["attempts"] if fam == "api" else [rec])
        ]
        assert len(files) == len(calls)
        assert all(
            calls[f"{fam}/{k}/{x['task']}/{x['round']}"]["usage"] == x["usage"]
            for x in files
        )
        followup[prefix + str(k)] = {
            "requests": len(files),
            "price_cny": round(sum(price(x) for x in files), 8),
            "tokens": sum(x["usage"]["total_tokens"] for x in files),
        }
    assert len(settled) == 280 + sum(v["requests"] for v in followup.values())
    now = sum(v["price_cny"] for v in followup.values())
    total = initial["estimate"] + now
    upper = sum(x["cny_upper"] for x in ledger.values())
    uncertain = sum(x["cny_upper"] for x in unmatched)
    assert total + uncertain <= upper <= CAP
    result = {
        "initial": initial["estimate"],
        "new": followup,
        "new_spend": round(now, 6),
        "cumulative": round(total, 6),
        "peak_no_cache": round(upper, 6),
        "budget": CAP,
        "unconfirmed": [
            {"label": x["label"], "max_cny": x["cny_upper"]} for x in unmatched
        ],
        "unconfirmed_max": round(uncertain, 6),
        "estimate_with_reserves": round(total + uncertain, 6),
        "remaining_after_peak_reserves": round(CAP - upper, 6),
    }
    print(result)
    write(OUT / "budget.json", result)


if __name__ == "__main__":
    main()
