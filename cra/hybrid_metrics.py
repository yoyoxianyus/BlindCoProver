"""Summarize the released receipts. No access to private files or credentials."""

import csv
import json

from .followup import OUT, get_tokens, price
from .tasks import ROOT


def main():
    rows = []
    for kind in ["api", "library"]:
        for path in sorted((ROOT / "reports" / kind / "evidence").glob("*.json")):
            record = json.loads(path.read_text())
            for r in record.get("attempts", [record]):
                checked = r["checks"]
                ok = any(x["ok"] if isinstance(x, dict) else x for x in checked)
                rows.append(
                    {
                        "group": r["arm"],
                        "task": r["task"],
                        "request": r["round"] + 1,
                        "model": r["model"],
                        "effort": r["reasoning_effort"],
                        "thinking": r["thinking"],
                        "limit": r["max_tokens"],
                        "input": r["usage"]["prompt_tokens"],
                        "reasoning": get_tokens(r),
                        "output": r["usage"]["completion_tokens"],
                        "finish": r["finish"],
                        "seconds": r["seconds"],
                        "cost_cny": round(price(r), 8),
                        "checked": len(checked),
                        "initial_check": ok,
                        "verified": ok and record["passed"],
                        "source_hash": r["source_hash"],
                        "prompt_hash": r["prompt_hash"],
                    }
                )
    with (OUT / "hybrid.csv").open("w", newline="") as file:
        w = csv.DictWriter(file, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    print(len(rows), sum(x["verified"] for x in rows))


if __name__ == "__main__":
    main()
