"""Recreate summary tables without a key or API access."""

import csv
import json

from .replay import ARMS
from .run import write
from .tasks import ROOT, tasks


def main():
    out = ROOT / "reports"
    data = json.loads((out / "replay.json").read_text())
    arms = ARMS["test"]
    cols = list("ABCDEP")
    ts = tasks("test")
    by_arm = {a: {t.name: data["test/" + a + "/" + t.name] for t in ts} for a in arms}
    rows = {}
    for a, obligations in by_arm.items():
        items = list(obligations.values())
        rows[a] = {
            "verified": sum(v["passed"] for v in items),
            "round1": sum(v["passed"] and v["rank"] <= 3 for v in items),
            "first_candidate": sum(v["passed"] and v["rank"] == 1 for v in items),
            **{
                k: round(sum(v[k] for v in items), 6)
                for k in (
                    "requests",
                    "checks",
                    "timeouts",
                    "truncated",
                    "input",
                    "output",
                    "cny_upper",
                )
            },
        }
        if a in "DE":
            rows[a]["cny_upper"] = None
    pairs = {}
    for a, b in ("BA", "CA", "CB", "BD", "BE", "DE", "PB"):
        diff = lambda x, y: [
            t.name
            for t in ts
            if by_arm[x][t.name]["passed"] and not by_arm[y][t.name]["passed"]
        ]
        pairs[a + "-" + b] = {"gained": diff(a, b), "lost": diff(b, a)}
    groups = {}
    for source in sorted({t.source for t in ts}):
        group = [t.name for t in ts if t.source == source]
        groups[source] = dict(
            n=len(group),
            **{a: sum(by_arm[a][i]["passed"] for i in group) for a in cols},
        )
    write(
        out / "summary.json",
        {"n": len(ts), "arms": rows, "paired": pairs, "groups": groups},
    )
    with (out / "matrix.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["Source", "Lemma"] + cols)
        for t in ts:
            row = [by_arm[a][t.name] for a in cols]
            writer.writerow(
                [t.source, t.name] + [v["rank"] if v["passed"] else "-" for v in row]
            )
    print(rows)
    print(groups)


if __name__ == "__main__":
    main()
