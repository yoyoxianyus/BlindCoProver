"""Show paired A, B, D and E immediately after primary data close."""

from collections import Counter

from .live import LOG, OUT, freeze, read, sha, write
from .live_audit import cost
from .live_play import stage
from .live_policy import row
from .live_reference import interrupted, trajectory
from .live_stats import choices, compare, exact_random, gcr


def primary(part):
    tasks = {k: t for k, t in freeze().items() if t.split == part}
    lock = read(OUT / "decisions.json")
    assert lock["policies"] == sha((OUT / "policies.json").read_text())
    pol = read(OUT / "policies.json")["fitted"]
    rows = {k: row(k, t) for k, t in tasks.items()}
    trajectories = {k: trajectory(k, "ref") for k in tasks}
    if any(not rr for rr in trajectories.values()):
        raise FileNotFoundError("reference")
    actions = {k: choices(r, pol) for k, r in rows.items()}
    selected = {"A": "N", "B": "L", "B-structure": "S", "D": "live_joint"}
    table = {
        a: {
            k: r["passed"][actions[k][m] if r["eligible"] else "N"]
            for k, r in rows.items()
        }
        for a, m in selected.items()
    }
    table["E"] = {k: rr[-1]["passed"] for k, rr in trajectories.items()}
    scores = {a: sum(v.values()) for a, v in table.items()}
    results = {
        "scores": scores,
        "pairs": {
            x + "-" + y: compare(table[x], table[y])
            for x, y in [
                ("B", "A"),
                ("B-structure", "A"),
                ("D", "A"),
                ("D", "B"),
                ("D", "B-structure"),
                ("D", "E"),
            ]
        },
        "routes": {
            a: dict(Counter(a0[m] for a0 in actions.values()))
            for a, m in selected.items()
        },
        "gap": {a: gcr(num, scores["A"], scores["E"]) for a, num in scores.items()},
        "timed": [k for k, rr in trajectories.items() if interrupted(rr)],
        "random": exact_random(rows, {k: v["live_joint"] for k, v in actions.items()}),
        "first": sum(not r["eligible"] and r["passed"]["N"] for r in rows.values()),
        "amount": {
            name: sum(
                cost(read(LOG / k / "first.json"))
                + (cost(read(LOG / k / (stage(z[m]) + ".json"))) if z[m] != "-" else 0)
                for k, z in actions.items()
            )
            for name, m in selected.items()
        },
    }
    write(OUT / (part + "-primary.json"), results)
    print(
        part, scores, results["routes"]["D"], "timed", len(results["timed"]), flush=True
    )


if __name__ == "__main__":
    import time

    parts = ["test", "holdout"]
    while parts:
        for p in parts[:]:
            try:
                primary(p)
            except FileNotFoundError:
                continue
            parts.remove(p)
        if parts:
            time.sleep(5)
