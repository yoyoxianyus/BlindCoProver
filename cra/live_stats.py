"""Paired off-policy scoring of frozen routes over measured public actions."""

import csv
import math
from collections import Counter

from .live import LOG, OUT, freeze, read, sha, write
from .live_cover import QUESTION
from .live_play import stage
from .live_policy import MODES, route, row
from .live_privacy import summarize
from .live_reference import interrupted, trajectory


def sign_p(w, l):
    n = w + l
    return min(1.0, 2 * sum(math.comb(n, i) for i in range(min(w, l) + 1)) / 2**n)


def compare(a, b):
    wins = [k for k in a if a[k] and not b[k]]
    losses = [k for k in a if b[k] and not a[k]]
    return {
        "wins": wins,
        "losses": losses,
        "delta": len(wins) - len(losses),
        "p": sign_p(len(wins), len(losses)),
    }


def gcr(v, n, r):
    return (v - n) / (r - n) if r > n else None


def choices(r, policies):
    d = {a: a for a in "NLSAB"}
    for m, pack in policies.items():
        on, h = route(pack["joint"]["policy"], r["attrs"])
        d[m + "_when"] = MODES[m][0] if on else "N"
        d[m + "_how"] = h
        for variant, item in pack.items():
            on, h = route(item["policy"], r["attrs"])
            d[m + "_" + variant] = h if on else "N"
    if not r["eligible"]:
        d = dict.fromkeys(d, "-")
    return d


def exact_random(rows, actions):
    # Assign the observed numbers of requests uniformly without replacement.
    cases = [r for r in rows.values() if r["eligible"]]
    if not cases:
        return {}
    mult = Counter(a for a in actions.values() if a != "-")
    levels = sorted(mult)
    cap = tuple(mult[a] for a in levels)
    hist = {(tuple(0 for a in levels), 0): 1}
    for r in cases:
        new = Counter()
        for (counts, w), ct in hist.items():
            for i, a in enumerate(levels):
                if counts[i] >= cap[i]:
                    continue
                nxt = list(counts)
                nxt[i] += 1
                new[(tuple(nxt), w + int(r["passed"][a]))] += ct
        hist = new
    denom = sum(hist.values())
    base = sum(r["passed"]["N"] for r in rows.values() if not r["eligible"])
    dist = {w + base: c / denom for (_, w), c in hist.items()}
    actual = sum(
        r["passed"][actions[k] if r["eligible"] else "N"] for k, r in rows.items()
    )
    return {
        "mean": sum(w * p for w, p in dist.items()),
        "at_least_observed": sum(p for w, p in dist.items() if w >= actual),
        "pmf": dist,
    }


def summary(part, allitems, policies, locked):
    records = {k: t for k, t in allitems.items() if t.split == part}
    rows = {k: row(k, t) for k, t in records.items()}
    refs = {}
    extended = {}
    failed = set()
    restricted = set()
    routes = {}
    for k, r in rows.items():
        loc = locked[k]
        assert loc["attrs"] == r["attrs"] and loc["eligible"] == r["eligible"]
        for m, p in policies.items():
            for x, e in p.items():
                assert list(route(e["policy"], r["attrs"])) == loc["actions"][m][x]
        routes[k] = choices(r, policies)
        rg = trajectory(k, "ref")
        re = trajectory(k, "extended") if interrupted(rg) else rg
        assert rg and re, k
        refs[k] = rg[-1]["passed"]
        extended[k] = re[-1]["passed"]
        if any(a.get("failed") for a in rg):
            failed.add(k)
        if any(a.get("failed") for a in re):
            restricted.add(k)
        files = ["first"] + (
            [stage(a) for a in "NLSAB"] + ["askL", "askS"] if r["eligible"] else []
        )
        if any(read(LOG / k / (a + ".json")).get("failed") for a in files):
            restricted.add(k)
    policies_list = list(next(iter(routes.values())))
    table = {
        name: {
            k: r["passed"][routes[k][name] if r["eligible"] else "N"]
            for k, r in rows.items()
        }
        for name in policies_list
    }
    table.update(Astra=refs, extended=extended)
    first = sum(not r["eligible"] and r["passed"]["N"] for r in rows.values())
    n = sum(table["N"].values())
    out = {
        "size": len(rows),
        "first_passed": first,
        "eligible": sum(r["eligible"] for r in rows.values()),
        "primary_missing": sorted(failed),
        "extended_incomplete_or_missing_action": sorted(restricted),
        "groups": {},
    }
    for name, vals in table.items():
        num = sum(vals.values())
        pairs = compare(vals, table["N"])
        files = {t.source for t in records.values()}
        delta = [
            sum(
                int(vals[k]) - int(table["N"][k])
                for k, t in records.items()
                if t.source != src
            )
            for src in files
        ]
        result = {
            "passed": num,
            "N": pairs,
            "gcr": gcr(num, n, sum(refs.values())),
            "gcr_extended": gcr(num, n, sum(extended.values())),
            "strict_n": len(rows) - len(restricted),
            "strict_solved": sum(x for k, x in vals.items() if k not in restricted),
            "leave_one_file_out_net": [min(delta), max(delta)],
        }
        if name in policies_list:
            a = {k: r[name] for k, r in routes.items()}
            fixed = name in ("A", "B") or name.startswith("fixed_")
            observed = {
                k: QUESTION
                if fixed
                else read(LOG / k / f"ask{x}.json")["query"]
                if x in ("L", "S")
                else ""
                for k, x in a.items()
            }
            risk = summarize(records, observed)
            if fixed:
                risk.update(
                    questions=1,
                    bytes=len(QUESTION.encode()),
                    unit="one shared broadcast across all splits",
                )
            result.update(actions=dict(Counter(a.values())), privacy=risk)
            if name.endswith("_joint"):
                result["random"] = exact_random(rows, a)
        out["groups"][name] = result
    out["contrasts"] = {
        f"{x}-{y}": compare(table[x], table[y])
        for m, (a, b) in MODES.items()
        for x, y in [
            (m + "_joint", a),
            (m + "_joint", b),
            (m + "_joint", m + "_when"),
            (m + "_joint", m + "_how"),
            (m + "_joint", m + "_batch"),
            (m + "_joint", "extended"),
            (m + "_joint", "Astra"),
        ]
    }
    out["matrix"] = {
        k: {
            "task": records[k].name,
            "source": records[k].source,
            "actions": routes[k],
            "passed": {a: v[k] for a, v in table.items()},
        }
        for k in records
    }
    return out


def main():
    allitems = freeze()
    p = OUT / "policies.json"
    policies = read(p)["fitted"]
    lock = read(OUT / "decisions.json")
    assert lock["policies"] == sha(p.read_text())
    report = {}
    matrix = []
    for part in ("test", "holdout"):
        data = summary(part, allitems, policies, lock["rows"])
        report[part] = data
        print(part, {k: v["passed"] for k, v in data["groups"].items()})
        for k, r in data["matrix"].items():
            matrix.append(
                {
                    "id": k,
                    "task": r["task"],
                    "file": r["source"],
                    **{a: int(y) for a, y in r["passed"].items()},
                    **{"route_" + a: y for a, y in r["actions"].items()},
                }
            )
    with (OUT / "matrix.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(matrix[0]))
        w.writeheader()
        w.writerows(matrix)
    write(OUT / "statistics.json", report)


if __name__ == "__main__":
    main()
