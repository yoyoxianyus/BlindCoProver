"""Nested development budgets for the next cycle. Does not invoke a model."""

import json
import re
from collections import Counter, defaultdict
from pathlib import Path

from .pool import BASE, GROUPS, OUT, candidates, clean, write
from .tasks import SPLITS, sha, tasks


def dependencies(pairs):
    units = {p.stem: p for p in BASE.rglob("*.ec*") if p.suffix in {".ec", ".eca"}}

    def refs(s):
        return {
            x
            for m in re.findall(r"\brequire\s+(?:import\s+)?([^.;]+)\.", s)
            for x in m.split()
            if x in units
        }

    dep = {k: refs(clean(p.read_text())) for k, p in units.items()}

    def closure(s):
        a = refs(s)
        while True:
            b = a.union(*(dep[x] for x in a))
            if a == b:
                return a
            a = b

    blocked = {}
    for g in GROUPS:
        later = {
            Path(t.source).stem
            for t, p in pairs
            if list(GROUPS).index(t.split) > list(GROUPS).index(g)
        }
        for t, _ in pairs:
            if t.split != g:
                continue
            cross = closure(t.prompt) & later
            if cross:
                blocked[t.fingerprint] = sorted(cross)
    return blocked


def balanced(rows, salt):
    byfile = defaultdict(list)
    for row in rows:
        byfile[row["source"]].append(row)
    for key in byfile:
        byfile[key].sort(key=lambda x: sha(salt + x["hash"]))
    names = sorted(byfile, key=lambda x: sha(salt + x))
    result = []
    for i in range(max(map(len, byfile.values()), default=0)):
        result.extend(byfile[key][i] for key in names if len(byfile[key]) > i)
    return result


def select(pairs, verified, seed):
    banned = dependencies(pairs)
    used_scripts = {
        sha(re.sub(r"\s+", "", t.reference)) for sp in SPLITS for t in tasks(sp)
    }
    used_goals = {
        sha(re.sub(r"\s+", "", t.goal.split(":", 1)[-1]))
        for sp in SPLITS
        for t in tasks(sp)
    }
    kept = defaultdict(list)
    exclusions = Counter()
    for group in reversed(GROUPS):
        for r in sorted(verified, key=lambda r: r["hash"]):
            if r["split"] != group or r["status"] not in ["verified", "duplicate"]:
                continue
            if r["hash"] in banned:
                exclusions["later_import"] += 1
                continue
            if r["proof_hash"] in used_scripts or r["goal_hash"] in used_goals:
                exclusions["repeat"] += 1
                continue
            used_scripts.add(r["proof_hash"])
            used_goals.add(r["goal_hash"])
            kept[group].append(r)
    profile = {
        k: {
            "n": len(v),
            "files": len({x["source"] for x in v}),
            "program": sum(x["program"] for x in v),
        }
        for k, v in kept.items()
    }
    print(profile, exclusions)
    pools = {}
    # Interleave 3 program logic items and 5 supporting math items per 8.
    for group, items in kept.items():
        pick = lambda x: {k: x[k] for k in ("source", "name", "hash", "program")}
        if group == "dev":
            a, b = [
                balanced([r for r in items if r["program"] == flag], seed)
                for flag in (True, False)
            ]
            order = []
            for i in range(16):
                order += a[i * 3 : i * 3 + 3] + b[i * 5 : i * 5 + 5]
            order += a[48:] + b[80:]
            pools[group] = [pick(x) for x in order[:128]]
        else:
            pools[group] = [
                pick(x)
                for x in balanced(items, seed)[: (24 if group == "validation" else 32)]
            ]
    return {
        "seed": seed,
        "available": profile,
        "dropped": dict(exclusions),
        "pools": pools,
    }


def main():
    data = json.loads((OUT / "pool.json").read_text())
    pairs = list(candidates())
    result = select(pairs, data["rows"], "cra-2026-12-18")
    for name, rs in result["pools"].items():
        print(
            name,
            len(rs),
            sum(x["program"] for x in rs),
            len({x["source"] for x in rs}),
        )
    write(OUT / "next-split.json", result)


if __name__ == "__main__":
    main()
