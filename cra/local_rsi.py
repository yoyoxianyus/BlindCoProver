"""Four-round, verifier-evaluated tactic repair. No calls to remote models."""

import json
from concurrent.futures import ThreadPoolExecutor

from .checker import check
from .local_score import GROUPS, MASK, WORDS, guard
from .public_pack import OUT, sample
from .run import write


def choose(row, mode, rules=(), memory=()):
    scores = list(row[mode])
    for condition, word, bias in rules:
        if condition in row["attrs"]:
            scores[WORDS.index(word)] += bias
    if memory:

        def sim(e):
            a, b = set(row["attrs"]), set(e["attrs"])
            return len(a & b) / len(a | b)

        e = max(memory, key=sim)
        scores[WORDS.index(e["target"])] += 4 * sim(e)
    return WORDS[max(range(len(scores)), key=scores.__getitem__)]


def update(train, val, mode, iterative):
    rules = []
    archive = []

    def objective(rs):
        return sum(choose(v, mode, rs) == v["target"] for v in val)

    pool = []
    for r in range(4):
        block = (
            train[r * len(train) // 4 : (r + 1) * len(train) // 4]
            if iterative
            else train
        )
        if iterative or r == 0:
            errors = [e for e in block if choose(e, mode, rules) != e["target"]]
            pool = sorted(
                {
                    (f, e["target"], b)
                    for e in errors
                    for f in e["attrs"]
                    for b in (1, 4, 12)
                }
            )
        best = None
        before = score = objective(rules)
        for mut in pool:
            if mut in rules:
                continue
            candidate = objective(rules + [mut])
            if candidate > score:
                score = candidate
                best = mut
        if best:
            rules.append(best)
        archive.append(
            {
                "round": r + 1,
                "examples": [e["name"] for e in block],
                "num_candidates": len(pool),
                "before": before,
                "after": score,
                "accepted": best,
            }
        )
    return rules, archive


def main(OUT=OUT):
    guard()
    raw = json.loads((OUT / "scores.json").read_text())
    assert raw["words"] == WORDS
    data = raw["groups"]
    assert all(len(data[g]) == n for g, n in GROUPS.items())
    dev, val = data["dev"], data["validation"]
    archive = {}
    policies = {}
    for mode in ("plain", "guided"):
        policies[mode] = (mode, [], [])
        for n in (8, 16, 32):
            policies[f"{mode}-retrieve-{n}"] = (mode, [], dev[:n])
            for variant in ("batch", "rsi"):
                rs, log = update(dev[:n], val, mode, variant == "rsi")
                label = f"{mode}-{variant}-{n}"
                archive[label] = {"rules": rs, "history": log}
                policies[label] = (mode, rs, [])
    write(OUT / "archive.json", archive)
    # Test labels are not used to choose a policy or update it.
    tests = data["holdout"]
    predictions = {k: [choose(x, *p) for x in tests] for k, p in policies.items()}
    write(OUT / "predictions.json", predictions)
    tasks = list(sample("holdout", GROUPS["holdout"]))
    assert [t.fingerprint for t in tasks] == [t["hash"] for t in tests]
    jobs = sorted(
        {(i, y) for guesses in predictions.values() for i, y in enumerate(guesses)}
    )

    def replay(pair):
        i, y = pair
        t = tasks[i]
        return check(t, MASK.sub(y, t.reference, count=1), replay=True)

    with ThreadPoolExecutor(3) as pool:
        checks = dict(zip(jobs, pool.map(replay, jobs)))
    write(
        OUT / "repair-checks.json",
        [{"i": i, "word": w, "result": v} for (i, w), v in checks.items()],
    )
    scores = {}
    for name, guesses in predictions.items():
        solved = [i for i, y in enumerate(guesses) if checks[i, y]["ok"]]
        exact = [i for i, y in enumerate(guesses) if y == tests[i]["target"]]
        scores[name] = {
            "pass_count": len(solved),
            "exact": len(exact),
            "verified_indices": solved,
        }
    write(OUT / "repair-results.json", scores)
    print({k: (v["pass_count"], v["exact"]) for k, v in scores.items()})


if __name__ == "__main__":
    main()
