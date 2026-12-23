"""Fit two separate decision heads from verified development counterfactuals only."""

import copy
import json

from .live import LOG, OUT, freeze, read, sha, write
from .live_play import stage
from .live_query import category, fault

MODES = {"live": ("L", "S"), "fixed": ("A", "B")}
PENALTY = {"N": 0, "A": 3, "B": 3, "L": 3, "S": 9}


def features(t, r, *, legacy=False):
    return sorted(
        [
            "any",
            "goal=" + category(t),
            "error=" + fault(r, legacy=legacy),
            "context=" + ("long" if len(t.prompt) >= 2000 else "short"),
            "loop=" + str("while" in t.prompt),
            "smt=" + str("smt" in r["candidates"][0]),
        ]
    )


def route(policy, attrs):
    answers = {"how": policy["default"], "when": "yes"}
    for head in answers:
        for attr, value in policy[head]:
            if attr in attrs:
                answers[head] = value
    return answers["when"] == "yes", answers["how"]


def act(policy, attrs, head="when"):
    ask, method = route(policy, attrs)
    return method if ask or head == "how" else "N"


def score(rows, policy, head):
    actions = [act(policy, r["attrs"], head) for r in rows]
    return sum(100 * int(r["passed"][a]) - PENALTY[a] for r, a in zip(rows, actions))


def train(trainset, valset, mode, batch=False, gate=True):
    low, rich = MODES[mode]
    pol = {"default": low, "when": [], "how": []}
    history = []
    for i in range(4):
        data = trainset if batch else trainset[: 6 * (i + 1)]
        examples = [r for r in data if r["eligible"]]
        validation = [r for r in valset if r["eligible"]]
        for head, values in [("how", (low, rich)), ("when", ("no", "yes"))]:
            before = score(examples, pol, head)
            previous = score(validation, pol, head)
            candidates = []
            for attr in sorted({attr for r in examples for attr in r["attrs"]}):
                if sum(attr in r["attrs"] for r in examples) < 2:
                    continue
                for v in sorted(values):
                    child = copy.deepcopy(pol)
                    child[head].append([attr, v])
                    gain = score(examples, child, head) - before
                    if gain > 0:
                        candidates.append((-gain, attr, v, child))
            log = {
                "round": i + 1,
                "head": head,
                "seen": len(data),
                "eligible": len(examples),
                "improving": len(candidates),
                "train_before": before,
                "val_before": previous,
                "promoted": False,
            }
            if candidates:
                neg, f, v, child = min(candidates)
                after = score(validation, child, head)
                log.update(
                    train_gain=-neg,
                    rule=[f, v],
                    val_after=after,
                    promoted=(after > previous or not gate),
                )
                if log["promoted"]:
                    pol = child
            log["snapshot"] = copy.deepcopy(pol)
            history.append(log)
    return {"policy": pol, "history": history}


def row(k, t):
    d = LOG / k
    first = read(d / "first.json")
    if "checks" not in first:
        raise FileNotFoundError(k)
    r = {
        "key": k,
        "eligible": not first["rank"],
        "attrs": features(t, first, legacy=True),
        "passed": {},
    }
    for a in PENALTY:
        result = read(d / (stage(a) + ".json")) if r["eligible"] else first
        if "passed" not in result:
            raise FileNotFoundError(k)
        r["passed"][a] = result["passed"]
    return r


def fit():
    records = freeze()
    s = {
        part: [row(k, t) for k, t in records.items() if k.startswith(part + "/")]
        for part in ("dev", "validation")
    }
    compiled = {}
    for mode in MODES:
        compiled[mode] = {
            name: train(s["dev"], s["validation"], mode, batch, gate)
            for name, batch, gate in [
                ("joint", False, True),
                ("batch", True, True),
                ("ungated", False, False),
            ]
        }
    artifact = {"data": s, "fitted": compiled, "design": read(OUT / "locks.json")}
    path = OUT / "policies.json"
    if path.exists():
        assert read(path) == artifact
    else:
        write(path, artifact)
    decisions = {}
    for k, t in records.items():
        if t.split not in ("test", "holdout"):
            continue
        r = read(LOG / k / "first.json")
        attrs = features(t, r, legacy=True)
        decisions[k] = {
            "eligible": not r["rank"],
            "attrs": attrs,
            "actions": {
                m: {nm: route(x["policy"], attrs) for nm, x in mode.items()}
                for m, mode in compiled.items()
            },
        }
    write(
        OUT / "decisions.json", {"policies": sha(path.read_text()), "rows": decisions}
    )
    print(json.dumps({m: x["joint"]["policy"] for m, x in compiled.items()}))


if __name__ == "__main__":
    fit()
