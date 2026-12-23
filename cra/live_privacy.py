"""Limited-view auditing. The dictionary observer gets public statements, NOT outcomes."""

import math
import re
from collections import Counter
from dataclasses import replace

from .live import LOG, OUT, freeze, read, sha, write
from .live_cover import QUESTION
from .live_play import broadcast
from .live_query import category, mask, payload

# Assigned to public theorem metadata, before scoring any action table.
BY_INTENT = {
    "correctness/functional": [1, 7, 8, 9, 10, 11, 17],
    "losslessness": [5, 6, 12, 16],
    "privacy/simulation": [2, 3, 4, 13, 14, 15, 18],
    "distribution/algebra": [0, 19, 20, 21, 26],
    "hybrid/reduction": [22, 23, 24, 25, 27],
}
INTENT = {f"test/{i:02d}": name for name, indices in BY_INTENT.items() for i in indices}


def entropy(xs):
    n = len(xs)
    return -sum(v / n * math.log2(v / n) for v in Counter(xs).values()) if n else 0


def information(xs, ys):
    return max(0, entropy(xs) + entropy(ys) - entropy(list(zip(xs, ys, strict=True))))


def dictionary(observed, records):
    # No training. The observer sees one question, not the policy or checker.
    if "\nGoal sketch\n" in observed:
        sketch = observed.split("\nGoal sketch\n", 1)[1].split(
            "\nFirst draft sketch\n", 1
        )[0]
        return [k for k, t in records.items() if mask(t.goal, {}) == sketch]
    if "\nJudgment group = " in observed:
        kind = observed.split("\nJudgment group = ", 1)[1].splitlines()[0]
        return [k for k, t in records.items() if category(t) == kind]
    return list(records)


def majority(chosen, truth, labels):
    c = Counter(labels[k] for k in chosen)
    m = max(c.values())
    return float(c[labels[truth]] == m) / sum(v == m for v in c.values())


def summarize(records, messages):
    keys = list(records)
    obs = [messages[k] for k in keys]
    candidates = [dictionary(x, records) for x in obs]
    assert all(k in cs for k, cs in zip(keys, candidates))
    n = len(keys)
    sym = [bool(x) for x in obs]
    result = {
        "n": n,
        "questions": sum(sym),
        "bytes": sum(len(x.encode()) for x in obs),
        "event_bits": entropy(sym),
        "unique_messages_incl_silence": len(set(obs)),
        "empirical_bits": entropy(obs),
        "known_transcript_top1": len(set(obs)) / n,
        "match_top1": sum(1 / len(c) for c in candidates) / n,
        "unique_match": sum(len(c) == 1 for c in candidates),
        "raw_goal_hits": sum(t.goal in messages[k] for k, t in records.items()),
        "raw_name_hits": sum(
            bool(
                re.search(
                    r"(?<![A-Za-z0-9_'])" + re.escape(t.name) + r"(?![A-Za-z0-9_'])",
                    messages[k],
                )
            )
            for k, t in records.items()
        ),
    }
    labels = {"file": {k: t.source for k, t in records.items()}}
    if all(k in INTENT for k in keys):
        labels["intent"] = INTENT
    for name, lab in labels.items():
        classes = [lab[k] for k in keys]
        result[name + "_bits"] = information(obs, classes)
        result[name + "_base"] = max(Counter(classes).values()) / n
        result[name + "_match"] = (
            sum(majority(c, k, lab) for k, c in zip(keys, candidates)) / n
        )
    return result


def audit():
    ts = freeze()
    audit_rows = []
    observed = []
    for i, (k, t) in enumerate(ts.items()):
        data = broadcast()
        assert data["question"] == QUESTION and data["digest"] == sha(QUESTION)
        observed.append(data["question"])
        f = read(LOG / k / "first.json")
        # The sentinel is a synthetic identifier, never a real input or network probe.
        marker = "HiddenSentinel" + sha(k)[:14]
        shadow = replace(t, goal=t.goal.replace(t.name, marker, 1))
        probe = {
            **f,
            "candidates": [f["candidates"][0] + " " + marker + "."],
            "checks": [
                {**f["checks"][0], "message": f["checks"][0]["message"] + " " + marker}
            ],
        }
        r = {"key": k, "issued": not f["rank"], "fixed": data["digest"]}
        for a in ["L", "S"]:
            msg, _ = payload(t, f, a, legacy=True)
            alt, _ = payload(shadow, probe, a, legacy=True)
            assert marker not in alt and marker not in data["question"]
            if r["issued"]:
                actual = read(LOG / k / f"ask{a}.json")
                assert msg == actual["query"]
            r[a] = {
                "marker_present": marker in alt,
                "changed": msg != alt,
                "digest": sha(msg),
            }
        audit_rows.append(r)
    assert len(set(observed)) == 1 and len(observed) == 72
    write(
        OUT / "privacy-audit.json",
        {
            "rows": audit_rows,
            "intents": BY_INTENT,
            "distinct_cover_prompts": len(set(observed)),
            "sentinel_hits": sum(
                r[a]["marker_present"] for a in ["L", "S"] for r in audit_rows
            ),
        },
    )
    return audit_rows


if __name__ == "__main__":
    print(len(audit()))
