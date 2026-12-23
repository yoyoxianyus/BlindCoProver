"""One offline skill update and an optional public-only reviewer."""

import argparse
import json

from .providers import codex, deepseek
from .run import write
from .tasks import ROOT, sha, tasks

RULES = """Use no tools or external sources. You advise another model proving public
cryptographic security and correctness lemmas in EasyCrypt r2026.10. From the following PUBLIC
development trajectories and checked train-only teacher corrections, distill reusable
decision rules and concrete tactic idioms to help on new unrelated protocol families.
Keep correct patterns and fix failures. Focus on goal shape, syntax, diagnosis and repair.
No training-specific identifiers, no verbatim solutions and no problem enumeration.
Return ONLY a practical playbook in English up to 400 words. No preamble or meta commentary.
"""


def entries(split, arm, t):
    root = ROOT / "results" / split / arm / t.name
    return [json.loads(f.read_text()) for f in sorted(root.glob("[01].json"))]


def first(rows):
    for row in rows:
        for i, result in enumerate(row["checks"]):
            if result["ok"]:
                return (row["round"] * 3 + i + 1, row["candidates"][i])
    if len(rows) != 2:
        raise RuntimeError("unfinished trajectory")
    return None, None


def material():
    examples = []
    for t in tasks("train"):
        rows = entries("train", "A", t)
        _, win = first(rows)
        misses = [
            (b[:300], r["message"][-210:])
            for row in rows
            for b, r in zip(row["candidates"], row["checks"])
            if not r["ok"]
        ]
        examples.append(
            {
                "statement": t.goal,
                "errors": misses[:1] + misses[-1:],
                "verified_attempt": win,
                "reference_if_failed": None if win else t.reference,
            }
        )
    return json.dumps(examples, ensure_ascii=False)


def propose(arm):
    f = ROOT / f"skills/{arm}.txt"
    if f.exists():
        raise RuntimeError("frozen skill already exists")
    prompt = RULES + material()
    if arm == "C":
        prompt += (
            "\nReview and improve this tentative playbook. Correct unreliable advice:\n"
            + (ROOT / "skills/B.txt").read_text()
        )
        text, meta = codex(prompt, "review")
    else:
        text, meta = deepseek(prompt, "skills/B/0")
    if not text.strip():
        raise RuntimeError("empty skill")
    f.parent.mkdir(exist_ok=True)
    f.write_text(text.strip() + "\n")
    write(
        ROOT / f"skills/{arm}.json",
        dict(prompt_hash=sha(prompt), skill_hash=sha(f.read_text()), **meta),
    )


def gate():
    arms = {}
    for arm in "ABC":
        ranks = {t.name: first(entries("val", arm, t))[0] for t in tasks("val")}
        arms[arm] = {
            "ranks": ranks,
            "passed": sum(bool(x) for x in ranks.values()),
            "cost": sum(x or 6 for x in ranks.values()),
        }
    parent = "A"
    for name in "BC":
        new, old = arms[name], arms[parent]
        reg = [k for k, v in old["ranks"].items() if v and not new["ranks"][k]]
        promote = not reg and (new["passed"], -new["cost"]) > (
            old["passed"],
            -old["cost"],
        )
        new.update(parent=parent, regressions=reg, promote=promote)
        if promote:
            parent = name
    write(ROOT / "reports/gate.json", {"arms": arms, "selected": parent})
    print(arms, "selected", parent)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=("B", "C", "gate"))
    ap.add_argument("--paid", action="store_true")
    args = ap.parse_args()
    if args.mode == "gate":
        gate()
    elif args.paid:
        propose(args.mode)
    else:
        ap.error("proposal uses quota, specify --paid")
