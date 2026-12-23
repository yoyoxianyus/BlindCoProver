"""A teacher sees only a fixed public development slice. No private input path."""

import json

from .providers import codex
from .run import write
from .tasks import ROOT, extract, sha

OUT = ROOT / "reports/local"


def sample(group, n):
    rows = json.loads((ROOT / "reports/followup/next-split.json").read_text())["pools"][
        group
    ][:n]
    for row in rows:
        t = extract(group, row["source"].split("theories/")[1], row["name"])
        assert t.fingerprint == row["hash"]
        yield t


def public_material():
    return (
        """Do not use tools, files, or internet. You are advising a small offline EasyCrypt learner.
Only these public demonstration fragments are available. Produce JSON only with two short plain text strings.
'fill' gives up to 120 English words of general rules for choosing a missing tactic keyword using adjacent syntax and the goal.
'mask' gives up to 90 English words of reusable principles for selecting a coupling and invariant for fresh random masking games.
No code execution, target identifiers or task-specific solutions.\n"""
        + json.dumps([(t.goal, t.reference) for t in sample("dev", 8)])
        + "\n"
        + (ROOT / "examples/AdaptiveView.ec").read_text()
    )


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--public-only", action="store_true", required=True)
    ap.parse_args()
    assert not (OUT / "teacher.json").exists()
    prompt = public_material()
    text, meta = codex(prompt, "public-development")
    pack = json.loads(text[text.index("{") : text.rindex("}") + 1])
    assert set(pack) == {"fill", "mask"} and all(
        isinstance(x, str) and len(x) < 1800 for x in pack.values()
    )
    write(OUT / "teacher.json", dict(prompt_hash=sha(prompt), pack=pack, **meta))
