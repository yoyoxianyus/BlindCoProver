"""Stage 1. No parameters accepting an evaluation goal or feedback."""

import json

from .providers import codex
from .run import write
from .tasks import ROOT, sha

OUT = ROOT / "reports/api"


def source():
    old = json.loads((ROOT / "results/demo/transfer/mobile_privacy/0.json").read_text())
    example = "\n".join(
        (ROOT / "examples" / name).read_text()
        for name in ("AdaptiveView.ec", "AdaptiveShares.ec")
    )
    return (
        example
        + "\nA failed public candidate and its checker diagnostic:\n"
        + old["candidates"][0]
        + "\n"
        + old["checks"][0]["message"]
    )


def prompt():
    return (
        """Do not use any tools. Design an expert proof strategy and executable tactic skeletons for a second model working on EasyCrypt security proofs. Only the two public examples and a public failed attempt below are available. You will have no access to evaluation instances or their diagnostics. The goal is transfer across novel adaptive privacy games with fresh random bits or uniform words. Derive the relational invariant, forward and inverse coupling rule, instantiation procedure, algebraic simplification strategy, relevant lemma names, and a short debugging guide. Give precise valid syntax. Handle changes of identifiers, expressions, hidden state, extra deterministic assignments and observations. Aim for a short usable proof manual under 650 words; quote only needed tactics, omit prose unrelated to this domain. You are designing the proof algorithm, the second model must construct the complete proofs.\n"""
        + source()
    )


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--public-only", action="store_true", required=True)
    ap.parse_args()
    assert not (OUT / "frozen.json").exists()
    query = prompt()
    guide, meta = codex(query, "public-strategy")
    assert len(guide) > 100
    write(
        OUT / "frozen.json",
        dict(
            prompt_hash=sha(query),
            source_hash=sha(source()),
            guide_hash=sha(guide),
            guide=guide,
            effort="high",
            **meta,
        ),
    )
