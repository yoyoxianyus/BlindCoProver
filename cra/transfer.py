"""An out-of-suite, hand-scaffolded transfer problem with an explicit seed proof."""

from .checker import compile_ec
from .run import solve
from .tasks import ROOT, Task


def target():
    prefix = (ROOT / "examples/AdaptiveShares.goal").read_text().strip()
    return Task(
        "demo",
        "mobile_privacy",
        "examples/AdaptiveShares.goal",
        prefix,
        "",
        "",
        "equiv " + prefix.split("equiv ")[-1],
    )


def notes():
    seed = (ROOT / "examples/AdaptiveView.ec").read_text()
    assert compile_ec(seed, replay=True)[0]
    return (
        """Analogy: a checked bit-level proof. Transfer the coupling to word-level pads.
Use word translation by the XOR difference as an involution. Do not require equal private state.
Available: xorwA (associative), xorwC (commutative), xorwK (a +^ a = zerow), xorw0 (right identity),
DWord.dunifin_funi (uniform singleton masses). Use smt with explicit lemma names, or explicit rewrites.
"""
        + seed
    )


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--paid", action="store_true", required=True)
    ap.parse_args()
    print(solve(target(), "transfer", notes()))
