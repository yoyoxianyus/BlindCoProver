"""Fresh example: adaptive bit masking with public stopping, arbitrary secrets."""

from .run import solve
from .tasks import ROOT, Task


def demo():
    prefix = (ROOT / "examples/AdaptiveView.goal").read_text().strip()
    return Task(
        "demo",
        "adaptive_privacy",
        "examples/AdaptiveView.goal",
        prefix,
        "",
        "",
        "equiv " + prefix.split("equiv ")[-1],
    )


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--paid", action="store_true", required=True)
    ap.parse_args()
    print(solve(demo(), "A", ""))
