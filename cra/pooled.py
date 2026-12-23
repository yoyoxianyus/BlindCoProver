"""Secondary common-verifier audit. Every distinct answer is checked once, serially."""

import json

from .checker import check
from .local_score import MASK, guard
from .public_pack import OUT, sample
from .run import write


def main():
    guard()
    sets = {
        folder: json.loads((OUT / folder / "predictions.json").read_text())
        for folder in ("", "calibrated", "no_model")
    }
    jobs = sorted(
        {(i, w) for d in sets.values() for a in d.values() for i, w in enumerate(a)}
    )
    tasks = list(sample("holdout", 24))
    checks = {}
    for i, w in jobs:
        t = tasks[i]
        checks[i, w] = check(t, MASK.sub(w, t.reference, count=1), True)
    scores = {
        f or "primary": {
            k: sum(checks[i, w]["ok"] for i, w in enumerate(v)) for k, v in d.items()
        }
        for f, d in sets.items()
    }
    write(
        OUT / "common-checks.json",
        {
            "scores": scores,
            "outcomes": [
                {"index": i, "word": w, "result": r} for (i, w), r in checks.items()
            ],
        },
    )
    print(
        len(checks),
        sum(r["message"] == "Checker timeout" for r in checks.values()),
        scores,
    )


if __name__ == "__main__":
    main()
