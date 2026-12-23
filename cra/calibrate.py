"""Secondary diagnostics, never substitute these for the registered results."""

import json

from .local_rsi import main as replay
from .local_score import WORDS, Local
from .public_pack import OUT
from .run import write

if __name__ == "__main__":
    model = Local()
    bias = model.score("N/A", WORDS)
    del model
    for name in ("calibrated", "no_model"):
        raw = json.loads((OUT / "scores.json").read_text())
        raw["correction"] = {"method": name, "bias": bias}
        for rows in raw["groups"].values():
            for x in rows:
                for m in ("plain", "guided"):
                    x[m] = [
                        v - c if name == "calibrated" else 0 for v, c in zip(x[m], bias)
                    ]
        write(OUT / name / "scores.json", raw)
        replay(OUT / name)
