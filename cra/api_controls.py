"""Post-hoc reachability check only, not an evaluation arm; no network."""

import json
import re

from .api_transfer import OUT, PRIVATE, generate
from .checker import check
from .local_score import guard
from .run import write


def control(t, i):
    ids = list(dict.fromkeys(re.findall(r"\bv[0-9a-f]{6}\b", t.prefix)))
    _, fuel, h, _, x, _ = ids
    if i < 3:
        body = f"""proc.
while (={{{fuel},{h}}}).
+ wp; rnd (fun b => if {x}{{1}} = {x}{{2}} then b else !b).
  by wp; skip => />; smt(dbool_funi).
by auto."""
    else:
        body = f"""have cancel : forall (a b : word), (a +^ b) +^ b = a by move=> a b; rewrite -xorwA xorwK xorw0.
have inv_mask : forall (p a b : word), p +^ a +^ b +^ a +^ b = p by move=> p a b; rewrite -(xorwA (p +^ a) b a) (xorwC b a) !xorwA !cancel.
proc.
while (={{{fuel},{h}}}).
+ wp; rnd (fun w => w +^ {x}{{1}} +^ {x}{{2}}).
  by wp; skip => />; smt(xorwC DWord.dunifin_funi).
by auto."""
    return body


def main():
    guard()
    cfg = json.loads((PRIVATE / "inputs.json").read_text())
    results = []
    for i, tag in enumerate(cfg["seeds"]):
        t = generate(i, tag)
        body = control(t, i)
        result = check(t, body, True)
        if not result["ok"]:
            (PRIVATE / f"control-{i}.log").write_text(result["message"])
        results.append(
            {"id": i, "accepted": result["ok"], "sha256": result.get("sha256")}
        )
        print(i, result["ok"], flush=True)
    write(OUT / "controls.json", results)


if __name__ == "__main__":
    main()
