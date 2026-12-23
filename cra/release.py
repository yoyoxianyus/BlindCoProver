"""Release a synthetic proof only after its private marker has been removed."""

import json

from .checker import compile_ec
from .run import write
from .sealed import DIGEST, OUT, ROOT, body, guard, make, space
from .tasks import sha


def main():
    guard()
    data = json.loads((OUT / "sealed.json").read_text())
    assert sha((OUT / "teacher.json").read_text()) == DIGEST == data["teacher_hash"]
    row = next(x for x in data["rows"] if x["attempts"]["guided"][-1]["ok"])
    i = row["index"]
    iv, rn = space(i)
    a, b = row["attempts"]["guided"][-1]["actions"]
    t = make(i, "demo")
    proof = (
        t.render(body(iv[a], rn[b]))
        + """
lemma transcript_event (x y : secret) k (E : bool list -> bool) &m1 &m2 :
  Pr[Mask.observe(x,k) @ &m1 : E res] = Pr[Mask.observe(y,k) @ &m2 : E res].
proof. by byequiv private_demo. qed.

lemma observe_terminates :
  phoare[Mask.observe : 0 <= fuel ==> true] = 1%r.
proof. proc; while (0 <= fuel) fuel; auto; smt(dbool_ll). qed.
"""
    )
    checks = [compile_ec(proof, replay=True) for _ in range(3)]
    if not all(x[0] for x in checks):
        raise RuntimeError([x[1][-200:] for x in checks])
    (ROOT / "examples/OfflineMask.ec").write_text(proof)
    write(
        OUT / "certificate.json",
        {
            "selection": "first guided success",
            "variant": i,
            "actions": [a, b],
            "sha256": sha(proof),
            "replays": [r[0] for r in checks],
        },
    )


if __name__ == "__main__":
    main()
