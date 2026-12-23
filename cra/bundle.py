"""Link checked proof bodies into a standalone security development."""

import json

from .checker import compile_ec
from .evolve import entries, first
from .pir import target
from .run import write
from .tasks import ROOT, sha, tasks

EVENT = """
lemma adaptive_view_identical (s1 s2 : secret) (k : int)
  (event : int list list -> bool) &m1 &m2 :
  Pr[Session.view(s1,k) @ &m1 : event res] =
  Pr[Session.view(s2,k) @ &m2 : event res].
proof. by byequiv session_privacy. qed.
"""
TERMINATION = """
lemma pir_ll : islossless PIR.main.
proof.
proc; inline *; wp; while (0 <= j) (N - j); auto; smt(dbool_ll).
qed.

lemma session_ll :
  phoare[Session.view : 0 <= k ==> true] = 1%r.
proof.
proc; while (0 <= k) k.
+ move=> z; wp; sp; if; wp; call pir_ll; auto; smt().
by auto; smt().
qed.
"""


def link():
    t = target()
    repairs = json.loads((ROOT / "reports/repair.json").read_text())
    body = next(row["body"] for row in repairs if row["check"]["ok"])
    privacy = t.render(body) + EVENT + TERMINATION
    a = tasks("test")[1]
    assert a.name == "PIR_correct"
    correctness = a.goal + "\nproof.\n" + first(entries("test", "D", a))[1] + "\nqed.\n"
    return privacy, privacy + "\n" + correctness


def main():
    privacy, src = link()
    report = {}
    for name, s, n in [("privacy_only", privacy, 1), ("full", src, 3)]:
        outcomes = [compile_ec(s, replay=True) for _ in range(n)]
        report[name] = {
            "sha256": sha(s),
            "ok": [r[0] for r in outcomes],
            "errors": [m[-320:] for ok, m in outcomes if not ok],
        }
        print(name, report[name], flush=True)
    write(ROOT / "reports/pir.json", report)
    if not all(all(v["ok"]) for v in report.values()):
        raise SystemExit(1)
    (ROOT / "examples/AdaptivePIR.ec").write_text(src)


if __name__ == "__main__":
    main()
