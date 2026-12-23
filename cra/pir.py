"""Compose two independent Flash proofs stripped of every upstream lemma body."""

from .checker import compile_ec
from .evolve import entries, first
from .run import solve
from .tasks import ROOT, Task, tasks

EXTENSION = """
type secret.
op pick : secret -> int list list -> int.
op right : int list list -> bool.
op stop : int list list -> bool.

module Session = {
  proc view(s : secret, k : int) : int list list = {
    var h : int list list;
    var i : int;
    var ans : word;
    h <- [];
    while (0 < k /\\ !stop h) {
      i <- pick s h;
      if (right h) {
        ans <@ PIR.main(i);
        h <- PIR.s' :: h;
      } else {
        ans <@ PIR.main(i);
        h <- PIR.s :: h;
      }
      k <- k - 1;
    }
    return h;
  }
}.

equiv session_privacy : Session.view ~ Session.view : ={k} ==> ={res}."""


def base():
    a, b = tasks("test")[2:4]
    assert [a.name, b.name] == ["PIR_secure1", "PIR_secure2"]
    ctx = (
        a.prefix.split("pred sxor")[0]
        + "op a :"
        + a.prefix.split("op a :")[1].split("lemma PIR_correct")[0]
    )
    assert "qed." not in ctx and "lemma " not in ctx
    for t in (a, b):
        if t == b:
            ctx += "hint exact : dbool_funi.\nhint exact : dbool_fu.\n"
        _, body = first(entries("test", "B", t))
        ctx += t.goal + "\nproof.\n" + body + "\nqed.\n"
    return ctx


def target():
    return Task(
        "demo",
        "session_privacy",
        "Session.ec",
        base() + EXTENSION,
        "",
        "",
        "equiv " + EXTENSION.split("equiv ")[1],
    )


def notes():
    return (
        (ROOT / "skills/B.txt").read_text()
        + """
For this composition use the stated PIR_secure1 and PIR_secure2 directly as call rules,
do not inline their implementation. Synchronize on the public history and fuel.
Work backwards through the last assignment, synchronized branches, assignments, calls and initialization.
"""
    )


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--paid", action="store_true")
    args = ap.parse_args()
    ok, msg = compile_ec(base(), replay=True)
    if not ok:
        raise RuntimeError(msg[-500:])
    print("standalone single-round lemmas compiled", flush=True)
    if args.paid:
        print(solve(target(), "compose", notes()))
