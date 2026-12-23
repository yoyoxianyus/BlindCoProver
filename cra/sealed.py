"""A finite proof language for synthetic adaptive masking games. Run offline only."""

import json
import random
import secrets

from .checker import check
from .local_score import Local, guard
from .public_pack import OUT
from .run import write
from .tasks import Task, sha

DIGEST = "92816be9439cb4c7be7b1406241516a59e0ebe8d373bdf18b56ec81de14bb9ef"


def make(index, tag):
    chosen = ["lflag", "mflag", "rflag"][index % 3]
    obs = ["{} ^^ pad", "pad ^^ {}", "if {} then !pad else pad", "!({} ^^ pad)"][
        index // 3
    ].format(chosen)
    src = """require import AllCore List Distr DBool Bool.

type secret.
op evolve : secret -> bool -> secret.
op leftbit : secret -> bool list -> bool.
op midbit : secret -> bool list -> bool.
op lastbit : secret -> bool list -> bool.
op halt : bool list -> bool.

module Mask = {
  proc observe(s : secret, fuel : int) : bool list = {
    var hist : bool list;
    var pad, lflag, mflag, rflag : bool;
    hist <- [];
    while (0 < fuel /\\ !halt hist) {
      lflag <- leftbit s hist;
      mflag <- midbit s hist;
      rflag <- lastbit s hist;
      pad <$ {0,1};
      s <- evolve s pad;
      hist <- (@OBS@) :: hist;
      fuel <- fuel - 1;
    }
    return hist;
  }
}.

equiv private_@ID@ :
  Mask.observe ~ Mask.observe : ={fuel} ==> ={res}.""".replace("@OBS@", obs).replace(
        "@ID@", tag
    )
    return Task("sealed", "game", "game.ec", src, "", "", "")


def space(i):
    inv = ["={fuel,hist}", "={fuel,s,hist}", "={hist}", "={fuel}"]
    rnd = ["b", "!b"] + [
        "if " + v + "{1} = " + v + "{2} then b else !b"
        for v in ("lflag", "mflag", "rflag")
    ]
    rng = random.Random(4455 + i)
    rng.shuffle(inv)
    rng.shuffle(rnd)
    return inv, rnd


def body(inv, rnd):
    return f"""proc.
while ({inv}).
+ wp; rnd (fun b => {rnd}).
  by wp; skip => />; smt(dbool_funi).
by auto."""


def main():
    guard()
    blob = (OUT / "teacher.json").read_text()
    assert sha(blob) == DIGEST
    teach = json.loads(blob)["pack"]["mask"]
    # Generated only after freezing the public pack. Never persist cleartext tags.
    model = Local()
    records = []
    for i in range(12):
        tag = "h" + secrets.token_hex(10)
        t = make(i, tag)
        inv, rnd = space(i)
        checked = {}
        item = {"index": i, "tag_digest": sha(tag), "attempts": {}}
        for name, hint in [
            ("fixed", None),
            ("plain", ""),
            ("guided", teach),
            ("plain_cal", ""),
            ("guided_cal", teach),
        ]:
            if hint is None:
                ranks = [(i, j) for i in range(4) for j in range(5)]
            else:
                pre = hint + "\nEasyCrypt game privacy.\n" + t.prompt
                a = model.score(
                    pre
                    + "\nChoose an inductive loop invariant sufficient for equal observable transcripts, initialized by the precondition.",
                    inv,
                )
                b = model.score(
                    pre
                    + "\nMap the left fresh pad b to the right pad to make the observed bit equal. Which function body is correct for all secrets?",
                    rnd,
                )
                if name.endswith("_cal"):
                    # Secondary sensitivity analysis removing option priors.
                    a = [v - c for v, c in zip(a, model.score("N/A", inv))]
                    b = [v - c for v, c in zip(b, model.score("N/A", rnd))]
                ranks = sorted(
                    ((p, q) for p in range(4) for q in range(5)),
                    key=lambda ij: -(a[ij[0]] + b[ij[1]]),
                )
            tries = []
            for pair in ranks[:3]:
                if pair not in checked:
                    script = body(inv[pair[0]], rnd[pair[1]])
                    result = check(t, script, True)
                    checked[pair] = (
                        result["ok"],
                        result["message"] == "Checker timeout",
                    )
                ok, timeout = checked[pair]
                tries.append({"actions": pair, "ok": ok, "timeout": timeout})
                if ok:
                    break
            item["attempts"][name] = tries
        assert tag not in json.dumps(item) and tag not in blob
        records.append(item)
        print(
            i,
            [(k, len(v), v[-1]["ok"]) for k, v in item["attempts"].items()],
            flush=True,
        )
        write(
            OUT / "sealed.json",
            {"teacher_hash": DIGEST, "probe": model.probe, "rows": records},
        )
    assert guard() == model.probe


if __name__ == "__main__":
    main()
