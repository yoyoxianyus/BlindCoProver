"""Stage 2. DeepSeek-only worker. Keep unpublished prompts and answers in .local."""

import json
import os
import random
import secrets
import time
from concurrent.futures import ThreadPoolExecutor

from .checker import check, compile_ec
from .prompt import bodies, build
from .providers import LOCAL, deepseek
from .run import write
from .tasks import Task, sha
from .teacher_api import OUT, source

PRIVATE = LOCAL / "synthetic"


def prepare():
    # A frozen digest is required before drawing fresh synthetic inputs.
    f = OUT / "frozen.json"
    d = json.loads(f.read_text())
    assert sha(d["guide"]) == d["guide_hash"] and sha(source()) == d["source_hash"]
    frozen = sha(f.read_text())
    PRIVATE.mkdir(mode=0o700, parents=True, exist_ok=True)
    cfg = PRIVATE / "inputs.json"
    if not cfg.exists():
        assert not (OUT / "manifest.json").exists()
        write(
            cfg, {"frozen": frozen, "seeds": [secrets.token_hex(12) for _ in range(6)]}
        )
    c = json.loads(cfg.read_text())
    assert c["frozen"] == frozen
    notes = ["", source(), d["guide"]]
    assert all(tag not in hint for tag in c["seeds"] for hint in notes)
    return c, notes


def generate(i, tag):
    rng = random.Random(tag)

    def fresh():
        return "v" + format(rng.getrandbits(24), "06x")

    hist, counter, pad, state, msg, seen = [fresh() for _ in range(6)]
    word = i >= 3
    base = "word" if word else "bool"
    imports = (
        "require BitWord.\nclone import BitWord as W."
        if word
        else "require import Bool DBool."
    )
    dist = "DWord.dunifin" if word else "{0,1}"
    op = "+^" if word else "^^"
    value = f"{pad} {op} {msg}"
    if i % 3 == 1:
        value = f"{msg} {op} {pad}"
    post = f"publish {hist} ({value})" if i % 3 == 2 else value
    expr = rng.choice(
        [
            f"choose {state} {hist}",
            f"if route {hist} then choose {state} {hist} else alternate {state} {hist}",
        ]
    )
    goal = f"equiv private_{tag} : Run.view ~ Run.view : ={{{counter}}} ==> ={{res}}."
    src = f"""require import AllCore List Distr.
{imports}
type keytype.
op choose : keytype -> {base} list -> {base}.
op alternate : keytype -> {base} list -> {base}.
op route : {base} list -> bool.
op evolve : keytype -> {base} -> keytype.
op publish : {base} list -> {base} -> {base}.
op halt : {base} list -> bool.

module Run = {{
  proc view({state} : keytype, {counter} : int) : {base} list = {{
    var {hist} : {base} list;
    var {pad}, {msg}, {seen} : {base};
    {hist} <- [];
    while (0 < {counter} /\\ !halt {hist}) {{
      {msg} <- {expr};
      {pad} <$ {dist};
      {seen} <- {post};
      {state} <- evolve {state} {pad};
      {hist} <- {seen} :: {hist};
      {counter} <- {counter} - {1 + rng.randrange(4)};
    }}
    return {hist};
  }}
}}.
{goal}"""
    return Task("api", str(i), "Private.ec", src, "", "", goal)


def preflight():
    cfg, notes = prepare()
    ts = [generate(i, tag) for i, tag in enumerate(cfg["seeds"])]
    rows = []
    for t in ts:
        ok, msg = compile_ec(t.render(""))
        if ok or "incomplete proof" not in msg:
            print(t.name, "invalid target, inspect generator locally")
            raise ValueError("invalid prefix")
        rows.append(
            {"id": t.name, "source_hash": t.fingerprint, "empty_rejected": True}
        )
    write(
        OUT / "manifest.json",
        {"teacher": cfg["frozen"], "groups": [sha(x) for x in notes], "targets": rows},
    )
    print("empty controls", len(rows))
    return ts, notes


def run(t, k, round_index, hint, feedback):
    path = PRIVATE / str(k) / t.name / (str(round_index) + ".json")
    prompt = build(t, hint, feedback)
    if not path.exists():
        start = time.monotonic()
        text, meta = deepseek(prompt, f"api/{k}/{t.name}/{round_index}")
        rec = dict(
            task=t.name,
            arm=f"D{k}",
            round=round_index,
            prompt_hash=sha(prompt),
            source_hash=t.fingerprint,
            seconds=round(time.monotonic() - start, 3),
            candidates=bodies(text),
            **meta,
        )
        write(path, rec)
    rec = json.loads(path.read_text())
    assert rec["prompt_hash"] == sha(prompt) and rec["source_hash"] == t.fingerprint
    if "checks" not in rec:
        checks = []
        for b in rec["candidates"]:
            checks.append(check(t, b))
            if checks[-1]["ok"]:
                break
        rec["checks"] = checks
        write(path, rec)
    return rec


def solve_one(t, k, hint):
    attempts = []
    feedback = ""
    for i in range(2):
        rec = run(t, k, i, hint, feedback)
        report = {
            key: v for key, v in rec.items() if key not in ("candidates", "checks")
        }
        report["checks"] = [x["ok"] for x in rec["checks"]]
        attempts.append(report)
        if any(report["checks"]):
            body = rec["candidates"][report["checks"].index(True)]
            verdict = check(t, body, True)
            return {
                "id": t.name,
                "group": k,
                "attempts": attempts,
                "passed": verdict["ok"],
                "digest": verdict.get("sha256"),
            }
        feedback = "\n".join(
            b[:1600] + "\n" + r["message"][:900]
            for b, r in zip(rec["candidates"], rec["checks"])
        )
    return {"id": t.name, "group": k, "attempts": attempts, "passed": False}


def main():
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--paid-public-synthetic", action="store_true")
    a = ap.parse_args()
    os.umask(0o077)
    ts, notes = preflight()
    if not a.paid_public_synthetic:
        return
    jobs = [(t, k) for t in ts for k in range(3)]
    random.Random(138).shuffle(jobs)

    def worker(j):
        t, k = j
        dest = OUT / "evidence" / f"{k}-{t.name}.json"
        if not dest.exists():
            write(dest, solve_one(t, k, notes[k]))
        print("finished", k, t.name, flush=True)

    with ThreadPoolExecutor(18) as ex:
        list(ex.map(worker, jobs))


if __name__ == "__main__":
    main()
