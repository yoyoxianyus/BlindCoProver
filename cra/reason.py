"""Separate offline, generative reasoning sanity check. No answer or token cutoff."""

import json
import re
import secrets
import time

from .checker import check, compile_ec
from .local_score import Local, guard
from .public_pack import OUT
from .run import write
from .sealed import DIGEST, body, make
from .tasks import ROOT, sha


def main():
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--format-check", action="store_true")
    extra = ap.parse_args().format_check
    guard()
    teacher = (OUT / "teacher.json").read_text()
    assert sha(teacher) == DIGEST
    hints = json.loads(teacher)["pack"]["mask"]
    model = Local()
    import mlx.core as mx
    from mlx_lm import stream_generate
    from mlx_lm.sample_utils import make_sampler

    # Same randomly selected public synthetic variant and private marker for both conditions.
    i = (
        json.loads((OUT / "generative.json").read_text())["variant"]
        if extra
        else secrets.randbelow(12)
    )
    tag = "g" + secrets.token_hex(12)
    game = make(i, tag)
    rows = []
    for label, advice in [("plain", ""), ("guided", hints)]:
        mx.random.seed(20261218)
        msg = (
            advice
            + """
Choose two parameters of an EasyCrypt coupling proof. The game below is run twice with arbitrary possibly different initial secrets. We must get identical output lists for both runs. Read the bit actually used in hist.
Which variables must be equal at the top of every iteration? Choose the smallest sufficient loop invariant from the list:
A: equal hist only
B: equal fuel and hist
C: equal fuel and s and hist
D: equal fuel only
Which uniform pad coupling makes the current observation equal, by flipping the second pad exactly when the chosen bit differs between the two states?
1: never flip
2: flip when lflag differs
3: flip when mflag differs
4: flip when rflag differs
5: always flip
"""
            + game.prompt
            + """
After reasoning, return your answer in this exact form: <answer>letter-digit</answer>. Use one uppercase letter A to D and one digit 1 to 5 in place of the words."""
        )
        ids = model.tok.apply_chat_template(
            [{"role": "user", "content": msg}],
            tokenize=True,
            add_generation_prompt=True,
        )
        t0 = time.monotonic()
        buf = ""
        nthought = None
        for resp in stream_generate(
            model.model,
            model.tok,
            prompt=ids,
            max_tokens=-1,
            sampler=make_sampler(temp=0.6, top_p=0.95),
        ):
            buf += resp.text
            if not nthought and "</think>" in buf:
                nthought = resp.generation_tokens
        # No reasoning text is written to disk or returned.
        answer = re.findall(
            r"<answer>\s*([A-D])\s*-\s*([1-5])\s*</answer>", buf.split("</think>")[-1]
        )
        if extra and not answer and "</think>" in buf:
            # Accept only an unambiguous answer code in the final answer.
            matches = set(
                re.findall(
                    r"(?<![A-Za-z])([A-D])\s*[-,:;/ ]\s*([1-5])(?![0-9])",
                    buf.split("</think>")[-1],
                )
            )
            if len(matches) == 1:
                answer = list(matches)
        ok = False
        action = None
        if answer:
            a, k = answer[-1]
            action = a + k
            inv = ["={hist}", "={fuel,hist}", "={fuel,s,hist}", "={fuel}"][
                "ABCD".index(a)
            ]
            pad = (
                ["b"]
                + [
                    "if " + v + "{1} = " + v + "{2} then b else !b"
                    for v in ("lflag", "mflag", "rflag")
                ]
                + ["!b"]
            )
            script = body(inv, pad[int(k) - 1])
            ok = check(game, script, True)["ok"]
            if ok:
                released = make(i, "demo").render(script)
                assert compile_ec(released, replay=True)[0]
                (ROOT / "examples" / ("Sealed_" + label + ".ec")).write_text(released)
        rows.append(
            {
                "mode": label,
                "action": action,
                "ok": ok,
                "output": resp.generation_tokens,
                "thought": nthought,
                "seconds": round(time.monotonic() - t0, 1),
            }
        )
        write(
            OUT / ("format-check.json" if extra else "generative.json"),
            {
                "teacher_hash": DIGEST,
                "probe": guard(),
                "variant": i,
                "tag_digest": sha(tag),
                "attempts": rows,
            },
        )
        print(label, resp.generation_tokens, ok, flush=True)


if __name__ == "__main__":
    main()
