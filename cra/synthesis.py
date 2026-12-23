"""Secondary local generative experiment. Never eval model-provided strings."""

import ast
import itertools
import json
import re
import secrets
import time
from dataclasses import replace

from .checker import check, compile_ec
from .local_score import Local, guard
from .public_pack import OUT
from .run import write
from .sealed import DIGEST, body, make
from .tasks import ROOT, sha

FORM = ["x & y", "(x & y) | ((not x) & z)"]
NAMES = {
    f"{p}{c}": w + "{" + str(side) + "}"
    for p, side in [("l", 1), ("r", 2)]
    for c, w in zip("xyz", ["lflag", "mflag", "rflag"])
}
NAMES["b"] = "b"


def translate(t, v=None, names=NAMES):
    if isinstance(t, ast.Name) and t.id in names:
        return v[t.id] if v is not None else names[t.id]
    if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.Not):
        a = translate(t.operand, v, names)
        return not a if v is not None else f"(!{a})"
    if isinstance(t, ast.BinOp) and type(t.op) in (ast.BitXor, ast.BitAnd, ast.BitOr):
        a, b = translate(t.left, v, names), translate(t.right, v, names)
        if v is not None:
            return {ast.BitXor: a ^ b, ast.BitAnd: a & b, ast.BitOr: a | b}[type(t.op)]
        op = {ast.BitXor: "^^", ast.BitAnd: "/\\", ast.BitOr: "\\/"}[type(t.op)]
        return f"({a} {op} {b})"
    raise ValueError("not in grammar")


def synth(form, text):
    if len(text) > 280:
        raise ValueError("bad format")
    try:
        expr = ast.parse(text, mode="eval").body
    except SyntaxError:
        raise ValueError("bad syntax") from None
    ec = translate(expr)
    if len(list(ast.walk(expr))) > 100:
        raise ValueError("oversize AST")
    for bits in itertools.product((False, True), repeat=7):
        v = dict(zip(NAMES, bits))
        r = translate(expr, v)
        if translate(expr, {**v, "b": r}) != v["b"]:
            return None
        left, right = (
            translate(form, {c: v[p + c] for c in "xyz"}, {c: c for c in "xyz"})
            for p in "lr"
        )
        if (v["b"] ^ left) != (r ^ right):
            return None
    return ec


def parse(reply):
    lines = []
    for line in reply.splitlines():
        line = line.strip().strip("`").strip()
        if not line:
            continue
        line = re.sub(
            r"^(?:return\s+|(?:pad|answer|r|b2|result|right_pad)\s*=\s*)",
            "",
            line,
            flags=re.IGNORECASE,
        )
        line = line.removeprefix("<expr>").removesuffix("</expr>").strip()
        if re.fullmatch(r"[blrxyznot() ^&|]+", line) and "b" in line:
            lines.append(line)
    return lines[-1] if lines else ""


def game(idx, tag):
    t = make(0, tag)
    syntax = ast.parse(FORM[idx], mode="eval").body
    obs = translate(syntax, None, dict(zip("xyz", ["lflag", "mflag", "rflag"])))
    return replace(t, prefix=t.prefix.replace("lflag ^^ pad", obs + " ^^ pad")), syntax


def main():
    guard()
    teacher = (OUT / "teacher.json").read_text()
    assert sha(teacher) == DIGEST
    hints = json.loads(teacher)["pack"]["mask"]
    model = Local()
    import mlx.core as mx
    from mlx_lm import stream_generate
    from mlx_lm.sample_utils import make_sampler

    rows = []
    for i, formula in enumerate(FORM):
        tag = "m" + secrets.token_hex(12)
        t, semantics = game(i, tag)
        for label, guide in [("plain", ""), ("guided", hints)]:
            mx.random.seed(20261218 + i)
            user = (
                guide
                + f"""
Synthesize a Boolean expression for a probability coupling. Two copies compute obs = pad ^ f(x,y,z), where ^ denotes XOR, & AND, | OR.
f(x,y,z) = {formula}
The left pad is the fresh fair bit b. Left variables are lx, ly, lz. Right variables are rx, ry, rz. They may all differ. What value should the right pad take so both observed bits are identical for every assignment and the right pad is still fair?
After your reasoning output ONLY a single line Python Boolean expression for that right pad. Expand f completely. Use only b, lx, ly, lz, rx, ry, rz and operators ^ & | not and parentheses. Do not use assignment or functions. No explanations in the final answer."""
            )
            ids = model.tok.apply_chat_template(
                [{"role": "user", "content": user}],
                tokenize=True,
                add_generation_prompt=True,
            )
            start = time.monotonic()
            buf = ""
            thought = None
            for resp in stream_generate(
                model.model,
                model.tok,
                prompt=ids,
                max_tokens=-1,
                sampler=make_sampler(temp=0.6, top_p=0.95),
            ):
                buf += resp.text
                if not thought and "</think>" in buf:
                    thought = resp.generation_tokens
            text = parse(buf.split("</think>")[-1]) if thought else ""
            ok = False
            try:
                ec = synth(semantics, text)
                result = (
                    "not a valid involution or alignment"
                    if not ec
                    else "valid expression"
                )
            except ValueError:
                result = "format"
                ec = None
            if ec:
                script = body("={fuel,hist}", ec)
                ok = check(t, script, True)["ok"]
                if ok:
                    released = game(i, "demo")[0].render(script)
                    assert compile_ec(released, replay=True)[0]
                    (ROOT / f"examples/Derived_{i}_{label}.ec").write_text(released)
            rows.append(
                {
                    "variant": i,
                    "mode": label,
                    "tag_hash": sha(tag),
                    "expression": ec,
                    "semantic": result,
                    "verified": ok,
                    "generated": resp.generation_tokens,
                    "thought": thought,
                    "seconds": round(time.monotonic() - start, 2),
                }
            )
            write(
                OUT / "synthesis.json",
                {"teacher_hash": DIGEST, "probe": guard(), "rows": rows},
            )
            print(i, label, result, ok, flush=True)


if __name__ == "__main__":
    main()
