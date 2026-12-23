"""Local conditional next-token ranking. No network client or generative sampling."""

import errno
import json
import re
import socket

from .public_pack import OUT, sample
from .run import write
from .tasks import ROOT, sha

WORDS = [
    "move",
    "rewrite",
    "proc",
    "apply",
    "elim",
    "case",
    "have",
    "byequiv",
    "byphoare",
    "conseq",
    "smt",
    "auto",
    "wp",
    "sim",
    "rnd",
    "call",
    "exact",
    "split",
    "inline",
    "bypr",
    "transitivity",
]
MASK = re.compile(r"\b(" + "|".join(WORDS) + r")\b")
GROUPS = {"dev": 32, "validation": 12, "holdout": 24}


def guard():
    out = []
    for kind, host in [(socket.AF_INET, "127.0.0.1"), (socket.AF_INET6, "::1")]:
        with socket.socket(kind) as sock:
            try:
                sock.connect((host, 9))
            except OSError as e:
                if e.errno in (errno.EPERM, errno.EACCES):
                    out.append(e.errno)
                    continue
            raise RuntimeError("Run under scripts/offline.sh")
    return out


class Local:
    def __init__(self):
        self.probe = guard()
        from mlx_lm import load

        self.model, self.tok = load(str(ROOT / ".work/ds7"))

    def score(self, query, options):
        import mlx.core as mx

        letters = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"[: len(options)]
        prompt = (
            query
            + "\n"
            + "\n".join(f"{l}. {v}" for l, v in zip(letters, options))
            + "\nAnswer with the single most suitable option letter.\nAnswer:"
        )
        ids = self.tok.encode(prompt)
        indices = [self.tok.encode(" " + c, add_special_tokens=False) for c in letters]
        assert all(len(i) == 1 for i in indices)
        logits = self.model(mx.array([ids]))[0, -1]
        vals = logits[mx.array([i[0] for i in indices])].astype(mx.float32)
        return [round(v, 5) for v in (vals - vals.max()).tolist()]


def features(t):
    m = MASK.search(t.reference)
    if not m:
        raise ValueError(t.name)
    left, right = t.reference[: m.start()], t.reference[m.end() :]
    line = " ".join(t.goal.split())
    cue = right.strip()
    attrs = [
        "goal=" + line.removeprefix("local ").split()[0],
        "before=" + left.strip()[-6:],
        "after=" + cue[:1],
        "next=" + re.sub("[A-Za-z_0-9]+", "X", cue)[:4],
        "lead=" + re.sub("[A-Za-z_0-9]+", "X", right)[:3],
        "separator=" + str(bool(re.match("^\\s", right))),
    ]
    for token in ("Pr[", "islossless", "forall", "=>", "==>", "~", "={", "<=", "\\in"):
        if token in line:
            attrs.append("has=" + token)
    for token in (
        "inline",
        "wp",
        "smt",
        "rnd",
        "rewrite",
        "while",
        "proc",
        "call",
        "sim",
    ):
        if re.search(r"\b" + token + r"\b", right[:100]):
            attrs.append("tail=" + token)
    q = (
        "Fill the missing EasyCrypt tactic [MASK] in a checked proof. Use the goal, syntax and following commands.\n"
        + line[:450]
        + "\nproof. "
        + left[-90:]
        + "[MASK]"
        + right[:210]
    )
    return q, attrs, m[0]


def main():
    model = Local()
    teacher = json.loads((OUT / "teacher.json").read_text())
    scores = {}
    for g, n in GROUPS.items():
        scores[g] = []
        for t in sample(g, n):
            q, attrs, y = features(t)
            x = {
                "source": t.source,
                "name": t.name,
                "hash": t.fingerprint,
                "attrs": attrs,
                "target": y,
            }
            for key, hint in [
                ("plain", ""),
                ("guided", teacher["pack"]["fill"] + "\n"),
            ]:
                x[key] = model.score(hint + q, WORDS)
            scores[g].append(x)
            if len(scores[g]) % 8 == 0:
                print(g, len(scores[g]), flush=True)
        write(
            OUT / "scores.json",
            {
                "groups": scores,
                "words": WORDS,
                "probe": model.probe,
                "teacher_digest": sha((OUT / "teacher.json").read_text()),
            },
        )


if __name__ == "__main__":
    main()
