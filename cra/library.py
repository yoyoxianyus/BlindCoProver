"""Build an executable lemma library from frozen public artifacts, without network."""

import json
import re

from .checker import compile_ec, valid
from .local_score import guard
from .run import write
from .tasks import ROOT, sha
from .teacher_api import OUT as API
from .teacher_api import source

OUT = ROOT / "reports/library"
HEAD = (
    "require import AllCore List Distr.\nrequire BitWord.\nclone import BitWord as W.\n"
)
IDENTITIES = [
    "(p +^ a) +^ a = p",
    "p +^ a +^ b +^ a +^ b = p",
    "p +^ a +^ b +^ b +^ a = p",
    "(a +^ p) +^ b = p +^ (a +^ b)",
]


def materials():
    pack = json.loads((API / "frozen.json").read_text())
    assert sha(source()) == pack["source_hash"]
    assert sha(pack["guide"]) == pack["guide_hash"]
    return [source(), pack["guide"]]


def extract(text):
    # Restrict the grammar to purely equational word statements and tactic bodies.
    for m in re.finditer(
        r"(?m)^lemma (\w+) \([a-z ]+ : word\)\s*:\s*[a-z =+^()\s]+\.\s*proof\.([\s\S]*?)qed\.",
        text,
    ):
        if valid(m[2].strip()):
            yield m[1], m[0]


def measure(lib):
    base = HEAD + "\n".join(lib.values()) + "\nop wrap : word -> word.\n"
    outcomes = []
    for i, eq in enumerate(IDENTITIES):
        x, y = eq.split(" = ")
        for depth in range(2):
            x, y = f"wrap ({x})", f"wrap ({y})"
            src = (
                base
                + f"lemma probe (p a b : word) : {x} = {y}.\nproof. by smt({' '.join(lib)}). qed.\n"
            )
            ok, msg = compile_ec(src, replay=True)
            outcomes.append(
                {"probe": [i, depth + 1], "ok": ok, "error": "" if ok else msg[-250:]}
            )
    return outcomes


def build():
    guard()
    assert not (OUT / "frozen.json").exists()
    initial = measure({})
    by_source = []
    for text in materials():
        library = {}
        history = []
        passed = {i for i, x in enumerate(initial) if x["ok"]}
        for name, lemma in extract(text):
            new = {**library, name: lemma}
            ok, err = compile_ec(HEAD + "\n".join(new.values()), replay=True)
            outcomes = measure(new) if ok else []
            hits = {i for i, x in enumerate(outcomes) if x["ok"]}
            promote = ok and hits > passed
            history.append(
                {
                    "name": name,
                    "checked": ok,
                    "error": err[-300:] if not ok else "",
                    "outcomes": outcomes,
                    "promoted": promote,
                }
            )
            if promote:
                passed, library = hits, new
            print(name, ok, len(hits), promote, flush=True)
        by_source.append(
            {"material": sha(text), "library": library, "history": history}
        )
    write(
        OUT / "frozen.json",
        {
            "plan": sha((OUT / "plan.md").read_text()),
            "initial": initial,
            "sources": by_source,
        },
    )


if __name__ == "__main__":
    build()
