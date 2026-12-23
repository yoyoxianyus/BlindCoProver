"""One public, task-independent two-card consultation in every slot."""

import argparse
import random
import re
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor

from .providers import codex
from .run import write
from .tasks import ROOT, sha

DIR = ROOT / "results/live/cover"
QUESTION = """No tools, external actions or files. Write two independent compact reference cards on EasyCrypt r2026.10 local tactic mechanics for an executor. There is no target available. Do not design an overall proof, speculate about an application, or ask for more data. Supply concrete syntax with tiny generic examples, not prose alone. Return exactly <A>...</A><B>...</B>. A should cover local debugging, missing names, tactic argument conventions, parsing, sequencing, unfinished goals and scope. B should cover common local transformations involving rewriting, supports, finite distributions, equality of probabilities, relational and ordinary program-logic tactics, losslessness and SMT. Focus on idioms that are correct in EasyCrypt. No admissions or tool directives."""


def slots(n):
    order = list(range(n))
    random.Random(70119).shuffle(order)
    return order


def card(r, a):
    match = re.search(f"<{a}>(.*?)</{a}>", r["reply"], re.DOTALL)
    return match[1].strip() if match else ""


def send(i):
    path = DIR / f"{i:03d}.json"
    if path.exists():
        return
    start = time.monotonic()
    try:
        msg, meta = codex(QUESTION, "card")
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as exc:
        msg, meta = "", {"failed": type(exc).__name__}
    write(
        path,
        {
            "question": QUESTION,
            "digest": sha(QUESTION),
            "effort": "high",
            "reply": msg,
            "seconds": round(time.monotonic() - start, 3),
            **meta,
        },
    )
    print("slot", i, "complete" if msg else "unavailable", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--subscription", action="store_true", required=True)
    p.add_argument("-j", default=4, type=int)
    args = p.parse_args()
    with ThreadPoolExecutor(args.j) as ex:
        list(ex.map(send, range(72)))
