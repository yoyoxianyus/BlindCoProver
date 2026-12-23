"""Run on a trusted, standalone EasyCrypt prefix with one open final statement."""

import argparse
import json
import re
from dataclasses import replace
from pathlib import Path

from .checker import check, compile_ec
from .evolve import entries, first
from .library import HEAD, OUT, extract, materials
from .prompt import build
from .run import solve
from .tasks import ROOT, Task, sha


def goal(path):
    src = path.read_text().strip()
    if re.search(r"\b(?:admit|admitted|abort|sorry|pragma|exit)\b", src, re.IGNORECASE):
        raise ValueError("Remove admissions, pragmas and control directives")
    parts = list(re.finditer(r"(?m)^(?:equiv|lemma|hoare|phoare)\s+\w+", src))
    if not parts:
        raise ValueError("Expected an open final statement")
    last = src[parts[-1].start() :]
    if re.search(r"\b(?:proof|qed)\.", last) or not src.endswith("."):
        raise ValueError("End the file immediately after the last theorem statement")
    return Task("public", "goal_" + sha(src)[:20], path.name, src, "", "", last)


def strategy(t, mode):
    """Use only frozen public advice. No goal-dependent request to a teacher."""
    if mode == "baseline":
        return t, (ROOT / "skills/B.txt").read_text(), "B"
    source = int(mode.startswith("teacher"))
    text = materials()[source]
    if mode.endswith("-library"):
        if not t.prefix.startswith(HEAD):
            raise ValueError("Use the BitWord import header in AdaptiveShares.goal")
        data = json.loads((OUT / "frozen.json").read_text())["sources"][source]
        helpers = data["library"]
        candidates = dict(extract(text))
        if data["material"] != sha(text) or any(
            candidates.get(k) != v for k, v in helpers.items()
        ):
            raise ValueError("Library does not match its frozen material")
        if any(re.search(r"\b" + name + r"\b", t.prefix) for name in helpers):
            raise ValueError("A library name is already in use in this goal")
        prefix = HEAD + "\n".join(helpers.values()) + "\n" + t.prefix[len(HEAD) :]
        t = replace(t, prefix=prefix)
    return t, text, mode


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ["verify", "prompt", "check", "prove"]:
        p = sub.add_parser(name)
        p.add_argument("file", type=Path)
        if name != "verify":
            p.add_argument(
                "--strategy",
                choices=(
                    "baseline",
                    "raw",
                    "teacher",
                    "raw-library",
                    "teacher-library",
                ),
                default="baseline",
            )
        if name == "check":
            p.add_argument("tactics", type=Path)
        if name == "prove":
            p.add_argument(
                "--send-public-to-deepseek", action="store_true", required=True
            )
    a = ap.parse_args()
    if a.cmd == "verify":
        src = a.file.read_text()
        if re.search(
            r"\b(?:admit|admitted|abort|sorry|exit|pragma|axiom|undo|prover)\b",
            src,
            re.IGNORECASE,
        ):
            raise SystemExit("Disallowed admission, axiom or control directive")
        ok, msg = compile_ec(src, a.file.suffix == ".eca", True)
        print("Accepted by EasyCrypt" if ok else msg)
        raise SystemExit(0 if ok else 1)
    t, notes, arm = strategy(goal(a.file), a.strategy)
    if a.cmd == "prompt":
        print(build(t, notes))
        return
    if a.cmd == "check":
        result = check(t, a.tactics.read_text().strip(), True)
        print(json.dumps(result, indent=2))
        raise SystemExit(0 if result["ok"] else 1)
    ok, msg = compile_ec(t.render(""))
    if ok or "incomplete proof" not in msg:
        raise SystemExit("Check the statement locally before sending. " + msg[-350:])
    solve(t, arm, notes)
    _, body = first(entries(t.split, arm, t))
    if not body:
        raise SystemExit("No verified proof for " + t.name)
    r = check(t, body, replay=True)
    if not r["ok"]:
        raise SystemExit("Replay failure: " + r["message"])
    out = ROOT / "results/public" / arm / t.name / "Verified.ec"
    out.write_text(t.render(body))
    print(out)


if __name__ == "__main__":
    main()
