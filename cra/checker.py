"""Untrusted strings go into one tactic hole only. Clean temporary dir per call."""

import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

from .tasks import ROOT, sha

W = ROOT / ".work"
BIN = W / "opamroot/cra/bin"
DENY = re.compile(
    r"\b(?:admit(?:ted)?|sorry|abort|axiom(?:atized)?|declare|realize|lemma|theorem|qed|proof|undo|pragma|prover|timeout|why3|dump|require|import|export|include|hint|clone|module|theory|section|end|exit|fail|debug|print|search|locate|restart|cheat|unsafe|nosmt|nolocals|quorum)\b",
    re.IGNORECASE,
)


def valid(body):
    return bool(
        body
        and len(body) <= 8400
        and body.isascii()
        and body.rstrip().endswith(".")
        and not DENY.search(body)
        and not any(s in body for s in ("(*", "*)", '"', "\x00"))
    )


def compile_ec(src, abstract=False, replay=False):
    env = {
        "PATH": os.pathsep.join(
            map(
                str,
                [
                    BIN,
                    W / "cvc5-macOS-arm64-static/bin",
                    ROOT / ".venv/bin",
                    "/usr/bin",
                    "/bin",
                ],
            )
        ),
        "DYLD_LIBRARY_PATH": str(W / "native/lib"),
        "LANG": "en_US.UTF-8",
    }
    with tempfile.TemporaryDirectory() as d:
        env.update(HOME=d, TMPDIR=d)
        f = Path(d) / ("Challenge.eca" if abstract else "Challenge.ec")
        f.write_text(src)
        args = ["compile", "-no-eco", "-script"] if replay else ["llm", "-lastgoals"]
        args = [
            str(BIN / "easycrypt"),
            *args,
            "-why3",
            str(W / "why3.conf"),
            "-p",
            "Z3",
            "-p",
            "CVC5",
            "-timeout",
            "3",
            f.name,
        ]
        try:
            p = subprocess.run(
                args,
                check=False,
                cwd=d,
                env=env,
                timeout=24,
                capture_output=True,
                text=True,
                errors="replace",
            )
        except subprocess.TimeoutExpired:
            return False, "Checker timeout"
        msg = (
            (p.stdout + "\n" + p.stderr)
            .strip()
            .replace(d, "<scratch>")
            .replace(str(ROOT), "<root>")
        )
        return p.returncode == 0, msg[-1600:]


def check(t, body, replay=False):
    if not valid(body):
        return {
            "ok": False,
            "message": "Empty, malformed or prohibited proof body. Return tactics only.",
        }
    start = time.monotonic()
    src = t.render(body)
    ok, msg = compile_ec(src, t.source.endswith(".eca"), replay)
    return {
        "ok": ok,
        "message": "" if ok else msg,
        "seconds": round(time.monotonic() - start, 3),
        "sha256": sha(src),
    }
