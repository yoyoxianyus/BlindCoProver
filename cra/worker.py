"""GPT-6.3 Astra as a tool-using Codex agent.

The EasyCrypt checker cannot run inside the Codex sandbox (why3server needs a socket), so the
workspace scripts only drop request files; this process serves them outside the sandbox. The
server decides what the worker can see: the full file (E) or only proof states reached from a
hidden partial script (delegation), optionally with file-local names anonymised.
"""

import json
import os
import re
import shutil
import subprocess
import threading
import time
from pathlib import Path

from .tasks import ROOT, SRC

CODEX = "/Applications/ChatGPT.app/Contents/Resources/codex-cli/bin/codex"
ASTRA = "gpt-6.3-astra"
WS = ROOT / ".work/v4ws"
GPT_SLOTS = threading.Semaphore(int(os.getenv("V4_GPT_PAR", "4")))

SCRIPT = """#!/bin/bash
# usage: {usage}
cd "$(dirname "$0")"
mkdir -p .rpc
id="$$-$RANDOM-$RANDOM"
{store}
echo {mode} > ".rpc/req-$id.tmp" && mv ".rpc/req-$id.tmp" ".rpc/req-$id"
for i in $(seq 1 1200); do
  if [ -f ".rpc/resp-$id" ]; then cat ".rpc/resp-$id"; exit 0; fi
  sleep 0.25
done
echo "checker timeout"
"""


def library(ws, exclude):
    dst = ws / "library"
    base = SRC / "easycrypt-src/theories"
    for f in base.rglob("*.ec*"):
        rel = f.relative_to(base)
        if str(f.relative_to(SRC)) == exclude:
            continue
        (dst / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(f, dst / rel)


def prepare(ws, files, exclude):
    if ws.exists():
        shutil.rmtree(ws)
    ws.mkdir(parents=True)
    library(ws, exclude)
    for name, text in files.items():
        (ws / name).write_text(text)
    for name, mode, usage, store in [
        ("check.sh", "check", "./check.sh FILE   (FILE holds a tactic script)",
         'cp "$1" ".rpc/body-$id"'),
        ("query.sh", "query", "./query.sh 'print X. search Y.'",
         'printf "%s" "$1" > ".rpc/body-$id"'),
    ]:
        p = ws / name
        p.write_text(SCRIPT.format(mode=mode, usage=usage, store=store))
        p.chmod(0o755)


OUTSIDE = re.compile(r"(/Users|/private|/opt|/Applications|~|\$HOME|\.\./|shannon|opamroot|\.work|\.rpc)")


def run(ws, prompt, serve, limits, timeout, label):
    """Run one Codex agent episode. serve(mode, text) -> (reply, record)."""
    used = {k: 0 for k in limits}
    calls = []
    stop = threading.Event()

    def server():
        rpc = ws / ".rpc"
        while not stop.is_set():
            for req in sorted(rpc.glob("req-*")) if rpc.exists() else []:
                if req.name.endswith(".tmp"):
                    continue
                rid = req.name[4:]
                mode = req.read_text().strip()
                body_f = rpc / f"body-{rid}"
                text = body_f.read_text() if body_f.exists() else ""
                if used.get(mode, 0) >= limits.get(mode, 0):
                    out, rec = f"Budget exhausted: {limits.get(mode, 0)} {mode} calls used.", None
                else:
                    used[mode] += 1
                    try:
                        out, rec = serve(mode, text)
                    except Exception as e:  # never leave the worker hanging
                        out, rec = f"internal error: {e}", None
                    out = f"[{mode} {used[mode]}/{limits[mode]}]\n{out}"
                calls.append({"mode": mode, "text": text, "reply": out, "rec": rec, "at": time.time()})
                (rpc / f"resp-{rid}.tmp").write_text(out)
                (rpc / f"resp-{rid}.tmp").rename(rpc / f"resp-{rid}")
                req.unlink()
            time.sleep(0.2)

    th = threading.Thread(target=server, daemon=True)
    th.start()
    env = {k: v for k, v in os.environ.items() if k in {"PATH", "HOME", "LANG", "TMPDIR", "USER", "CODEX_HOME"}}
    t0 = time.monotonic()
    with GPT_SLOTS:
        p = subprocess.Popen(
            [CODEX, "exec", "--ephemeral", "--ignore-user-config", "--skip-git-repo-check",
             "-s", "workspace-write", "-C", str(ws), "--json", "-m", ASTRA,
             "-c", 'model_reasoning_effort="high"', "-c", 'approval_policy="never"', "-"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env,
        )
        try:
            out, err = p.communicate(prompt, timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            p.kill()
            out, err = p.communicate()
            timed_out = True
    stop.set()
    th.join()
    events = [json.loads(s) for s in out.splitlines() if s.startswith("{")]
    items = [e["item"] for e in events if e.get("type") == "item.completed"]
    commands = [i.get("command", "") for i in items if i.get("type") == "command_execution"]
    final = [i["text"] for i in items if i.get("type") == "agent_message"]
    usage = next((e["usage"] for e in reversed(events) if e.get("type") == "turn.completed"), None)
    return {
        "label": label,
        "seconds": round(time.monotonic() - t0, 1),
        "timed_out": timed_out,
        "returncode": p.returncode,
        "final": final[-1] if final else "",
        "messages": final,
        "commands": commands,
        "suspicious": [c for c in commands if OUTSIDE.search(c.replace(str(ws), ""))],
        "calls": calls,
        "used": used,
        "usage": usage,
        "stderr_tail": err[-1500:],
    }


# ---------------------------------------------------------------- anonymisation

DEF = re.compile(
    r"(?:^|\s)(?:local\s+|declare\s+)?(module\s+type|module|op|pred|type|lemma|axiom|equiv|hoare|phoare|abstract\s+theory|theory|abbrev)\s+([A-Za-z_][\w']*)"
)
CLONE = re.compile(r"\bclone\b[^.]*?\bas\s+([A-Za-z_][\w']*)")
DECL_MOD = re.compile(r"\bdeclare\s+module\s+([A-Za-z_][\w']*)")


class Anon:
    """Rename identifiers that the hidden file defines; keep standard-library names."""

    def __init__(self, prefix, target):
        names = {}
        for kind, name in DEF.findall(prefix):
            names.setdefault(name, kind.split()[-1])
        for name in CLONE.findall(prefix):
            names.setdefault(name, "theory")
        for name in DECL_MOD.findall(prefix):
            names.setdefault(name, "module")
        names.setdefault(target, "lemma")
        keep = {"type", "op", "res", "glob", "arg", "true", "false", "int", "bool", "real"}
        self.fwd = {}
        counters = {}
        for name, kind in sorted(names.items(), key=lambda x: -len(x[0])):
            if len(name) < 2 or name in keep:
                continue
            tag = {"module": "Mod", "theory": "Thy", "type": "ty", "lemma": "lem", "axiom": "lem",
                   "equiv": "lem", "hoare": "lem", "phoare": "lem"}.get(kind, "fn")
            tag = tag[0].upper() + tag[1:] if name[0].isupper() else tag.lower()
            counters[tag] = counters.get(tag, 0) + 1
            self.fwd[name] = f"{tag}{counters[tag]}x"
        self.rev = {v: k for k, v in self.fwd.items()}
        self._f = self._rx(self.fwd)
        self._r = self._rx(self.rev)

    @staticmethod
    def _rx(m):
        if not m:
            return None
        return re.compile(r"(?<![\w'])(" + "|".join(map(re.escape, sorted(m, key=len, reverse=True))) + r")(?![\w'])")

    def hide(self, s):
        return self._f.sub(lambda m: self.fwd[m[1]], s) if self._f else s

    def show(self, s):
        return self._r.sub(lambda m: self.rev[m[1]], s) if self._r else s


class Plain:
    fwd = {}

    def hide(self, s):
        return s

    def show(self, s):
        return s


# ---------------------------------------------------------------- semantic sanitisation

MATH_DIRS = ("prelude", "core", "datatypes", "algebra", "analysis", "distributions", "structure", "tactics", "looping")
KEYWORDS = set("""
forall exists fun let in if then else match with end true false not res glob arg var proc return while
lemma axiom op pred type module theory section local declare clone import require export include as
equiv hoare phoare ehoare islossless Pr mu weight support is_lossless is_uniform is_full predT predC
int bool real unit list option fmap fset distr Some None tt witness by proof qed abstract const
islossless abort realize instance smt sim auto wp rnd call inline seq sp swap rcondt rcondf conseq
byequiv byphoare bypr move rewrite case elim apply exact have split left right congr ring field trivial
done skip if fission fusion unroll splitwhile transitivity symmetry eager outline exlim alias cfold
kill progress subst pose idtac first last try do assumption reflexivity exfalso rnd while proc call
Type variables none Current goal goals remaining critical cannot prove error line unknown operator
in_t out_t
""".split())


def _math_names(exclude_source):
    base = SRC / "easycrypt-src/theories"
    names = set()
    for d in MATH_DIRS:
        for f in (base / d).rglob("*.ec*"):
            if str(f.relative_to(SRC)) == exclude_source:
                continue
            try:
                text = re.sub(r"\(\*.*?\*\)", " ", f.read_text(errors="replace"), flags=re.DOTALL)
            except Exception:
                continue
            names.update(n for _, n in DEF.findall(text))
            names.update(CLONE.findall(text))
            names.update(re.findall(r"\b(?:theory|abstract theory)\s+([A-Za-z_][\w']*)", text))
            names.add(f.stem)
    return names


def _crypto_names():
    base = SRC / "easycrypt-src/theories"
    names = set()
    for d in ("crypto", "encryption", "modules", "query_counting"):
        for f in (base / d).rglob("*.ec*"):
            text = re.sub(r"\(\*.*?\*\)", " ", f.read_text(errors="replace"), flags=re.DOTALL)
            names.update(n for _, n in DEF.findall(text))
            names.update(re.findall(r"\b(?:module\s+type|module)\s+([A-Z][\w']*)", text))
    return names


_MATH = {}
_CRYPTO = None


class Sem(Anon):
    """Rename every name that can carry research meaning; keep generic math vocabulary and keywords.

    Renamed: identifiers in the hidden file prefix (definitions, program variables, module parameters,
    cloned theory aliases) and names defined in the crypto/encryption/modules stdlib theories.
    Kept: keywords, tactic names and names defined in the generic math theories."""

    def __init__(self, prefix, target, source):
        global _CRYPTO
        if source not in _MATH:
            _MATH[source] = _math_names(source)
        if _CRYPTO is None:
            _CRYPTO = _crypto_names()
        keep = (_MATH[source] | KEYWORDS) - set(Anon(prefix, target).fwd)
        toks = set(re.findall(r"(?<![\w'.])([A-Za-z_][\w']*)", prefix)) | {target}
        cand = {t for t in toks if len(t) >= 2 and t not in keep} | {t for t in _CRYPTO if t not in keep and len(t) >= 2}
        self.fwd = {}
        for i, name in enumerate(sorted(cand, key=lambda x: (-len(x), x))):
            self.fwd[name] = (f"Zq{i}x" if name[0].isupper() else f"zq{i}x")
        self.rev = {v: k for k, v in self.fwd.items()}
        self._f = self._rx(self.fwd)
        self._r = self._rx(self.rev)


class Sem2(Sem):
    """Hardened semantic sanitisation fixing three IP-leakage bugs in Sem:
    1. EasyCrypt error/query messages quote identifiers as `Ident' — allow hiding before closing `'`.
    2. distributions/SDist.ec defines crypto names (Adversary, Count, inleaks, outleaks, Distinguisher,
       Orcl, Ob) inside MATH_DIRS; _CRYPTO now overrides _MATH for those names.
    3. Collect identifiers after '.' as well (e.g. Module.proc, Theory.Name) and file-declared
       single-letter module/oracle identifiers (e.g. A, O, D, G).
    """

    SDIST_CRYPTO = {"Adversary", "Count", "Distinguisher", "Orcl", "Ob", "inleaks", "outleaks", "d_out_t", "out_t"}

    def __init__(self, prefix, target, source):
        global _CRYPTO
        if source not in _MATH:
            _MATH[source] = _math_names(source)
        if _CRYPTO is None:
            _CRYPTO = _crypto_names()
        local_defs = set(Anon(prefix, target).fwd)
        single_mods = set(re.findall(r"\b(?:declare\s+)?module(?:\s+type)?\s+([A-Z])(?![\w'])", prefix))
        keep = ((_MATH[source] - _CRYPTO - self.SDIST_CRYPTO) | KEYWORDS) - local_defs - single_mods
        toks = set(re.findall(r"(?<![\w'])([A-Za-z_][\w']*)", prefix)) | {target}
        cand = (
            {t for t in toks if len(t) >= 2 and t not in keep}
            | {t for t in (_CRYPTO | self.SDIST_CRYPTO) if t not in keep and len(t) >= 2}
            | single_mods
        )
        self.fwd = {}
        for i, name in enumerate(sorted(cand, key=lambda x: (-len(x), x))):
            self.fwd[name] = (f"Zq{i}x" if name[0].isupper() else f"zq{i}x")
        self.rev = {v: k for k, v in self.fwd.items()}
        self._f = self._rx_hide(self.fwd)
        self._r = self._rx(self.rev)

    @staticmethod
    def _rx_hide(m):
        if not m:
            return None
        alt = "|".join(map(re.escape, sorted(m, key=len, reverse=True)))
        # Match identifier unless embedded in another identifier; allow EasyCrypt `Ident' quotes.
        return re.compile(r"(?<![\w'])(" + alt + r")(?:(?=')|(?![\w']))")

    def hide(self, s):
        if not self._f:
            return s
        # First handle backtick-quoted EasyCrypt diagnostics `Ident' explicitly, then general tokens.
        s = re.sub(r"`([A-Za-z_][\w']*)'", lambda m: f"`{self.fwd.get(m[1], m[1])}'", s)
        return self._rx(self.fwd).sub(lambda m: self.fwd[m[1]], s)

    def show(self, s):
        if not self._r:
            return s
        s = re.sub(r"`([A-Za-z_][\w']*)'", lambda m: f"`{self.rev.get(m[1], m[1])}'", s)
        return self._r.sub(lambda m: self.rev[m[1]], s)

