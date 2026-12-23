"""v4: one interactive proving loop shared by A (DeepSeek), B (DeepSeek + live GPT) and E (GPT).

Every executor gets the same file prefix, the same checker budget and the same library search tool.
B may additionally <ask> GPT; GPT sees only the text DeepSeek chooses to send.
"""

import argparse
import json
import os
import re
import threading
import time
import traceback
import uuid
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from .checker import check, compile_ec
from .providers import FLASH, LEDGER, account, codex, request
from .public_pack import sample
from . import worker
from .tasks import ROOT, SRC, Task, clean, tasks

OUT = ROOT / "results/v4"
CODEX_BIN = "/Applications/ChatGPT.app/Contents/Resources/codex-cli/bin"
ASTRA = "gpt-6.3-astra"
MAX_TURNS = 20
MAX_CHECKS = 10
MAX_ASKS = 3
MAX_DELEGATE = 2


def max_del(arm):
    return 4 if arm in ("Bpure", "Btier") else MAX_DELEGATE


DELEGATE_ARMS = ("Bdel", "Banon", "Bsem", "Bsem2", "Bsemp", "Bmix", "Bpure")
PURE_ARMS = ("Bpure",)
SEM_ARMS = ("Bsem", "Bsem2", "Bsemp", "Bmix")
PROGRESS_ARMS = ("Bsemp", "Bmix")
LEMMA_ARMS = ("Babs", "Bmix")
MAX_LEMMAS = 3
ABS_PREAMBLE = ("require import AllCore List Distr DBool DInterval FSet SmtMap StdOrder StdBigop StdRing "
                "IntDiv RealExp Finite Mu_mem DList DMap DProd.")
FORCE_AFTER_CHECKS = 3
FORCE_AFTER_TURN = 8
DEL_LIMITS = {"check": 8, "query": 12}
E_LIMITS = {"check": MAX_CHECKS, "query": 20}
ROUND_CAP = float(os.getenv("V4_ROUND_CAP", "100"))  # CNY for this round, on top of the ledger
CHECKS = threading.Semaphore(4)
GPT = threading.Semaphore(int(os.getenv("V4_GPT_PAR", "4")))
DENIED = (
    "admit, admitted, sorry, abort, axiom, declare, realize, lemma, theorem, qed, proof, undo, "
    "pragma, prover, timeout, why3, dump, require, import, export, include, hint, clone, module, "
    "theory, section, end, exit, fail, debug, print, search, locate, restart, cheat, unsafe, nosmt, "
    "nolocals, quorum"
)


# ---------------------------------------------------------------- tasks

def all_tasks():
    out = {}
    for i, t in enumerate(tasks("test")):
        out[f"test/{i:02d}"] = t
    for i, t in enumerate(sample("holdout", 12)):
        out[f"holdout/{i:02d}"] = t
    return out


def hard_tasks(n=30, min_lines=17):
    """Longest-proof verified pool items whose source files are not used by the main 40 tasks."""
    from .tasks import extract
    used = {t.source for t in all_tasks().values()}
    rows = [json.loads(l) for l in (ROOT / ".local/pool.jsonl").open()]
    out = []
    for r in rows:
        if r["status"] != "verified" or r["split"] == "holdout":
            continue
        try:
            t = extract("hard", r["source"].split("theories/")[1], r["name"])
        except Exception:
            continue
        n_lines = len([x for x in t.reference.splitlines() if x.strip()])
        if t.source not in used and n_lines >= min_lines:
            out.append((n_lines, t.source, t.name, t))
    out.sort(key=lambda x: (-x[0], x[1], x[2]))
    return {f"hard/{i:02d}": x[3] for i, x in enumerate(out[:n])}


def stripped_tasks():
    """Final theorems with every earlier lemma (statement and proof) removed from the context."""
    import dataclasses
    from .checker import compile_ec
    base = all_tasks()
    pick = ["test/04", "test/15", "test/18", "test/27", "test/23", "test/01", "holdout/05", "holdout/10",
            "holdout/04", "holdout/09"]
    out = {}
    for k in pick:
        t = base[k]
        body = t.prefix[: t.prefix.rindex(t.goal)]
        rx = re.compile(r"(?ms)^\s*(?:local\s+)?(?:lemma|equiv|hoare|phoare)\s+[\w']+.*?\bproof\..*?\bqed\.\s*")
        stripped, removed = body, 0
        while True:
            m = rx.search(stripped)
            if not m:
                break
            stripped = stripped[: m.start()] + "\n" + stripped[m.end():]
            removed += 1
        stripped = re.sub(r"(?m)^\s*hint\s+.*?\.\s*$", "", stripped)
        nt = dataclasses.replace(t, split="stripped", prefix=stripped.rstrip() + "\n" + t.goal)
        ok, msg = compile_ec(nt.prefix + "\nproof.\nadmit.\nqed.\n" + nt.suffix, nt.source.endswith(".eca"))
        if ok and removed:
            out[f"stripped/{k.replace('/', '-')}"] = nt
        print(k, t.name, "removed", removed, "ok", ok, msg[-150:] if not ok else "")
    return out


def fresh_tasks():
    """Unpublished theorems written for this project (cra/fresh/*.ec); the last statement is the target."""
    out = {}
    for f in sorted((ROOT / "cra/fresh").glob("F*.ec")):
        text = f.read_text().strip()
        m = list(re.finditer(r"(?m)^\s*(?:local\s+)?(?:lemma|equiv|hoare|phoare)\s+([\w']+)", text))[-1]
        out[f"fresh/{f.stem[:3]}"] = Task("fresh", m[1], "fresh/" + f.name, text, "", "", text[m.start():].strip())
    return out


def bbm_tasks():
    """Bellare-Boldyreva-Micali (EUROCRYPT 2000) Tight Multi-Challenge ElGamal IND-CPA under DDH.
    Extracts all 8 decomposed lemmas (bbm/L1..L6) plus the monolithic single-shot theorem (bbm/mono)."""
    src = ROOT / "cra/bbm2000/BBM2000.ec"
    text = clean(src.read_text())
    names = [
        ("L1", "L1_rsr_lin_bij"),
        ("L2", "L2_cpa_ddh0"),
        ("L3a", "L3a_ddh1_flag"),
        ("L3b", "L3b_ddh1_mid_good"),
        ("L3c", "L3c_mid_ideal_good"),
        ("L4", "L4_ideal_half"),
        ("L5", "L5_bad_bound"),
        ("L6", "L6_tight_mq_elgamal"),
    ]
    out = {}
    for tag, name in names:
        t = re.search(r"(?m)^\s*(?:local +)?lemma\s+" + re.escape(name) + r"(?=[ :(\n])", text)
        p = re.search(r"\bproof\.([\s\S]*?)\bqed\.", text[t.start():])
        prefix = text[: t.start() + p.start()].rstrip()
        goal = prefix[t.start():].strip()
        out[f"bbm/{tag}"] = Task("bbm", name, "bbm2000/BBM2000.ec", prefix, "end section TightSecurity.\n", "", goal)
    # Monolithic version: strip ALL L1..L5 lemmas so ZERO helper lemmas or admits remain
    t6 = out["bbm/L6"]
    body = t6.prefix[: t6.prefix.rindex(t6.goal)]
    rx = re.compile(r"(?ms)^\s*(?:local\s+)?lemma\s+L[1-5][a-z]?_[\w']+.*?\bproof\..*?\bqed\.")
    stripped = rx.sub("", body)
    stripped = re.sub(r"\n\s*\n+", "\n", stripped).strip() + "\n" + t6.goal
    assert "admit" not in stripped, "bbm/mono still contains admit!"
    out["bbm/mono"] = Task("bbm", t6.name, "bbm2000/BBM2000.ec", stripped, "end section TightSecurity.\n", "", t6.goal)
    return out


def linexp_tasks():
    """Novel theorem: Tight Multi-User Hybrid Classical+PQ KEM under Adaptive Cross-User Linear Key Exposure."""
    src = ROOT / "cra/mu_linexp/MU_LinExp_HybridKEM.ec"
    text = clean(src.read_text())
    names = [
        ("L01", "L01_cl_correct", "end section TightLinearExposure.\n"),
        ("L02", "L02_admissible_examples", "end section TightLinearExposure.\n"),
        ("L03", "L03_secret_transform_identities", "end section TightLinearExposure.\n"),
        ("L04", "L04_translation_invariants", "end section TightLinearExposure.\n"),
        ("L05", "L05_ddh0_exact", "end section TightLinearExposure.\n"),
        ("L06a", "L06a_ddh1_zero_bridge", "end section TightLinearExposure.\n"),
        ("L06b", "L06b_ddh0_diff_factor", "end section TightLinearExposure.\n"),
        ("L06", "L06_ddh1_zero_branch", "end section TightLinearExposure.\n"),
        ("L07", "L07_fixed_witness_coupling", "end section TightLinearExposure.\n"),
        ("L08", "L08_witness_partition_cancel", "end section TightLinearExposure.\n"),
        ("L09a0", "L09a0_dvec_eq_ro_init", "end section TightLinearExposure.\n"),
        ("L09a", "L09a_vec_to_eager_ro", "end section TightLinearExposure.\n"),
        ("L09b", "L09b_eager_ro_to_fresh", "end section TightLinearExposure.\n"),
        ("L10a1", "L10a1_ddh1_b0_coin", "end section TightLinearExposure.\n"),
        ("L10a2", "L10a2_sim_real_coin", "end section TightLinearExposure.\n"),
        ("L10a", "L10a_ddh1_b0", "end section TightLinearExposure.\n"),
        ("L10b", "L10b_ddh1_b1", "end section TightLinearExposure.\n"),
        ("L10c", "L10c_sim_real_nonzero", "end section TightLinearExposure.\n"),
        ("L10", "L10_ddh1_nonzero_half", "end section TightLinearExposure.\n"),
        ("L11", "L11_main_classical_tight", "end section TightLinearExposure.\n"),
        ("L12", "L12_main_pq_tight", "end section PostQuantumBranch.\n"),
    ]
    out = {}
    for tag, name, suffix in names:
        t = re.search(r"(?m)^\s*(?:local +)?lemma\s+" + re.escape(name) + r"(?=[ :(\n])", text)
        p = re.search(r"\bproof\.([\s\S]*?)\bqed\.", text[t.start():])
        prefix = text[: t.start() + p.start()].rstrip()
        goal = prefix[t.start():].strip()
        out[f"linexp/{tag}"] = Task("linexp", name, "mu_linexp/MU_LinExp_HybridKEM.ec", prefix, suffix, "", goal)
    return out


def dev_tasks(n=24):
    return {f"dev/{i:02d}": t for i, t in enumerate(sample("dev", n))}


# ---------------------------------------------------------------- library search

_INDEX = None


def index():
    global _INDEX
    if _INDEX is None:
        rows = []
        base = SRC / "easycrypt-src/theories"
        for f in sorted(base.rglob("*.ec*")):
            try:
                text = clean(f.read_text(errors="replace"))
            except ValueError:
                continue
            rel = str(f.relative_to(SRC))
            for s in re.split(r"\.(?=\s)", text):
                s = " ".join(s.split())
                m = re.match(
                    r"(?:local\s+|declare\s+)?(lemma|axiom|op|pred|abbrev|type|equiv|hoare|phoare)\s+([\w']+)",
                    s,
                )
                if m:
                    rows.append((rel, m[2], s[:400] + ("..." if len(s) > 400 else "")))
        _INDEX = rows
    return _INDEX


def search(task, pattern):
    try:
        rx = re.compile(pattern)
    except re.error as e:
        return f"Invalid regex: {e}"
    hits = [
        f"[{rel.split('theories/')[1]}] {stmt}"
        for rel, name, stmt in index()
        if rel != task.source and name != task.name and rx.search(stmt)
    ]
    if not hits:
        return "No matches."
    shown = hits[:25]
    body = "\n".join(shown)
    if len(body) > 5000:
        body = body[:5000] + "\n...(truncated)"
    return f"{len(hits)} matches, showing {len(shown)}:\n" + body


def query(task, text):
    cmds = [c.strip() + "." for c in re.split(r"\.(?=\s|$)", text.strip()) if c.strip()]
    if not cmds or len(cmds) > 5:
        return "Give 1 to 5 commands, each ending with a period."
    out = []
    for c in cmds:
        if not re.match(r"(print|search|locate)\b", c) or any(x in c for x in ("(*", "*)", "\x00")) or not c.isascii():
            out.append(f"> {c}\nRejected: only print/search/locate commands are allowed.")
            continue
        src = task.prefix + "\nproof.\n" + c + "\nabort.\n" + task.suffix
        with CHECKS:
            ok, msg = compile_ec(src, task.source.endswith(".eca"))
        if not ok:
            msg = msg.split("[critical]")[-1].strip()
        out.append(f"> {c}\n{msg.strip() or '(no output)'}")
    return "\n\n".join(out)


# ---------------------------------------------------------------- transports

def ds_chat(messages, label, limit=393216):
    pin, pout = 2, 8  # conservative CNY per 1M tokens, cached input billed as uncached
    token = uuid.uuid4().hex
    size = sum(len(m["content"].encode()) for m in messages)
    account(token, ((size + 1024) * pin + limit * pout) / 1e6, label=label, state="reserved")
    last = None
    for attempt in range(3):
        try:
            data = request(
                "chat/completions",
                {
                    "model": FLASH,
                    "messages": messages,
                    "thinking": {"type": "enabled"},
                    "reasoning_effort": "high",
                    "max_tokens": limit,
                    "stream": False,
                },
                timeout=1800,
            )
            break
        except Exception as e:  # transient transport errors
            last = e
            time.sleep(20 * (attempt + 1))
    else:
        raise RuntimeError(f"deepseek failed: {last}")
    u = data["usage"]
    charge = (u["prompt_tokens"] * pin + u["completion_tokens"] * pout) / 1e6
    account(token, charge, label=label, state="complete", usage=u, model=data["model"])
    msg = data["choices"][0]["message"]
    return msg.get("content") or "", {
        "reasoning": msg.get("reasoning_content") or "",
        "usage": u,
        "finish": data["choices"][0]["finish_reason"],
        "cny_upper": charge,
    }


def gpt(prompt, label, timeout=900):
    os.environ["PATH"] = CODEX_BIN + os.pathsep + os.environ.get("PATH", "")
    last = None
    with GPT:
        for attempt in range(3):
            try:
                t0 = time.monotonic()
                text, meta = codex(prompt, label, model=ASTRA, timeout=timeout)
                meta["seconds"] = round(time.monotonic() - t0, 1)
                return text, meta
            except Exception as e:
                last = e
                time.sleep(15 * (attempt + 1))
    raise RuntimeError(f"gpt failed: {last}")


def round_spent(since):
    total = {}
    with LEDGER.open() as f:
        for row in map(json.loads, f):
            if row["at"] >= since:
                total[row["id"]] = row["cny_upper"] if row.get("state") == "complete" else 0.0
    return sum(total.values())


# ---------------------------------------------------------------- prompts

def system(task, arm):
    ask = ""
    if arm in DELEGATE_ARMS:
        hidden = {"Bdel": "", "Banon": " File-local names are anonymised in everything the worker sees."}.get(
            arm, " Every project-specific or cryptographic name is replaced by a neutral placeholder in "
            "everything the worker sees; only generic math vocabulary is kept.")
        if arm in PURE_ARMS:
            hidden = (" Privacy rule: you may only delegate when the FIRST remaining goal is a plain first-order "
                      "statement (no programs, Pr[..], hoare/equiv judgements). Do the program-logic steps yourself "
                      "(byequiv/byphoare, proc, inline, wp, rnd, call, auto, seq...) and delegate stubborn logical, "
                      "algebraic, arithmetic, list/map or distribution side conditions. The worker closes only that "
                      "first goal and returns its checked script; you then continue with the remaining goals.")
        if arm in PROGRESS_ARMS:
            hidden += (" Privacy rule: you may NOT hand over the top-level statement; first do the "
                       "game-level/structural steps yourself and delegate only a remaining sub-goal.")
        ask = f"""
<delegate>partial tactic script<note>optional message to the worker</note></delegate>
  Hand the rest of the proof to a strong external worker (a frontier model with its own
  checker access and the standard library sources, but WITHOUT this file).{hidden} Your partial
  script is run first (it may be empty); the worker only sees the goals that remain after it,
  plus your note, and may run up to {DEL_LIMITS['check']} checks of its own continuation. If the worker closes
  all remaining goals the task is solved; otherwise you get its best attempt and explanation.
  At most {max_del(arm)} delegations; they do not consume your checks. Do the parts you can do
  yourself, and delegate the hard core. Anything you put in the note is sent to the worker."""
    if arm in LEMMA_ARMS:
        ask += f"""
<lemma>standalone EasyCrypt lemma</lemma>
  Ask a strong external prover (a frontier model with its own checker) to prove a SELF-CONTAINED
  auxiliary lemma. It must type-check on its own after this preamble:
    {ABS_PREAMBLE}
  You may precede the lemma with abstract declarations (`type t.`, `op f : t -> t.`, `pred P : t.`,
  `op c : int.`) but no axioms. Write it as `lemma goal_lemma ... : ... .`. Names from this file and
  cryptographic vocabulary are rejected, and all your own names are neutralised before sending, so
  state the mathematical core generically (abstract types, ops and hypotheses). The prover sees ONLY
  that lemma. You get back a checked proof of the generic lemma; to use it, re-state the instance
  you need with `have` and adapt the proof. At most {MAX_LEMMAS} lemma requests; they do not consume
  your checks. Good uses: algebraic identities, probability/distribution facts, bigop sums,
  list/map/set invariants, arithmetic side conditions, generic loop or sampling facts."""
    if arm == "Bchat":
        ask = f"""
<ask>question</ask>
  Consult a stronger external expert (a frontier model that is very good at EasyCrypt and
  cryptographic proofs). The expert sees ONLY the text inside <ask>, not this conversation, so
  include everything they need: the relevant definitions, the exact statement, the current
  goals and errors, what you tried. The answer arrives in the next turn. You may ask at most
  {MAX_ASKS} times. Good uses: overall proof strategy, the right coupling/invariant for
  equiv/byequiv, probability bookkeeping, an auxiliary `have`, or a stubborn tactic step.
  Their suggestions are not verified; test them with <check>."""
    return f"""You are proving one lemma in EasyCrypt (version r2026.10). Z3 and CVC5 are available through smt.
The file context below ends with the target statement. Everything earlier in the file can be used.

Work interactively. Each reply must contain exactly ONE action, at the end of the reply:

<check>tactic script</check>
  Compile the complete proof body (without `proof.` and `qed.`). If the script is accepted but
  incomplete you receive the remaining goals at its end; otherwise the error with its location.
  You have {MAX_CHECKS} checks in total.

<search>python regex</search>
  Grep statements (lemmas, ops, preds; no proofs) of the EasyCrypt standard library theories.
  Matched case-sensitively against the full statement text; up to 25 hits are returned.
  Cloned/renamed names may not appear here; use <query> for what is in scope.

<query>print X. search pattern.</query>
  Run up to 5 EasyCrypt `print`, `search` or `locate` commands inside the target's proof
  context (e.g. `print FakeCommit.`, `search DBool.dbool.`, `search (_ ^ _) (_ * _).`).
  Names outside the current theory usually need their qualified form (e.g. DBool.dbool_ll).
{ask}
You have at most {MAX_TURNS} replies. The task succeeds as soon as one <check> closes the proof.
Script rules: ASCII only, must end with a period, no comments, no double quotes, and none of
these keywords: {DENIED}. Use `have` for intermediate facts.

EasyCrypt file context:
{task.prefix}
proof.
<YOUR SCRIPT>
qed.
"""


GPT_EXECUTOR_NOTE = """You are acting as a text-only agent. Do not run commands, read files or use any tools.
Reply with your reasoning briefly and end with exactly ONE action tag as specified.

"""

CONSULT = """You are an EasyCrypt (r2026.10) and cryptographic proof expert consulted by another
model that is working on a proof. You cannot run tools; answer from your own knowledge and reasoning.
Be concrete: if you can, give a complete tactic script; otherwise give the proof plan,
invariants and the exact tactics for the hard steps. Keep the answer under 900 words.

Question:
"""


ACTION = re.compile(r"<(check|search|query|ask|delegate|lemma)>(.*?)</\1>", re.DOTALL)


def parse(reply, arm):
    allowed = {"ask": ("Bchat",), "delegate": DELEGATE_ARMS, "lemma": LEMMA_ARMS}
    acts = [(k, v.strip()) for k, v in ACTION.findall(reply) if arm in allowed.get(k, (arm,))]
    if not acts:
        return None, None
    kind, body = acts[-1]
    if kind == "check":
        body = re.sub(r"(?i)^\s*proof\.\s*|\s*qed\.\s*$", "", body).strip()
        body = re.sub(r"^```\w*\s*|\s*```$", "", body).strip()
    return kind, body


# ---------------------------------------------------------------- GPT as a Codex agent

WORKER_RULES = """Rules: work only inside this directory; do not read or search anything outside it (the
library/ folder is the EasyCrypt standard library). Use ./check.sh and ./query.sh for EasyCrypt;
do not try to run easycrypt directly. Script rules: ASCII only, end with a period, no comments, no
double quotes, and none of these keywords: """ + DENIED + """.
When done, reply with the final script inside <proof>...</proof> (or your best attempt)."""


def full_serve(task):
    def serve(mode, text):
        if mode == "check":
            r = check(task, text.strip())
            return ("ACCEPTED: proof complete." if r["ok"] else r["message"]), r
        return query(task, text), None
    return serve


def run_E(tid, task, out):
    path = out / (tid.replace("/", "_") + ".json")
    if path.exists():
        return json.loads(path.read_text())
    ws = worker.WS / "E" / tid.replace("/", "_")
    context = task.prefix + "\nproof.\n  <YOUR SCRIPT>\nqed.\n" + task.suffix
    worker.prepare(ws, {"context.ec": context}, task.source)
    prompt = f"""You are proving one lemma in EasyCrypt (r2026.10, Z3 and CVC5 available through smt).
context.ec contains the file; replace <YOUR SCRIPT> with a tactic script that proves the last lemma.
Tools (run from this directory):
  ./check.sh FILE        compile context.ec with the script in FILE as the proof body; you get the
                         remaining goals or the error. At most {E_LIMITS['check']} checks.
  ./query.sh 'CMDS'      run up to 5 EasyCrypt print/search/locate commands in the proof context.
                         At most {E_LIMITS['query']} queries.
You may read and grep library/ freely.
{WORKER_RULES}"""
    rec = worker.run(ws, prompt, full_serve(task), E_LIMITS, 2400, f"E/{tid}")
    ok = [c for c in rec["calls"] if c["mode"] == "check" and c["rec"] and c["rec"]["ok"]]
    solved = ok[0]["text"].strip() if ok else None
    final = check(task, solved, replay=True) if solved else None
    r = {"id": tid, "arm": "E", "name": task.name, "source": task.source,
         "solved": bool(final and final["ok"]), "proof": solved, "final_check": final,
         "checks": rec["used"]["check"], "queries": rec["used"]["query"], "seconds": rec["seconds"],
         "worker": rec, "prompt": prompt}
    path.write_text(json.dumps(r, indent=1, ensure_ascii=False))
    return r


def split_note(body):
    m = re.search(r"<note>(.*?)(?:</note>|$)", body, re.DOTALL)
    note = m[1].strip() if m else ""
    script = re.sub(r"<note>.*?(?:</note>|$)", "", body, flags=re.DOTALL).strip()
    script = re.sub(r"(?i)^\s*proof\.\s*|\s*qed\.\s*$", "", script).strip()
    return script, note


def delegate_prompt(shown_goals, shown_note):
    return f"""You are continuing an EasyCrypt (r2026.10, Z3 and CVC5 via smt) proof for a colleague.
You do not have their file. Their proof has reached the state in goal.txt (it may show only the first
of several remaining goals). Write a tactic script that closes ALL remaining goals from this point.
Tools (run from this directory):
  ./check.sh FILE        run the colleague's hidden partial script followed by your script in FILE;
                         you get the remaining goals or the error (line numbers refer to the hidden
                         file and can be ignored). At most {DEL_LIMITS['check']} checks.
  ./query.sh 'CMDS'      run up to 5 EasyCrypt print/search/locate commands in that proof context.
                         At most {DEL_LIMITS['query']} queries.
You may read and grep library/ freely.
{WORKER_RULES}
""" + (f"\nNote from your colleague:\n{shown_note}\n" if shown_note else "") + f"\nCurrent state (goal.txt):\n{shown_goals}\n"


PROGRAM = re.compile(r"pre =|Pr\[|islossless|hoare|equiv|phoare|&1 \(left|post =")


def goal_of(msg):
    return msg.split("[critical]")[0].strip()


def delegate_pure(task, body, arm, label):
    """Only a first-order (program-free) first goal may leave; worker must close exactly that goal."""
    script, note = split_note(body)
    if script and not script.endswith("."):
        script += "."
    r = check(task, script) if script else {"ok": False, "message": check(task, "idtac.")["message"]}
    if r["ok"]:
        return {"ran": False, "solved": script, "observation": "Your partial script already closes the proof."}
    if "cannot save an incomplete proof" not in r["message"]:
        return {"ran": False, "observation": "Your partial script fails before the hand-off point; nothing was delegated.\n" + r["message"]}
    g1 = goal_of(r["message"])
    if PROGRAM.search(g1.split("-" * 20)[-1]):
        return {"ran": False, "observation": "Privacy rule: only first-order goals (no programs, Pr[...], hoare/equiv, "
                "memories &1/&2 with code) may be delegated. Finish the program-logic part yourself (e.g. proc, wp, rnd, "
                "call, auto, byequiv) until the first remaining goal is a plain logical/arithmetic statement. "
                "Nothing was delegated.\n"}
    ok_after, ref = compile_ec(task.render((script + "\n" if script else "") + "admit."), task.source.endswith(".eca"))
    ref_goal = "" if ok_after else goal_of(ref)
    an = worker.Sem(task.prefix, task.name, task.source)
    pre = script + "\n" if script else ""

    def closes(text):
        rr = check(task, pre + text)
        if rr["ok"]:
            return True, rr, "ACCEPTED: goal closed."
        cur = goal_of(rr["message"])
        if not ok_after and " ".join(cur.split()) == " ".join(ref_goal.split()) and "cannot save an incomplete proof" in rr["message"]:
            return True, rr, "ACCEPTED: goal closed."
        if PROGRAM.search(cur.split("-" * 20)[-1]):
            return False, rr, "Your script went past the target goal or changed it unexpectedly; output hidden."
        return False, rr, an.hide(rr["message"])

    def serve(mode, text):
        if mode == "check":
            body_ = an.show(text.strip())
            okk, rr, out = closes(body_)
            rr["closed_goal1"] = okk
            return out, rr
        cmds = [c for c in re.split(r"\.(?=\s|$)", an.show(text)) if c.strip()]
        if any(not re.match(r"\s*(search|locate)\b", c) for c in cmds):
            return "Only search/locate queries are allowed here.", None
        return an.hide(query(task, an.show(text))), None

    shown = an.hide(g1)
    ws = worker.WS / arm / label.replace("/", "_")
    worker.prepare(ws, {"goal.txt": shown + "\n"}, task.source)
    prompt = f"""Prove one first-order goal in EasyCrypt (r2026.10, Z3 and CVC5 via smt) for a colleague.
You do not have their file; names are placeholders. The goal is in goal.txt (hypotheses above the line).
Write a tactic script that closes THIS goal.
Tools (run from this directory):
  ./check.sh FILE        run your script on the goal; you get the remaining subgoals or the error
                         (line numbers refer to a hidden file and can be ignored). At most {DEL_LIMITS['check']} checks.
  ./query.sh 'CMDS'      up to 5 EasyCrypt `search`/`locate` commands in that context. At most {DEL_LIMITS['query']} queries.
You may read and grep library/ freely.
{WORKER_RULES}

Current goal (goal.txt):
{shown}
"""
    rec = worker.run(ws, prompt, serve, DEL_LIMITS, 1500, label)
    win = [c for c in rec["calls"] if c["mode"] == "check" and c["rec"] and c["rec"].get("closed_goal1")]
    res = {"ran": True, "script": script, "note": note, "prompt": prompt, "worker": rec, "anon_map": an.fwd, "pure": True}
    if win:
        sub = an.show(win[0]["text"].strip())
        if win[0]["rec"]["ok"]:
            res["solved"] = pre + sub
            res["observation"] = "The worker closed the goal and the whole proof is complete."
        else:
            res["observation"] = ("The worker closed your first remaining goal (checked). Continue from:\n" + pre + sub
                                  + "\n(append further tactics for the remaining goals).")
            res["subproof"] = sub
        return res
    res["observation"] = (f"The worker did not close the goal ({rec['used']['check']} checks). Final message:\n"
                          + an.show(rec["final"])[-3000:])
    return res


def delegate(task, body, arm, label):
    if arm in PURE_ARMS:
        return delegate_pure(task, body, arm, label)
    script, note = split_note(body)
    if script and not script.endswith("."):
        script += "."
    if script:
        r = check(task, script)
        if r["ok"]:
            return {"ran": False, "solved": script, "observation": "Your partial script already closes the proof."}
        msg = r["message"]
        if "cannot save an incomplete proof" not in msg:
            return {"ran": False, "observation": "Your partial script fails before reaching the hand-off point; "
                    "nothing was delegated.\n" + msg}
        goals = msg.split("[critical]")[0].strip()
    else:
        r = check(task, "idtac.")
        goals = r["message"].split("[critical]")[0].strip()
    if arm == "Bsem2":
        an = worker.Sem2(task.prefix, task.name, task.source)
    elif arm in SEM_ARMS:
        an = worker.Sem(task.prefix, task.name, task.source)
    elif arm == "Banon":
        an = worker.Anon(task.prefix, task.name)
    else:
        an = worker.Plain()
    if arm in PROGRESS_ARMS:
        init = check(task, "idtac.")["message"].split("[critical]")[0].strip()
        if not script or " ".join(goals.split()) == " ".join(init.split()):
            return {"ran": False, "observation": "Privacy rule: the top-level statement may not be handed over. "
                    "Do the structural steps yourself first (e.g. byequiv/byphoare, proc, inline, game-specific "
                    "reasoning) and delegate only a remaining sub-goal. Nothing was delegated."}
    prefix_script = script + "\n" if script else ""

    def serve(mode, text):
        if mode == "check":
            body = an.show(text.strip())
            r = check(task, prefix_script + body)
            return ("ACCEPTED: all remaining goals closed." if r["ok"] else an.hide(r["message"])), r
        return an.hide(query(task, an.show(text))), None

    ws = worker.WS / arm / label.replace("/", "_")
    shown_goals = an.hide(goals)
    shown_note = an.hide(note)
    worker.prepare(ws, {"goal.txt": shown_goals + "\n"}, task.source)
    prompt = delegate_prompt(shown_goals, shown_note)
    rec = worker.run(ws, prompt, serve, DEL_LIMITS, 1500, label)
    ok = [c for c in rec["calls"] if c["mode"] == "check" and c["rec"] and c["rec"]["ok"]]
    res = {"ran": True, "script": script, "note": note, "prompt": prompt, "worker": rec,
           "anon_map": an.fwd}
    if ok:
        res["solved"] = prefix_script + an.show(ok[0]["text"].strip())
        res["observation"] = "The worker closed all remaining goals. Proof complete."
        return res
    last = [c for c in rec["calls"] if c["mode"] == "check"]
    tail = ""
    if last:
        tail = (f"\nTheir last checked continuation:\n{an.show(last[-1]['text'].strip())}\n"
                f"Result:\n{an.show(last[-1]['reply'])[-1500:]}")
    res["observation"] = ("The worker did not close the goals "
                          f"({rec['used']['check']} checks used{', timed out' if rec['timed_out'] else ''}).\n"
                          f"Their final message:\n{an.show(rec['final'])[-4000:]}" + tail)
    return res


ABS_DECL = re.compile(r"^\s*(type|op|pred|lemma)\b", re.M)


def abstract_lemma(task, body, arm, label):
    text = re.sub(r"```\w*|```", "", body).strip()
    text = re.sub(r"(?is)\bproof\..*$", "", text).strip()
    if re.search(r"\b(axiom|require|import|clone|module|theory|section|declare|admit|realize)\b", text):
        return {"ran": False, "observation": "Rejected: no axioms, imports, clones, modules or theories."}
    if not re.search(r"\blemma\s+goal_lemma\b", text):
        return {"ran": False, "observation": "Rejected: state exactly one `lemma goal_lemma ... : ... .`."}
    if not text.endswith("."):
        text += "."
    # privacy filter: nothing from the hidden file or crypto vocabulary may leave
    sem = worker.Sem(task.prefix, task.name, task.source)
    bad = sorted({t for t in re.findall(r"(?<![\w'.])([A-Za-z_][\w']*)", text)
                  if t in sem.fwd and t not in ("goal_lemma",)} & set(re.findall(r"[A-Za-z_][\w']*", task.prefix)))
    if bad:
        return {"ran": False, "observation": "Rejected: these names come from your file and may not be sent: "
                + ", ".join(bad[:20]) + ". State the lemma over abstract types/ops."}
    # neutralise the requester's own non-math names
    neutral = worker.Sem(text, "goal_lemma", task.source)
    neutral.fwd = {k: v for k, v in neutral.fwd.items() if k != "goal_lemma"}
    neutral.fwd = {k: ("N" if k[0].isupper() else "n") + str(i) + "_" for i, k in enumerate(sorted(neutral.fwd))}
    neutral.rev = {v: k for k, v in neutral.fwd.items()}
    neutral._f, neutral._r = neutral._rx(neutral.fwd), neutral._rx(neutral.rev)
    sent = neutral.hide(text)
    prefix = ABS_PREAMBLE + "\n\n" + sent
    stmt = prefix.rsplit("lemma goal_lemma", 1)
    std = Task("abs", "goal_lemma", "abs.ec", prefix, "", "", "lemma goal_lemma" + stmt[1])
    pre = compile_ec(std.prefix + "\nproof.\nadmit.\nqed.\n")
    if not pre[0]:
        return {"ran": False, "observation": "Your lemma does not type-check standalone:\n" + pre[1][-1200:]}

    def serve(mode, t):
        if mode == "check":
            r = check(std, t.strip())
            return ("ACCEPTED: proof complete." if r["ok"] else r["message"]), r
        return query(std, t), None

    ws = worker.WS / arm / label.replace("/", "_")
    worker.prepare(ws, {"lemma.ec": prefix + "\nproof.\n  <YOUR SCRIPT>\nqed.\n"}, task.source)
    prompt = f"""Prove the lemma in lemma.ec (EasyCrypt r2026.10, Z3 and CVC5 via smt).
Tools (run from this directory):
  ./check.sh FILE        compile lemma.ec with FILE as the proof body; you get remaining goals or the
                         error. At most {DEL_LIMITS['check']} checks.
  ./query.sh 'CMDS'      run up to 5 EasyCrypt print/search/locate commands in the proof context.
                         At most {DEL_LIMITS['query']} queries.
You may read and grep library/ freely.
{WORKER_RULES}

lemma.ec:
{prefix}
"""
    rec = worker.run(ws, prompt, serve, DEL_LIMITS, 1500, label)
    ok = [c for c in rec["calls"] if c["mode"] == "check" and c["rec"] and c["rec"]["ok"]]
    res = {"ran": True, "sent": sent, "prompt": prompt, "worker": rec, "anon_map": neutral.fwd}
    if ok:
        proof = neutral.show(ok[0]["text"].strip())
        res["proof"] = proof
        res["observation"] = ("The prover proved your lemma (checked):\n" + text + "\nproof.\n" + proof + "\nqed.\n"
                              "Re-state the instance you need with `have` and adapt this proof.")
    else:
        res["observation"] = ("The prover could not prove the lemma "
                              f"({rec['used']['check']} checks used). Their final message:\n" + neutral.show(rec["final"])[-3000:])
    return res


# ---------------------------------------------------------------- loop

def run_task(tid, task, arm, out):
    path = out / (tid.replace("/", "_") + ".json")
    if path.exists():
        return json.loads(path.read_text())
    sys_prompt = system(task, arm)
    messages = [{"role": "user", "content": sys_prompt}]
    log = []
    checks = asks = dels = lems = 0
    solved = None
    t0 = time.monotonic()
    for turn in range(MAX_TURNS):
        label = f"{'v4' if arm in ('A', 'Bchat', 'Bdel', 'Banon') else 'v5'}-{arm}-{tid}-t{turn}"
        forced = arm != "A" and asks == 0 and dels == 0 and lems == 0 and (checks >= FORCE_AFTER_CHECKS or turn >= FORCE_AFTER_TURN)
        if forced:
            tag = {"Bchat": "<ask>", "Babs": "<lemma>", "Bmix": "<lemma> or <delegate>"}.get(arm, "<delegate>")
            messages[-1]["content"] += (f"\n\nPROTOCOL: you have not used the external expert yet. Your next reply "
                                        f"MUST be a {tag} action.")
        reply, meta = ds_chat(messages, label)
        kind, body = parse(reply, arm)
        if forced and arm in DELEGATE_ARMS and arm != "Bmix" and kind != "delegate":
            # fixed protocol: hand over from the deepest script that compiled but left goals open
            partial = [e["body"] for e in log if e.get("check") and "cannot save an incomplete proof" in e["check"]["message"]]
            kind, body = "delegate", (partial[-1] if partial else "")
            reply += "\n[protocol: auto-delegation]"
        entry = {"turn": turn, "reply": reply, "meta": meta, "action": kind, "body": body}
        if kind == "check":
            checks += 1
            with CHECKS:
                r = check(task, body)
            entry["check"] = r
            if r["ok"]:
                solved = body
                log.append(entry)
                break
            obs = f"Check {checks}/{MAX_CHECKS} failed.\n{r['message']}"
        elif kind == "search":
            obs = search(task, body)
        elif kind == "query":
            obs = query(task, body)
        elif kind == "ask":
            if asks >= MAX_ASKS:
                obs = "No consultations left. Continue with <check> or <search>."
            else:
                asks += 1
                ans, gmeta = gpt(CONSULT + body, label + "-ask")
                entry["gpt"] = {"answer": ans, "meta": gmeta}
                obs = f"Expert answer ({asks}/{MAX_ASKS}):\n{ans[:12000]}"
        elif kind == "delegate":
            if dels >= max_del(arm):
                obs = "No delegations left."
            else:
                res = delegate(task, body, arm, f"{arm}/{tid}/d{dels}")
                entry["delegation"] = res
                if res.get("ran"):
                    dels += 1
                obs = res["observation"]
                if res.get("solved"):
                    solved = res["solved"]
                    entry["observation"] = obs
                    log.append(entry)
                    break
        elif kind == "lemma":
            if lems >= MAX_LEMMAS:
                obs = "No lemma requests left."
            else:
                res = abstract_lemma(task, body, arm, f"{arm}/{tid}/l{lems}")
                entry["lemma"] = res
                if res.get("ran"):
                    lems += 1
                obs = res["observation"]
        else:
            obs = "No valid action found. End your reply with exactly one action tag."
        entry["observation"] = obs
        log.append(entry)
        if checks >= MAX_CHECKS:
            break
        left = MAX_TURNS - turn - 1
        messages += [
            {"role": "assistant", "content": reply},
            {
                "role": "user",
                "content": obs + f"\n\n[{left} replies, {MAX_CHECKS - checks} checks"
                + (f", {MAX_ASKS - asks} consultations" if arm == "Bchat" else "")
                + (f", {max_del(arm) - dels} delegations" if arm in DELEGATE_ARMS else "")
                + (f", {MAX_LEMMAS - lems} lemma requests" if arm in LEMMA_ARMS else "")
                + " left]",
            },
        ]
    final = None
    if solved is not None:
        with CHECKS:
            final = check(task, solved, replay=True)
    rec = {
        "id": tid,
        "arm": arm,
        "name": task.name,
        "source": task.source,
        "solved": bool(final and final["ok"]),
        "proof": solved,
        "final_check": final,
        "turns": len(log),
        "checks": checks,
        "asks": asks,
        "delegations": dels,
        "lemmas": lems,
        "seconds": round(time.monotonic() - t0, 1),
        "ds_cny": round(sum(e["meta"].get("cny_upper", 0) for e in log), 4),
        "log": log,
    }
    path.write_text(json.dumps(rec, indent=1, ensure_ascii=False))
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("arm", choices=["A", "Bchat", "Bdel", "Banon", "Bsem", "Bsem2", "Bsemp", "Babs", "Bmix", "Bpure", "E"])
    ap.add_argument("--ids", nargs="*")
    ap.add_argument("--dev", action="store_true")
    ap.add_argument("--hard", action="store_true")
    ap.add_argument("--stripped", action="store_true")
    ap.add_argument("--fresh", action="store_true")
    ap.add_argument("--bbm", action="store_true")
    ap.add_argument("--linexp", action="store_true")
    ap.add_argument("-j", type=int, default=6)
    a = ap.parse_args()
    ts = dev_tasks() if a.dev else hard_tasks() if a.hard else stripped_tasks() if a.stripped else fresh_tasks() if a.fresh else bbm_tasks() if a.bbm else linexp_tasks() if a.linexp else all_tasks()
    if a.ids:
        ts = {k: v for k, v in ts.items() if k in a.ids}
    out = OUT / (("dev-" if a.dev else "hard-" if a.hard else "stripped-" if a.stripped else "fresh-" if a.fresh else "bbm-" if a.bbm else "linexp-" if a.linexp else "") + a.arm)
    out.mkdir(parents=True, exist_ok=True)
    since = time.time()

    def go(item):
        tid, t = item
        if a.arm != "E" and round_spent(since) > ROUND_CAP:
            print("skip (round cap)", tid, flush=True)
            return None
        try:
            r = run_E(tid, t, out) if a.arm == "E" else run_task(tid, t, a.arm, out)
            print(f"{a.arm} {tid} {t.name}: {'PASS' if r['solved'] else 'fail'} "
                  f"turns={r.get('turns')} checks={r['checks']} asks={r.get('asks')} "
                  f"dels={r.get('delegations')} cny={r.get('ds_cny')} s={r['seconds']}", flush=True)
            return r
        except Exception:
            print("ERROR", tid, traceback.format_exc(), flush=True)
            return None

    with ThreadPoolExecutor(a.j) as ex:
        res = [r for r in ex.map(go, ts.items()) if r]
    print(f"{a.arm}: {sum(r['solved'] for r in res)}/{len(res)} solved; "
          f"round DeepSeek spend {round_spent(since):.2f} CNY", flush=True)


if __name__ == "__main__":
    main()

