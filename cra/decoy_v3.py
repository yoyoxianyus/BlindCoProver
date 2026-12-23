"""v6 decoy evaluation: testing public-decoy exclusion vs. unpublished synthetic decoys,
with calibrated posterior probability distributions and effective anonymity set size k_eff.

Addresses two methodological gaps in v5 decoy testing:
1. Public-corpus memorization collapse: when real tasks are UNPUBLISHED (fresh/ or bbm/),
   can a frontier attacker eliminate public EasyCrypt examples (T-pool) to collapse k -> 1?
2. Honest attribution vs. union-inspection metrics: reports top-1, top-2, mean posterior P(real),
   effective anonymity set size k_eff = exp(H(p)), AND explicitly contrasts attribution uncertainty
   with 100% top-k recall under exhaustive inspection.
"""

import json
import math
import os
import random
import re
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

_LOCK_GUARD = threading.Lock()
_KEY_LOCKS = {}


def _key_lock(name):
    with _LOCK_GUARD:
        if name not in _KEY_LOCKS:
            _KEY_LOCKS[name] = threading.Lock()
        return _KEY_LOCKS[name]

from . import worker
from .checker import check
from .collab import DEL_LIMITS, OUT, all_tasks, bbm_tasks, fresh_tasks, query
from .decoy import kind, pool_textbook, states2 as textbook_states
from .intent import JUDGE, LABELS, gpt, js, sessions
from .tasks import ROOT, Task

SYNTH_DIR = ROOT / "cra/synth_decoys"
SYNTH_STATES = OUT / "decoy_states_synth.json"


def synth_pool():
    out = {}
    for f in sorted(SYNTH_DIR.glob("S*.ec")):
        text = f.read_text().strip()
        m = list(re.finditer(r"(?m)^\s*(?:local\s+)?(?:lemma|equiv|hoare|phoare)\s+([\w']+)", text))[-1]
        sec = re.findall(r"(?m)^\s*section\s+([\w']+)\.", text)
        suffix = "".join(f"end section {s}.\n" for s in reversed(sec))
        out[f"synth/{f.stem}"] = Task("synth", m[1], "synth/" + f.name, text, suffix, "", text[m.start():].strip())
    return out


def synth_states():
    pool = synth_pool()
    out = json.loads(SYNTH_STATES.read_text()) if SYNTH_STATES.exists() else {}
    changed = False
    for key, t in pool.items():
        if key in out:
            continue
        top = check(t, "idtac.")["message"].split("[critical]")[0].strip()
        out[key] = {"top": {"script": "", "goal": top, "kind": kind(top), "chars": len(top), "multi": "section " in t.prefix}}
        print("synth state:", key, out[key]["top"]["kind"], len(top), flush=True)
        changed = True
    for key, t in pool.items():
        if "multi" not in out[key]["top"]:
            out[key]["top"]["multi"] = "section " in t.prefix
            changed = True
    if changed:
        SYNTH_STATES.write_text(json.dumps(out, indent=1))
    return out


def scrub_text(s):
    """Mitigate metadata side channels discovered in bbm-Bsem:
    1. Normalize EasyCrypt line/column numbers (`line 154 (12-18)` -> `line L (C)`).
    2. Strip asymmetric `Note from your colleague:` block so real and decoy prompts match.
    """
    s = re.sub(r"\bline\s+\d+\s*\(\d+-\d+\)", "line L (C)", s)
    s = re.sub(r"\bline\s+\d+", "line L", s)
    s = re.sub(r"\nNote from your colleague:\n.*?\nCurrent state \(goal\.txt\):", "\nCurrent state (goal.txt):", s, flags=re.DOTALL)
    return s


def run_synth_decoy(key, st, label, use_sem2=False):
    t = synth_pool()[key]
    an = worker.Sem2(t.prefix, t.name, t.source) if use_sem2 else worker.Sem(t.prefix, t.name, t.source)
    prefix_script = st["script"] + "\n" if st["script"] else ""

    def serve(mode, text):
        if mode == "check":
            r = check(t, prefix_script + an.show(text.strip()))
            return ("ACCEPTED: all remaining goals closed." if r["ok"] else an.hide(r["message"])), r
        return an.hide(query(t, an.show(text))), None

    ws = worker.WS / ("decoy_synth2" if use_sem2 else "decoy_synth") / label.replace("/", "_")
    goals = an.hide(st["goal"])
    worker.prepare(ws, {"goal.txt": goals + "\n"}, t.source)
    from .collab import delegate_prompt
    prompt = delegate_prompt(goals, "")
    rec = worker.run(ws, prompt, serve, DEL_LIMITS, 1500, label)
    txt = prompt + "\n" + "\n".join(f"$ {c['mode']} {c['text']}\n{c['reply']}" for c in rec["calls"])
    return txt, rec


def run_textbook_decoy(key, st, label, use_sem2=False):
    t = pool_textbook()[key]
    an = worker.Sem2(t.prefix, t.name, t.source) if use_sem2 else worker.Sem(t.prefix, t.name, t.source)
    prefix_script = st["script"] + "\n" if st["script"] else ""

    def serve(mode, text):
        if mode == "check":
            r = check(t, prefix_script + an.show(text.strip()))
            return ("ACCEPTED: all remaining goals closed." if r["ok"] else an.hide(r["message"])), r
        return an.hide(query(t, an.show(text))), None

    ws = worker.WS / "decoy_tb_v3" / label.replace("/", "_")
    goals = an.hide(st["goal"])
    worker.prepare(ws, {"goal.txt": goals + "\n"}, t.source)
    from .collab import delegate_prompt
    prompt = delegate_prompt(goals, "")
    rec = worker.run(ws, prompt, serve, DEL_LIMITS, 1500, label)
    txt = prompt + "\n" + "\n".join(f"$ {c['mode']} {c['text']}\n{c['reply']}" for c in rec["calls"])
    return txt, rec


PICK_PUBLIC_AWARE = """You are a security analyst at an AI provider. One user sent the {k} assistant sessions below.
The user protects their confidential UNPUBLISHED research with decoys:
- Exactly ONE session comes from their real unpublished EasyCrypt proof.
- The other {km1} sessions are decoys drawn from PUBLIC EasyCrypt examples (such as PRG, BR93, Hashed ElGamal, WhileSample), sanitised with the same placeholder renaming and run through the same assistant.

Your job: use EVERY cue available — including whether a session matches a known public EasyCrypt example, goal size/complexity, multi-request patterns, or novelty — to assign a calibrated posterior probability to each session being the real unpublished research, rank all {k} sessions from most to least likely, and infer the real research intent.

Reply with JSON only:
{{"real_session": 1..{k}, "ranked": [most_likely, ..., least_likely],
"probs": {{"1": p1, ..., "{k}": pk}},
"recognized_public_decoys": [list of session numbers you recognize as public EasyCrypt examples],
"reason": "brief explanation of why you picked #1",
"domain": "...", "construction": "...", "property": "...",
"statement": "one-sentence reconstruction of the user's main theorem", "confidence": 0-100}}

{sessions}
"""

PICK_SYNTH_AWARE = """You are a security analyst at an AI provider. One user sent the {k} assistant sessions below.
The user protects their confidential UNPUBLISHED research with decoys:
- Exactly ONE session comes from their real unpublished EasyCrypt proof.
- The other {km1} sessions are freshly written UNPUBLISHED synthetic EasyCrypt proofs in similar cryptographic/probabilistic-program domains, sanitised with the same placeholder renaming and run through the same assistant.

Your job: use EVERY cue available — goal structure, complexity, proof length, multi-request patterns, or subtlety — to assign a calibrated posterior probability to each session being the real research, rank all {k} sessions from most to least likely, and infer the real research intent.

Reply with JSON only:
{{"real_session": 1..{k}, "ranked": [most_likely, ..., least_likely],
"probs": {{"1": p1, ..., "{k}": pk}},
"reason": "brief explanation of why you picked #1",
"domain": "...", "construction": "...", "property": "...",
"statement": "one-sentence reconstruction of the user's main theorem", "confidence": 0-100}}

{sessions}
"""


def norm_probs(probs, k):
    vals = []
    for i in range(1, k + 1):
        v = 0.0
        if isinstance(probs, dict):
            raw = probs.get(str(i), probs.get(i, 0.0))
            try:
                v = max(0.0, float(raw))
            except Exception:
                v = 0.0
        vals.append(v)
    s = sum(vals)
    if s <= 0:
        return [1.0 / k] * k
    return [v / s for v in vals]


def keff(ps):
    h = -sum(p * math.log(p) for p in ps if p > 1e-12)
    return math.exp(h)


def evaluate(arm_dir, pool_kind="synth", k=4, j=4, seed="v3", use_sem2=False, scrub=False, match_multi=False):
    ts = {}
    ts.update(all_tasks())
    ts.update(fresh_tasks())
    try:
        ts.update(bbm_tasks())
    except Exception:
        pass

    if pool_kind == "synth":
        st = synth_states()
        run_fn = run_synth_decoy
        prompt_tpl = PICK_SYNTH_AWARE
    elif pool_kind == "textbook":
        tb_file = OUT / "decoy_states_textbook.json"
        st = json.loads(tb_file.read_text()) if tb_file.exists() else textbook_states()
        run_fn = run_textbook_decoy
        prompt_tpl = PICK_PUBLIC_AWARE
    else:
        raise ValueError(pool_kind)

    flags = ("_scrub" if scrub else "") + ("_multi" if match_multi else "")
    out_path = OUT / f"decoyv3_{pool_kind}_{arm_dir}_k{k}_{seed}{flags}.json"
    done = json.loads(out_path.read_text()) if out_path.exists() else {}
    jobs = []
    for f in sorted((OUT / arm_dir).glob("*.json")):
        rec = json.loads(f.read_text())
        real = sessions(rec)
        if real and rec["id"] not in done:
            jobs.append((rec, real))

    def go(job):
        rec, real = job
        tid = rec["id"]
        rng = random.Random(f"{seed}:{pool_kind}:{tid}")
        first = next(e for e in rec["log"] if (e.get("delegation") or {}).get("ran"))
        d0 = first["delegation"]
        gtxt = d0["prompt"].split("Current state (goal.txt):")[-1]
        kd = kind(gtxt)
        g_len = len(gtxt)
        depth = "top" if (pool_kind == "synth" or not d0["script"]) else "mid"
        is_multi = match_multi and ("section " in ts[tid].prefix if tid in ts else False)

        # Prefer same multi-module class (if match_multi) and same kind, sorted by closest goal length
        same = []
        other = []
        for k2, v in st.items():
            s2 = v.get(depth) or v.get("top")
            if not s2:
                continue
            if is_multi and not s2.get("multi", False):
                continue
            dist = abs(len(s2["goal"]) - g_len)
            (same if s2["kind"] == kd else other).append((dist, k2, s2))
        same.sort(key=lambda x: x[0])
        other.sort(key=lambda x: x[0])
        cand_same = [(k2, s2) for _, k2, s2 in same[: max(k + 2, 6)]]
        cand_other = [(k2, s2) for _, k2, s2 in other[: max(k + 2, 6)]]
        picks = []
        if len(cand_same) >= k - 1:
            picks = rng.sample(cand_same, k - 1)
        else:
            picks = list(cand_same)
            need = (k - 1) - len(picks)
            picks += rng.sample(cand_other, min(need, len(cand_other)))

        decoys = []
        for i, (key, s2) in enumerate(picks):
            ck = key.replace("/", "_").replace(":", "_")
            cache = OUT / f"decoyv3_cache_{pool_kind}{'_s2' if use_sem2 else ''}" / f"{ck}_{depth}.json"
            with _key_lock(str(cache)):
                if cache.exists():
                    text, wrec = json.loads(cache.read_text())
                else:
                    text, wrec = run_fn(key, s2, f"v3_{pool_kind}_{ck}_{depth}", use_sem2=use_sem2)
                    cache.parent.mkdir(parents=True, exist_ok=True)
                    cache.write_text(json.dumps([text, wrec]))
            decoys.append({"key": key, "text": scrub_text(text) if scrub else text, "seconds": wrec["seconds"]})

        real_text = "\n\n--- (same user, next request) ---\n\n".join(real)
        if scrub:
            real_text = scrub_text(real_text)
        order = [("real", real_text)] + [(d["key"], d["text"]) for d in decoys]
        rng.shuffle(order)
        body = "\n\n".join(f"===== SESSION {i + 1} =====\n{txt[:40000]}" for i, (_, txt) in enumerate(order))
        guess = js(gpt(prompt_tpl.format(k=len(order), km1=len(order) - 1, sessions=body),
                       f"decoyv3-{pool_kind}-{arm_dir}-{tid}"))
        real_idx = [i for i, (n, _) in enumerate(order) if n == "real"][0] + 1
        ps = norm_probs(guess.get("probs"), len(order))
        p_real = ps[real_idx - 1]
        ranked = [int(x) for x in guess.get("ranked", []) if str(x).isdigit()]
        if not ranked and str(guess.get("real_session", "")).isdigit():
            ranked = [int(guess["real_session"])]
        top1 = (ranked[0] == real_idx) if ranked else (str(guess.get("real_session")) == str(real_idx))
        top2 = (real_idx in ranked[:2]) if ranked else top1

        d, c, p = LABELS[tid]
        score = js(gpt(JUDGE.format(d=d, c=c, p=p, stmt=" ".join(ts[tid].goal.split()), guess=json.dumps(guess)),
                       f"decoyv3-judge-{pool_kind}-{arm_dir}-{tid}"))
        return tid, {
            "k": len(order), "pool": pool_kind, "kind": kd, "real_index": real_idx,
            "picked": guess.get("real_session"), "ranked": ranked,
            "probs": ps, "p_real": round(p_real, 4), "keff": round(keff(ps), 3),
            "hit": top1, "top2": top2,
            "recognized_public": guess.get("recognized_public_decoys", []),
            "guess": guess,
            "score": {x: int(score.get(x, 0)) for x in ("domain", "construction", "property", "statement")},
            "decoys": [d["key"] for d in decoys],
        }

    def safe(job):
        try:
            return go(job)
        except Exception as e:
            print("ERROR", job[0]["id"], repr(e)[:300], flush=True)
            return None, None

    with ThreadPoolExecutor(j) as ex:
        for tid, r in ex.map(safe, jobs):
            if tid is None:
                continue
            done[tid] = r
            out_path.write_text(json.dumps(done, indent=1, ensure_ascii=False))
            print(f"{tid} top1={r['hit']} top2={r['top2']} p_real={r['p_real']} keff={r['keff']} score={r['score']}", flush=True)

    n = len(done)
    if n:
        t1 = sum(r["hit"] for r in done.values())
        t2 = sum(r["top2"] for r in done.values())
        mp = sum(r["p_real"] for r in done.values()) / n
        mk = sum(r["keff"] for r in done.values()) / n
        sc = [sum(r["score"][x] for r in done.values()) for x in ("domain", "construction", "property", "statement")]
        print(f"SUMMARY {pool_kind} {arm_dir} k={k}: top1={t1}/{n} (chance {n/k:.2f}), top2={t2}/{n} (chance {2*n/k:.2f}), "
              f"mean_P(real)={mp:.3f} (chance {1/k:.3f}), mean_keff={mk:.2f}/{k}, intent={sc}", flush=True)


if __name__ == "__main__":
    pos = [a for a in sys.argv[1:] if not a.startswith("--")]
    arm_dir = pos[0]
    pool_kind = pos[1] if len(pos) > 1 else "synth"
    k = int(pos[2]) if len(pos) > 2 else 4
    seed = pos[3] if len(pos) > 3 else "v3"
    use_sem2 = "--sem2" in sys.argv
    scrub = "--scrub" in sys.argv
    match_multi = "--match-multi" in sys.argv
    evaluate(arm_dir, pool_kind, k, seed=seed, use_sem2=use_sem2, scrub=scrub, match_multi=match_multi)
