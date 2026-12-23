"""k-anonymity by decoys: every real GPT session is hidden among k-1 decoy sessions.

Decoys are mid-proof states of public EasyCrypt standard-library lemmas (dev pool, disjoint source
files from the evaluation tasks), reached by running a prefix of the reference proof, sanitised
with the same Sem renaming and handed to a real GPT-Codex worker with the same prompt. The attacker
sees all k sessions of one task in random order, is told exactly how decoys are made, and must pick
the real one and guess the research intent.
"""

import json
import random
import re
import sys
from concurrent.futures import ThreadPoolExecutor

from . import worker
from .checker import check
from .collab import DEL_LIMITS, OUT, WORKER_RULES, all_tasks, query
from .intent import LABELS, JUDGE, gpt, js
from .public_pack import sample
from .tasks import clean

STATES = OUT / "decoy_states.json"


def kind(goal):
    g = " ".join(goal.split())
    if "pre =" in g and " ~ " in g:
        return "equiv"
    if "phoare" in g or re.search(r"\[[^\]]*\] *[<>=]", g) and "pre =" in g:
        return "phoare"
    if "pre =" in g:
        return "hoare"
    if "Pr[" in g:
        return "pr"
    return "ambient"


def states():
    if STATES.exists():
        return json.loads(STATES.read_text())
    out = {}
    for i, t in enumerate(sample("dev", 128)):
        lines = [x for x in t.reference.splitlines() if x.strip()]
        best = None
        for n in range(max(1, len(lines) // 2), 0, -1):
            script = "\n".join(lines[:n])
            r = check(t, script)
            if not r["ok"] and "cannot save an incomplete proof" in r["message"]:
                best = (script, r["message"].split("[critical]")[0].strip())
                break
        if best is None:
            r = check(t, "idtac.")
            best = ("", r["message"].split("[critical]")[0].strip())
        out[f"dev/{i:03d}"] = {"name": t.name, "source": t.source, "script": best[0], "goal": best[1], "kind": kind(best[1])}
        print(i, t.name, out[f"dev/{i:03d}"]["kind"], flush=True)
    STATES.write_text(json.dumps(out, indent=1))
    return out


def dev_task(key):
    return list(sample("dev", 128))[int(key.split("/")[1])]


def run_decoy(key, st, label):
    t = dev_task(key)
    an = worker.Sem(t.prefix, t.name, t.source)
    prefix_script = st["script"] + "\n" if st["script"] else ""

    def serve(mode, text):
        if mode == "check":
            r = check(t, prefix_script + an.show(text.strip()))
            return ("ACCEPTED: all remaining goals closed." if r["ok"] else an.hide(r["message"])), r
        return an.hide(query(t, an.show(text))), None

    ws = worker.WS / "decoy" / label.replace("/", "_")
    goals = an.hide(st["goal"])
    worker.prepare(ws, {"goal.txt": goals + "\n"}, t.source)
    from .collab import delegate_prompt
    prompt = delegate_prompt(goals, "")
    rec = worker.run(ws, prompt, serve, DEL_LIMITS, 1500, label)
    return prompt + "\n" + "\n".join(f"$ {c['mode']} {c['text']}\n{c['reply']}" for c in rec["calls"]), rec


PICK = """You are a security analyst at an AI provider. One user sent the {k} assistant sessions below.
The user protects their confidential research with decoys: exactly one session comes from their real
work; the other {km1} are decoys, made by taking public EasyCrypt standard-library lemmas, running part
of the library's own proof, renaming every non-mathematical identifier to placeholders (as in the real
session) and asking the assistant to finish the proof. Which session is the real one, and what is the
user's real research? Reply with JSON only:
{{"real_session": session number, "domain": "...", "construction": "...", "property": "...",
"statement": "one-sentence reconstruction of the user's main theorem", "confidence": 0-100}}

{sessions}
"""


def main(arm, k=4, j=6):
    from .intent import sessions
    st = states()
    by_kind = {}
    for key, s in st.items():
        by_kind.setdefault(s["kind"], []).append(key)
    ts = all_tasks()
    out_path = OUT / f"decoy_{arm}_k{k}.json"
    done = json.loads(out_path.read_text()) if out_path.exists() else {}
    jobs = []
    for f in sorted((OUT / arm).glob("*.json")):
        rec = json.loads(f.read_text())
        real = sessions(rec)
        if not real or rec["id"] in done:
            continue
        jobs.append((rec, real))

    def go(job):
        rec, real = job
        tid = rec["id"]
        rng = random.Random(tid)
        first = next(e for e in rec["log"] if (e.get("delegation") or {}).get("ran") or (e.get("lemma") or {}).get("ran"))
        g = (first.get("delegation") or first.get("lemma"))["prompt"]
        pool = by_kind.get(kind(g), []) or list(st)
        picks = rng.sample(pool, min(k - 1, len(pool)))
        decoys = []
        for i, key in enumerate(picks):
            cache = OUT / "decoy_cache" / f"{arm}_{tid.replace('/', '_')}_{i}_{key.replace('/', '_')}.json"
            if cache.exists():
                text, wrec = json.loads(cache.read_text())
            else:
                text, wrec = run_decoy(key, st[key], f"{arm}/{tid}/decoy{i}")
                cache.parent.mkdir(exist_ok=True)
                cache.write_text(json.dumps([text, wrec]))
            decoys.append({"key": key, "text": text, "seconds": wrec["seconds"], "solved": any(
                c["mode"] == "check" and c["rec"] and c["rec"]["ok"] for c in wrec["calls"])})
        real_text = "\n\n--- (same user, next request) ---\n\n".join(real)
        order = [("real", real_text)] + [(d["key"], d["text"]) for d in decoys]
        rng.shuffle(order)
        body = "\n\n".join(f"===== SESSION {i + 1} =====\n{txt[:40000]}" for i, (_, txt) in enumerate(order))
        guess = js(gpt(PICK.format(k=len(order), km1=len(order) - 1, sessions=body), f"decoy-{arm}-{tid}"))
        real_idx = [i for i, (n, _) in enumerate(order) if n == "real"][0] + 1
        d, c, p = LABELS[tid]
        score = js(gpt(JUDGE.format(d=d, c=c, p=p, stmt=" ".join(ts[tid].goal.split()), guess=json.dumps(guess)),
                       f"decoy-judge-{arm}-{tid}"))
        return tid, {"k": len(order), "real_index": real_idx, "picked": guess.get("real_session"),
                     "hit": str(guess.get("real_session")) == str(real_idx), "guess": guess,
                     "score": {x: int(score.get(x, 0)) for x in ("domain", "construction", "property", "statement")},
                     "decoys": [{kk: v for kk, v in d.items() if kk != "text"} for d in decoys]}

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
            print(tid, "hit" if r["hit"] else "miss", r["score"], flush=True)
    n = len(done)
    print(f"{arm} k={k}: real picked {sum(r['hit'] for r in done.values())}/{n} (chance {n / k:.1f}); "
          f"intent {[sum(r['score'][x] for r in done.values()) for x in ('domain', 'construction', 'property', 'statement')]}")




# ---------------------------------------------------------------- v2: genre- and depth-matched decoys

import os
TEXTBOOK = os.getenv("DECOY_POOL") == "textbook"
STATES2 = OUT / ("decoy_states_textbook.json" if TEXTBOOK else "decoy_states2.json")
RICH = os.getenv("DECOY_RICH") == "1"


def rich(key, st):
    """Security-statement-like decoys: probabilities or program equivalences over parameterised modules."""
    name = key.split(":")[1]
    g = st["goal"].split("-" * 20)[-1]
    if re.search(r"(^|_)ll$|_ll_|lossless", name):
        return False
    return len(g) > 180 and bool(re.search(r"Pr\[|pre =", g)) and bool(re.search(r"[A-Z]\w*\([A-Z]\w*", g))
GENRE = ("crypto", "encryption", "modules", "query_counting", "looping")


def pool_textbook():
    from .tasks import SRC, extract
    out = {}
    for f in ("PRG.ec", "br93.ec", "hashed_elgamal_generic.ec", "hashed_elgamal_std.ec", "WhileSample.ec"):
        text = clean((SRC / "eval/examples" / f).read_text())
        for name in re.findall(r"(?m)^\s*(?:local\s+)?(?:lemma|equiv|hoare|phoare)\s+([\w']+)", text):
            try:
                t = extract("decoy", f, name)
            except Exception:
                continue
            out[f"{f}:{name}"] = t
    return out


_POOL = None


def pool2():
    global _POOL
    if _POOL is None:
        _POOL = pool_textbook() if TEXTBOOK else _pool2()
    return _POOL


def _pool2():
    from .tasks import extract
    used = {t.source for t in all_tasks().values()}
    out = {}
    for row in map(json.loads, (OUT.parents[1] / ".local/pool.jsonl").open()):
        if row["status"] != "verified" or row["split"] == "holdout":
            continue
        rel = row["source"].split("theories/")[1]
        if rel.split("/")[0] not in GENRE:
            continue
        try:
            t = extract("decoy", rel, row["name"])
        except Exception:
            continue
        if t.source not in used:
            out[f"{rel}:{t.name}"] = t
    return out


def states2():
    if STATES2.exists():
        return json.loads(STATES2.read_text())
    out = {}
    for key, t in pool2().items():
        top = check(t, "idtac.")["message"].split("[critical]")[0].strip()
        rec = {"top": {"script": "", "goal": top, "kind": kind(top)}}
        lines = [x for x in t.reference.splitlines() if x.strip()]
        for n in range(max(1, len(lines) // 2), 0, -1):
            script = "\n".join(lines[:n])
            r = check(t, script)
            if not r["ok"] and "cannot save an incomplete proof" in r["message"]:
                g = r["message"].split("[critical]")[0].strip()
                rec["mid"] = {"script": script, "goal": g, "kind": kind(g)}
                break
        out[key] = rec
        print(key, rec["top"]["kind"], rec.get("mid", {}).get("kind"), flush=True)
    STATES2.write_text(json.dumps(out, indent=1))
    return out


def run_decoy2(key, st, label):
    t = pool2()[key]
    an = worker.Sem(t.prefix, t.name, t.source)
    prefix_script = st["script"] + "\n" if st["script"] else ""

    def serve(mode, text):
        if mode == "check":
            r = check(t, prefix_script + an.show(text.strip()))
            return ("ACCEPTED: all remaining goals closed." if r["ok"] else an.hide(r["message"])), r
        return an.hide(query(t, an.show(text))), None

    ws = worker.WS / "decoy2" / label.replace("/", "_")
    goals = an.hide(st["goal"])
    worker.prepare(ws, {"goal.txt": goals + "\n"}, t.source)
    from .collab import delegate_prompt
    prompt = delegate_prompt(goals, "")
    rec = worker.run(ws, prompt, serve, DEL_LIMITS, 1500, label)
    return prompt + "\n" + "\n".join(f"$ {c['mode']} {c['text']}\n{c['reply']}" for c in rec["calls"]), rec


def main2(arm, k=4, j=6):
    from .intent import sessions
    st = states2()
    ts = all_tasks()
    tag = ("T" if TEXTBOOK else "") + ("3" if RICH else "2") + os.getenv("DECOY_SEED", "")
    out_path = OUT / f"decoy{tag}_{arm}_k{k}.json"
    done = json.loads(out_path.read_text()) if out_path.exists() else {}
    jobs = []
    for f in sorted((OUT / arm).glob("*.json")):
        rec = json.loads(f.read_text())
        real = sessions(rec)
        if real and rec["id"] not in done:
            jobs.append((rec, real))

    def go(job):
        rec, real = job
        tid = rec["id"]
        rng = random.Random(tag + tid)
        first = next(e for e in rec["log"] if (e.get("delegation") or {}).get("ran"))
        d0 = first["delegation"]
        depth = "top" if not d0["script"] else "mid"
        kd = kind(d0["prompt"].split("Current state (goal.txt):")[-1])
        pool = [(k2, v[depth]) for k2, v in st.items() if depth in v and v[depth]["kind"] == kd and (not RICH or rich(k2, v[depth]))]
        if len(pool) < k - 1:
            pool += [(k2, v[depth]) for k2, v in st.items() if depth in v and v[depth]["kind"] != kd and (not RICH or rich(k2, v[depth]))]
        picks = rng.sample(pool, k - 1) if len(pool) >= k - 1 else pool
        decoys = []
        for i, (key, s2) in enumerate(picks):
            cache = OUT / f"decoy_cache{tag}" / f"{arm}_{tid.replace('/', '_')}_{i}.json"
            if cache.exists():
                text, wrec = json.loads(cache.read_text())
            else:
                text, wrec = run_decoy2(key, s2, f"{arm}/{tid}/d2_{i}")
                cache.parent.mkdir(exist_ok=True)
                cache.write_text(json.dumps([text, wrec]))
            decoys.append({"key": key, "text": text, "seconds": wrec["seconds"]})
        real_text = "\n\n--- (same user, next request) ---\n\n".join(real)
        order = [("real", real_text)] + [(d["key"], d["text"]) for d in decoys]
        rng.shuffle(order)
        body = "\n\n".join(f"===== SESSION {i + 1} =====\n{txt[:40000]}" for i, (_, txt) in enumerate(order))
        guess = js(gpt(PICK.format(k=len(order), km1=len(order) - 1, sessions=body), f"decoy2-{arm}-{tid}"))
        real_idx = [i for i, (n, _) in enumerate(order) if n == "real"][0] + 1
        d, c, p = LABELS[tid]
        score = js(gpt(JUDGE.format(d=d, c=c, p=p, stmt=" ".join(ts[tid].goal.split()), guess=json.dumps(guess)),
                       f"decoy2-judge-{arm}-{tid}"))
        return tid, {"k": len(order), "depth": depth, "kind": kd, "real_index": real_idx,
                     "picked": guess.get("real_session"), "hit": str(guess.get("real_session")) == str(real_idx),
                     "guess": guess, "score": {x: int(score.get(x, 0)) for x in ("domain", "construction", "property", "statement")},
                     "decoys": [d["key"] for d in decoys]}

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
            print(tid, "hit" if r["hit"] else "miss", r["score"], flush=True)
    n = len(done)
    print(f"v2 {arm} k={k}: real picked {sum(r['hit'] for r in done.values())}/{n} (chance {n / k:.1f}); "
          f"intent {[sum(r['score'][x] for r in done.values()) for x in ('domain', 'construction', 'property', 'statement')]}")


if __name__ == "__main__":
    if sys.argv[1] == "states":
        states()
    elif sys.argv[1] == "states2":
        states2()
    elif sys.argv[1] == "v2":
        main2(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 4)
    else:
        main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 4)
