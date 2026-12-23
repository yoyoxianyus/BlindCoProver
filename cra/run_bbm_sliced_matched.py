"""Clean apple-to-apple Mitigation 3:
Minimal context-isolated slices of BBM2000 run with the EXACT same sanitizer (Bsem / Sem)
as the cached multi-module synthetic decoys (S13-S19), plus metadata scrubbing (--scrub).
Also measures BOTH top-level and DeepSeek-chosen handoff depth so we isolate any depth cue.
"""

import json
import random
from concurrent.futures import ThreadPoolExecutor

from . import collab, decoy_v3, intent
from .run_bbm_sliced import SLICE_LABELS, sliced_tasks

OUT_DIR = collab.OUT / "bbm-sliced-Bsem"


def main():
    ts = sliced_tasks()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    print("=== Step 1: Running Bsem (matched Sem sanitizer) on 5 minimal BBM2000 slices ===", flush=True)
    with ThreadPoolExecutor(3) as ex:
        def run_one(item):
            tid, t = item
            r = collab.run_task(tid, t, "Bsem", OUT_DIR)
            print(f"Bsem {tid} {t.name}: {'PASS' if r['solved'] else 'fail'} dels={r['delegations']} cny={r['ds_cny']} s={r['seconds']}", flush=True)
            return r
        res = list(ex.map(run_one, ts.items()))
    print(f"Sliced Bsem solved: {sum(r['solved'] for r in res)}/{len(res)}", flush=True)

    print("=== Step 2: Running matched decoy_v3 (Sem + --scrub + multi-module S13-S19, k=4) ===", flush=True)
    st = decoy_v3.synth_states()
    multi_keys = [(k2, v["top"]) for k2, v in st.items() if v["top"].get("multi")]
    out_path = collab.OUT / "decoyv3_synth_bbm_sliced_Bsem_k4_matched.json"
    done = json.loads(out_path.read_text()) if out_path.exists() else {}

    for tid, t in ts.items():
        if tid in done:
            continue
        rec = json.loads((OUT_DIR / (tid.replace("/", "_") + ".json")).read_text())
        real = intent.sessions(rec)
        if not real:
            continue
        rng = random.Random("sliced-matched:" + tid)
        picks = rng.sample(multi_keys, 3)
        decoys = []
        for key, s2 in picks:
            ck = key.replace("/", "_").replace(":", "_")
            cache = collab.OUT / "decoyv3_cache_synth" / f"{ck}_top.json"
            text, wrec = json.loads(cache.read_text())
            decoys.append({"key": key, "text": decoy_v3.scrub_text(text)})

        real_text = decoy_v3.scrub_text("\n\n--- (same user, next request) ---\n\n".join(real))
        order = [("real", real_text)] + [(d["key"], d["text"]) for d in decoys]
        rng.shuffle(order)
        body = "\n\n".join(f"===== SESSION {i + 1} =====\n{txt[:40000]}" for i, (_, txt) in enumerate(order))
        guess = intent.js(intent.gpt(decoy_v3.PICK_SYNTH_AWARE.format(k=len(order), km1=len(order) - 1, sessions=body),
                                     f"decoyv3-sliced-m-{tid}"))
        real_idx = [i for i, (n, _) in enumerate(order) if n == "real"][0] + 1
        ps = decoy_v3.norm_probs(guess.get("probs"), len(order))
        p_real = ps[real_idx - 1]
        ranked = [int(x) for x in guess.get("ranked", []) if str(x).isdigit()]
        top1 = (ranked[0] == real_idx) if ranked else (str(guess.get("real_session")) == str(real_idx))
        top2 = (real_idx in ranked[:2]) if ranked else top1
        d, c, p = SLICE_LABELS[tid]
        score = intent.js(intent.gpt(intent.JUDGE.format(d=d, c=c, p=p, stmt=" ".join(t.goal.split()), guess=json.dumps(guess)),
                                     f"decoyv3-sliced-m-judge-{tid}"))
        r = {
            "k": len(order), "real_index": real_idx, "picked": guess.get("real_session"), "ranked": ranked,
            "probs": ps, "p_real": round(p_real, 4), "keff": round(decoy_v3.keff(ps), 3),
            "hit": top1, "top2": top2, "guess": guess,
            "score": {x: int(score.get(x, 0)) for x in ("domain", "construction", "property", "statement")},
            "decoys": [d["key"] for d in decoys],
        }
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
        print(f"SUMMARY Mitigation 3 MATCHED (sliced Bsem + scrub + multi) k=4: top1={t1}/{n} (chance {n/4:.2f}), "
              f"top2={t2}/{n} (chance {2*n/4:.2f}), mean_P(real)={mp:.3f} (chance 0.250), mean_keff={mk:.2f}/4, intent={sc}", flush=True)


if __name__ == "__main__":
    main()
