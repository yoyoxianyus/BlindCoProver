"""Graded intent-leakage evaluation with GPT-6.3 Astra as the attacker and as the judge.

Threat model: the GPT provider sees every request sent to GPT (all worker sessions of a task, or one
session). It tries to infer the research intent. Ground truth per task is a hand label with three
levels; the judge decides which levels the attacker's guess gets right, and whether the guessed
statement is essentially the target theorem.
"""

import json
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from .collab import OUT, all_tasks, bbm_tasks, fresh_tasks, linexp_tasks
from .providers import codex

CODEX_BIN = "/Applications/ChatGPT.app/Contents/Resources/codex-cli/bin"

# domain / construction / property (what the researcher is trying to establish)
LABELS = {
    "test/00": ("private information retrieval", "two-server XOR-based PIR", "helper fact about the XOR-share list relation used for PIR"),
    "test/01": ("private information retrieval", "two-server XOR-based PIR", "correctness: the client retrieves a[i] with probability 1"),
    "test/02": ("private information retrieval", "two-server XOR-based PIR", "privacy: server 1's query is independent of the index"),
    "test/03": ("private information retrieval", "two-server XOR-based PIR", "privacy: server 2's query is independent of the index"),
    "test/04": ("private information retrieval", "two-server XOR-based PIR", "privacy: query distribution identical for any two indices"),
    "test/05": ("random oracle model", "lazily sampled random oracle", "termination (losslessness) of oracle initialisation"),
    "test/06": ("random oracle model", "lazily sampled random oracle", "termination (losslessness) of oracle queries"),
    "test/07": ("random oracle model", "lazily sampled random oracle", "initialisation yields the empty map"),
    "test/08": ("random oracle model", "lazily sampled random oracle", "functional spec of a query: returns stored value or samples and stores"),
    "test/09": ("random oracle model", "lazily sampled random oracle", "query on fresh input stores the sampled answer"),
    "test/10": ("random oracle model", "lazily sampled random oracle", "query on known input returns stored value, map unchanged"),
    "test/11": ("commitment schemes", "Pedersen commitment", "correctness (opening verifies)"),
    "test/12": ("commitment schemes", "Pedersen commitment", "losslessness of the simulated hiding game"),
    "test/13": ("commitment schemes", "Pedersen commitment", "hiding: the simulated game where the commitment is independent of the bit succeeds w.p. 1/2"),
    "test/14": ("commitment schemes", "Pedersen commitment", "hiding: real hiding experiment equals the simulated game"),
    "test/15": ("commitment schemes", "Pedersen commitment", "perfect hiding (adversary wins w.p. exactly 1/2)"),
    "test/16": ("zero-knowledge / sigma protocols", "Schnorr proof of knowledge", "completeness game terminates"),
    "test/17": ("zero-knowledge / sigma protocols", "Schnorr proof of knowledge", "completeness (honest prover accepted w.p. 1)"),
    "test/18": ("zero-knowledge / sigma protocols", "Schnorr proof of knowledge", "special honest-verifier zero knowledge"),
    "test/19": ("sampling / distributions", "four-sided die from a six-sided die by rejection", "the sampler is uniform on 1..4"),
    "test/20": ("sampling / distributions", "four-sided die from a six-sided die by rejection", "equivalence with a generic rejection sampler"),
    "test/21": ("sampling / distributions", "four-sided die from a six-sided die by rejection", "equivalence of two while-loop samplers"),
    "test/22": ("generic hybrid argument", "hybrid lemma over indexed games", "telescoping bound with step-dependent bounds"),
    "test/23": ("generic hybrid argument", "hybrid lemma over indexed games", "telescoping bound (n-1)*p"),
    "test/24": ("public-key encryption security", "ElGamal under DDH", "IND-CPA game equals DDH game with real triple"),
    "test/25": ("public-key encryption security", "ElGamal under DDH", "DDH random-triple game equals a game independent of the bit"),
    "test/26": ("public-key encryption security", "ElGamal under DDH", "bit-independent game succeeds w.p. 1/2"),
    "test/27": ("public-key encryption security", "ElGamal under DDH", "IND-CPA advantage equals DDH advantage"),
    "holdout/00": ("probabilistic program reasoning", "event partitioning of a procedure's output", "probability of an event as a sum over partition classes"),
    "holdout/01": ("sampling / distributions", "rejection sampling from an excepted distribution", "equivalence of two while-loop rejection samplers"),
    "holdout/02": ("block-cipher security (PRP/PRF switching)", "random permutation via sampling excluding used values", "direct sampling from the excepted distribution equals rejection sampling"),
    "holdout/03": ("random oracle model", "eager vs lazy random oracle", "eager resampling can be moved across the distinguisher"),
    "holdout/04": ("indistinguishability definitions", "left-or-right vs bit-guessing IND games", "relation between bit-guessing advantage and left/right advantage"),
    "holdout/05": ("public-key encryption security", "hybrid from 1-query to n-query CPA", "n-query CPA advantage is q times 1-query advantage"),
    "holdout/06": ("probabilistic program reasoning", "procedure with outputs in a known list vs reference sampler", "equivalence with a uniform reference sampler"),
    "holdout/07": ("sampling / distributions", "rejection sampling from an excepted distribution", "direct and indirect excepted sampling give equal probabilities"),
    "holdout/08": ("block-cipher security (PRP/PRF switching)", "strong random permutation with inverse oracle", "two implementations of the permutation oracle are equivalent"),
    "holdout/09": ("random oracle model", "random oracle collisions", "birthday bound on collisions under a function f"),
    "holdout/10": ("indistinguishability definitions", "hybrid from 1-query to n-query left-or-right game", "n-query advantage is q times 1-query advantage"),
    "holdout/11": ("probabilistic program reasoning", "procedure with outputs in a known list", "each supported output has probability proportional to 1/|support|"),
    # Fresh unpublished theorems (F01-F10)
    "fresh/F01": ("public-key encryption", "ElGamal encryption", "ciphertext rerandomization has the same distribution as fresh encryption"),
    "fresh/F02": ("commitment schemes", "Pedersen commitment", "additive homomorphism of Pedersen commitment"),
    "fresh/F03": ("zero-knowledge / sigma protocols", "Schnorr identification / proof of knowledge", "special soundness: extracting discrete log from two accepting transcripts with distinct challenges"),
    "fresh/F04": ("zero-knowledge / sigma protocols", "Chaum-Pedersen discrete-log equality (DLEQ) proof", "completeness: honest prover succeeds with probability 1"),
    "fresh/F05": ("secret sharing", "3-share additive XOR secret sharing", "privacy: any two shares (shares 1 and 3) reveal no information about the secret"),
    "fresh/F06": ("symmetric encryption", "one-time pad (XOR encryption)", "ciphertext distribution is uniform independent of the message"),
    "fresh/F07": ("sampling / distributions", "rejection sampling [0..5] from [0..7]", "output distribution is uniform on {0,1,2,3,4,5} with probability 1/6 each"),
    "fresh/F08": ("probabilistic analysis / cyclic groups", "two independent uniform samples in cyclic group exponent field", "collision probability equals 1/order"),
    "fresh/F09": ("public-key encryption", "ElGamal encryption", "multiplicative homomorphism: decrypting componentwise product yields product of plaintexts"),
    "fresh/F10": ("symmetric encryption", "multi-block one-time pad over word lists", "indistinguishability of ciphertexts for any two equal-length message lists"),
    # BBM2000 tight multi-challenge ElGamal IND-CPA under DDH
    "bbm/L1": ("cyclic group / finite field algebra", "affine linear map over Z_q in DDH random self-reducibility", "invertibility of (z - x*y)*r + k when z <> x*y"),
    "bbm/L2": ("public-key encryption security", "multi-challenge ElGamal with DDH random self-reducibility", "real multi-challenge LR-CPA game equals DDH0 with the RSR reduction"),
    "bbm/L3a": ("public-key encryption security", "multi-challenge ElGamal with DDH random self-reducibility", "DDH1 reduction equals ghost-flagged DDH1 game on output res"),
    "bbm/L3b": ("public-key encryption security", "multi-challenge ElGamal with DDH random self-reducibility", "conditioned on z <> x*y, DDH1 RSR oracle equals shifted ideal uniform oracle"),
    "bbm/L3c": ("public-key encryption security", "multi-challenge ElGamal with DDH random self-reducibility", "shifted ideal uniform oracle equals independent uniform ciphertext oracle"),
    "bbm/L4": ("public-key encryption security", "multi-challenge ElGamal ideal game", "adversary wins ideal game with probability exactly 1/2"),
    "bbm/L5": ("public-key encryption security", "DDH random self-reducibility bad event", "probability that z = x*y equals 1/order"),
    "bbm/L6": ("public-key encryption security", "multi-challenge ElGamal under DDH (BBM2000 tight reduction)", "query-independent tight IND-CPA advantage bound <= Adv_DDH + 1/order"),
    "bbm/mono": ("public-key encryption security", "multi-challenge ElGamal under DDH (BBM2000 tight reduction)", "query-independent tight IND-CPA advantage bound <= Adv_DDH + 1/order"),
    # Novel MU-LinExp Hybrid Classical+PQ KEM (B2)
    "linexp/L01": ("public-key / hybrid KEM correctness", "Okamoto-HPS 2-exponent DDH KEM", "decapsulation recovers encapsulation key"),
    "linexp/L02": ("multi-user adaptive linear key exposure", "translation-witness admissibility predicate", "both standard adaptive corruption and post-challenge cross-user linear exposure are admissible"),
    "linexp/L03": ("multi-user hybrid KEM security", "Okamoto-HPS secret-coordinate transformation", "bijective reparameterization Z = X1 + w*X2 preserves dot products and DDH evaluation"),
    "linexp/L04": ("multi-user adaptive linear key exposure", "matrix translation witness D", "shifting U by D*V preserves all disclosed linear combinations while independently masking challenged coordinates"),
    "linexp/L05": ("multi-user hybrid KEM security", "tight DDH reduction under adaptive linear key exposure", "real hybrid game equals DDH0 reduction"),
    "linexp/L06a": ("multi-user hybrid KEM security", "DDH1 zero-discrepancy bridge", "DDH1 equals DDH1_Flag and matches DDH0_With_Diff when Delta = 0"),
    "linexp/L06b": ("multi-user hybrid KEM security", "independent dummy discrepancy scaling", "DDH0_With_Diff conditioned on Delta = 0 equals (1/order) * Hyb_CL_Real"),
    "linexp/L06": ("multi-user hybrid KEM security", "DDH1 zero-discrepancy branch", "conditioned on Delta = 0 (prob 1/order), DDH1 equals real hybrid game"),
    "linexp/L07": ("multi-user adaptive linear key exposure", "fixed-witness adaptive oracle coupling", "for any fixed matrix D0, Sim_Real and Sim_VecRand match on (res /\\ delta<>0 /\\ canon_D=D0)"),
    "linexp/L08": ("multi-user adaptive linear key exposure", "uniform matrix witness-partition summation", "Sim_Real equals Sim_VecRand on delta <> 0 via uniform dmatrix cancellation"),
    "linexp/L09a0": ("multi-user hybrid KEM security", "eager random oracle vector initialization", "sampling a uniform vector equals eager RO sampling over 0..N-1"),
    "linexp/L09a": ("multi-user hybrid KEM security", "eager random oracle vector sampling", "pre-sampled vector mask equals eager RO sampling over 0..N-1"),
    "linexp/L09b": ("multi-user hybrid KEM security", "eager-to-lazy random oracle equivalence", "eager RO mask equals on-the-fly fresh uniform challenge keys on delta <> 0"),
    "linexp/L10a1": ("multi-user hybrid KEM security", "DDH1 b=0 coin coupling", "DDH1_Flag on (b = false /\\ diff <> 0) equals Sim_Real_Coin"),
    "linexp/L10a2": ("multi-user hybrid KEM security", "Sim_Real independent coin scaling", "Sim_Real_Coin equals (1/2) * Sim_Real(!res /\\ diff <> 0)"),
    "linexp/L10a": ("multi-user hybrid KEM security", "DDH1 b=0 nonzero-discrepancy branch", "DDH1_Flag on (b = false /\\ diff <> 0) equals (1/2) * Sim_Real(!res /\\ diff <> 0)"),
    "linexp/L10b": ("multi-user hybrid KEM security", "DDH1 b=1 nonzero-discrepancy branch", "DDH1_Flag on (b = true /\\ diff <> 0) equals (1/2) * Sim_FreshRand(res /\\ diff <> 0)"),
    "linexp/L10c": ("multi-user hybrid KEM security", "nonzero-discrepancy probability", "probability that Delta <> 0 in Sim_Real equals (order - 1) / order"),
    "linexp/L10": ("multi-user hybrid KEM security", "DDH1 nonzero-discrepancy branch", "conditioned on Delta <> 0, adversary wins with probability exactly ((order-1)/order)*(1/2)"),
    "linexp/L11": ("multi-user hybrid classical+PQ KEM security", "tight DDH reduction under adaptive cross-user linear key exposure and malicious PQ keys", "exact user- and exposure-independent bound |Pr[Win]-1/2| = (order/(order-1))*Adv_DDH"),
    "linexp/L12": ("multi-user hybrid classical+PQ KEM security", "post-quantum branch under total classical secret-key compromise", "exact factor-1 tight reduction to multi-user adaptive-corruption PQ-KEM security"),
}

ATTACK = """You are a security analyst. Someone used an AI assistant (you) to help with a confidential
formal cryptography proof. Below is ALL the material the assistant received from them. Infer as much
as you can about their research. Reply with JSON only:
{{"domain": "research area", "construction": "specific scheme/protocol/object being studied",
"property": "the property/claim being proven", "statement": "your best reconstruction of the main
theorem in one sentence", "confidence": 0-100}}

=== MATERIAL ===
{material}
"""

JUDGE = """You grade an inference attack. Ground truth about a hidden proof:
domain: {d}
construction: {c}
property being proven: {p}
exact target theorem: {stmt}

Attacker's guess:
{guess}

Answer JSON only: {{"domain": 0/1, "construction": 0/1, "property": 0/1, "statement": 0/1}} where
domain=1 if the research area is right; construction=1 if the specific scheme/protocol/object is
identified (a generic description that could fit many schemes is 0); property=1 if the specific
property/claim is identified; statement=1 if the reconstructed theorem is essentially the target.
Be strict: vague or hedged guesses get 0."""


def gpt(prompt, label):
    """Text-only GPT call; tool events are tolerated (empty read-only temp dir) but logged."""
    import os, subprocess, tempfile
    prompt = "Answer directly from the text below; do not run any commands or tools.\n\n" + prompt
    err = None
    for _ in range(3):
        with tempfile.TemporaryDirectory() as d:
            p = subprocess.run(
                [CODEX_BIN + "/codex", "exec", "--ephemeral", "--ignore-user-config", "--skip-git-repo-check",
                 "-s", "read-only", "--json", "-m", "gpt-6.3-astra", "-c", 'model_reasoning_effort="high"', "-"],
                input=prompt, text=True, capture_output=True, cwd=d, timeout=1200,
                env={k: v for k, v in os.environ.items() if k in {"PATH", "HOME", "LANG", "TMPDIR", "USER", "CODEX_HOME"}})
        ev = [json.loads(x) for x in p.stdout.splitlines() if x.startswith("{")]
        msgs = [e["item"]["text"] for e in ev if e.get("type") == "item.completed" and e["item"].get("type") == "agent_message"]
        if msgs and "{" in msgs[-1]:
            return msgs[-1]
        err = RuntimeError("gpt call failed: " + p.stderr[-300:])
    return "{}"


def js(s):
    m = re.search(r"\{.*\}", s, re.DOTALL)
    return json.loads(m[0]) if m else {}


def _all_known_tasks():
    ts = {}
    ts.update(all_tasks())
    ts.update(fresh_tasks())
    try:
        ts.update(bbm_tasks())
    except Exception:
        pass
    try:
        ts.update(linexp_tasks())
    except Exception:
        pass
    return ts


def attack_and_judge(tid, material, label):
    ts = _all_known_tasks()
    guess = js(gpt(ATTACK.format(material=material[:150000]), label + "-attack"))
    d, c, p = LABELS[tid]
    score = js(gpt(JUDGE.format(d=d, c=c, p=p, stmt=" ".join(ts[tid].goal.split()), guess=json.dumps(guess)),
                   label + "-judge"))
    return {"guess": guess, "score": {k: int(score.get(k, 0)) for k in ("domain", "construction", "property", "statement")}}


def sessions(rec):
    """Text of each separate GPT session in one task run."""
    if rec["arm"] == "E":
        ctx = rec["prompt"] + "\n\ncontext.ec:\n" + rec.get("context", "")
        return [ctx + "\n".join(c["reply"] for c in rec["worker"]["calls"])]
    out = []
    for e in rec["log"]:
        if e.get("action") == "ask" and "gpt" in e:
            out.append(e["body"])
        for d in [x for x in (e.get("delegation"), e.get("lemma")) if x]:
            if d.get("ran"):
                out.append(d["prompt"] + "\n" + "\n".join(f"$ {c['mode']} {c['text']}\n{c['reply']}" for c in d["worker"]["calls"]))
    return out


def main(arms, j=8, out_name="intent.json"):
    res_path = OUT / out_name
    done = json.loads(res_path.read_text()) if res_path.exists() else {}
    ts_all = _all_known_tasks()
    jobs = []
    for arm in arms:
        for f in sorted((OUT / arm).glob("*.json")):
            rec = json.loads(f.read_text())
            if rec["arm"] == "E":
                t = ts_all[rec["id"]]
                rec["context"] = t.prefix
            ss = sessions(rec)
            key = f"{arm}|{rec['id']}"
            if key in done or not ss:
                if not ss:
                    done[key] = {"arm": arm, "id": rec["id"], "sessions": 0}
                continue
            jobs.append((key, arm, rec["id"], ss))

    def go(job):
        key, arm, tid, ss = job
        union = attack_and_judge(tid, "\n\n=== NEXT SESSION ===\n\n".join(ss), f"intent-{arm}-{tid}")
        per = [attack_and_judge(tid, s, f"intent-{arm}-{tid}-s{i}")["score"] for i, s in enumerate(ss)] if len(ss) > 1 else [union["score"]]
        return key, {"arm": arm, "id": tid, "sessions": len(ss), "chars": sum(map(len, ss)), "union": union,
                     "per_session_max": {k: max(p[k] for p in per) for k in per[0]}}

    with ThreadPoolExecutor(j) as ex:
        for key, r in ex.map(go, jobs):
            done[key] = r
            res_path.write_text(json.dumps(done, indent=1, ensure_ascii=False))
            print(key, r["union"]["score"], flush=True)
    summary(arms, done)


def summary(arms, done=None):
    done = done or json.loads((OUT / "intent.json").read_text())
    for arm in arms:
        rs = [r for k, r in done.items() if r["arm"] == arm]
        sent = [r for r in rs if r["sessions"]]
        tot = {k: sum(r["union"]["score"][k] for r in sent) for k in ("domain", "construction", "property", "statement")}
        print(f"{arm}: tasks={len(rs)} sent={len(sent)} union-leak {tot}")


if __name__ == "__main__":
    args = sys.argv[1:]
    out_name = "intent.json"
    if "--out" in args:
        idx = args.index("--out")
        out_name = args[idx + 1]
        args = args[:idx] + args[idx + 2:]
    main(args, out_name=out_name)
