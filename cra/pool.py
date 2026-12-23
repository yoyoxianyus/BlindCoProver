"""Build a new, local-only pool of verified proof holes, split by source file."""

import json
import re
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor

from .checker import check, compile_ec, valid
from .run import write
from .tasks import REV, ROOT, SPLITS, SRC, clean, extract, sha, tasks

OUT = ROOT / "reports/followup"
BASE = SRC / "easycrypt-src/theories"
# Set before any calls on this pool. A file never contributes to two splits.
GROUPS = {
    "dev": """crypto/Birthday crypto/LorR crypto/OW crypto/PRP crypto/RndExcept crypto/SymmetricEncryption crypto/assumptions/CRHash crypto/assumptions/PKSMK
 distributions/DBool distributions/DInterval distributions/DList distributions/Dfilter distributions/Mu_mem distributions/SDist
 modules/PlugAndPray modules/Reflection modules/RndProd looping/FoldProc looping/IterProc
 encryption/Hybrid encryption/Means encryption/SampleBool query_counting/Counter
 datatypes/BitWord datatypes/Word datatypes/FMap datatypes/FSet datatypes/BitEncoding algebra/Bigop""",
    "validation": """crypto/assumptions/DHIES crypto/assumptions/AEAD crypto/SplitRO
 modules/TotalProb distributions/DJoin looping/LoopTransform datatypes/Array datatypes/Tuple""",
    "holdout": """crypto/PROM crypto/KeyEncapsulationMechanisms crypto/prp_prf/Strong_RP_RF
 modules/EventPartitioning distributions/Dexcepted encryption/Indist encryption/PKE_hybrid""",
}
PAT = re.compile(
    r"(?m)^\s*(?:local +)?(lemma|equiv|hoare|phoare)\s+([A-Za-z_][A-Za-z0-9_']*)(?=[ :(\n])"
)


def candidates():
    old = {t.source for split in SPLITS for t in tasks(split)}
    seen = set()
    for split, stems in GROUPS.items():
        for stem in stems.split():
            path = next(BASE.glob(stem + ".ec*"))
            src = str(path.relative_to(BASE))
            assert "easycrypt-src/theories/" + src not in old and src not in seen
            seen.add(src)
            s = clean(path.read_text())
            matches = list(PAT.finditer(s))
            counts = Counter(m[2] for m in matches)
            perfile = []
            for j, m in enumerate(matches):
                if counts[m[2]] != 1:
                    continue
                chunk = s[
                    m.start() : matches[j + 1].start() if j + 1 < len(matches) else None
                ]
                if not re.search(r"\.\s*proof\.", chunk):
                    continue
                try:
                    t = extract(split, src, m[2])
                except (IndexError, ValueError):
                    continue
                if re.search(r"\.\s|\bby\s", t.goal):
                    continue
                if (
                    not valid(t.reference)
                    or len(t.prompt) > 13000
                    or len(t.goal) > 1400
                ):
                    continue
                if not t.prompt.endswith(t.goal) or re.search(
                    r"\b(?:admit|admitted|abort|exit|qed|proof)\.", t.prompt
                ):
                    continue
                if re.search(r"\b(?:admit|admitted|abort|exit|nocheck)\b", t.prefix):
                    continue
                if len(t.reference) > 28 and t.reference in t.prompt:
                    continue
                program = bool(
                    re.search(r"\b(?:Pr|equiv|phoare|hoare|islossless)\b", t.goal)
                )
                perfile.append((t, program))
            # Balance families, avoid flooding the pool with basic library facts.
            limit = 10 if stem.startswith(("algebra", "datatypes")) else 16
            perfile.sort(key=lambda pair: (not pair[1], pair[0].fingerprint))
            yield from perfile[:limit]


def probe(pair):
    t, program = pair
    row = {
        "split": t.split,
        "source": t.source,
        "name": t.name,
        "hash": t.fingerprint,
        "program": program,
        "goal_hash": sha(re.sub(r"\s+", "", t.goal.split(":", 1)[-1])),
        "prompt_hash": sha(t.prompt),
        "proof_hash": sha(re.sub(r"\s+", "", t.reference)),
    }
    gold = check(t, t.reference)
    if not gold["ok"]:
        return {**row, "status": "gold_failed", "reason": gold["message"][-180:]}
    ok, msg = compile_ec(t.render(""), t.source.endswith(".eca"))
    if ok or "incomplete proof" not in msg:
        return {**row, "status": "empty_control_failed", "reason": msg[-120:]}
    return {**row, "status": "verified"}


def main():
    pairs = list(candidates())
    print("candidates", Counter(t.split for t, _ in pairs), flush=True)
    rows = []
    cache = ROOT / ".local/pool.jsonl"
    cache.parent.mkdir(exist_ok=True)
    saved = (
        {r["hash"]: r for r in map(json.loads, cache.read_text().splitlines())}
        if cache.exists()
        else {}
    )

    def run(p):
        return saved.get(p[0].fingerprint) or probe(p)

    with ThreadPoolExecutor(3) as pool, cache.open("a") as f:
        for i, row in enumerate(pool.map(run, pairs)):
            rows.append(row)
            if row["hash"] not in saved:
                print(json.dumps(row), file=f, flush=True)
            if i % 30 == 0:
                print(i, Counter(r["status"] for r in rows), flush=True)
    groups = defaultdict(list)
    goals = set()
    proofs = set()
    for r in sorted(
        rows,
        key=lambda r: (["holdout", "validation", "dev"].index(r["split"]), r["hash"]),
    ):
        if r["status"] != "verified":
            continue
        if r["goal_hash"] in goals or r["proof_hash"] in proofs:
            r["status"] = "duplicate"
            continue
        goals.add(r["goal_hash"])
        proofs.add(r["proof_hash"])
        groups[r["split"]].append(r)
    stats = {
        g: {
            "n": len(rs),
            "sources": len({r["source"] for r in rs}),
            "program": sum(r["program"] for r in rs),
        }
        for g, rs in groups.items()
    }
    write(
        OUT / "pool.json",
        {
            "rev": REV,
            "summary": stats,
            "counts": dict(Counter(r["status"] for r in rows)),
            "rows": rows,
        },
    )
    print(stats)


if __name__ == "__main__":
    main()
