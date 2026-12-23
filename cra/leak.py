"""Leakage of the research target through what GPT received.

For every run that sent anything to GPT we collect the exact text GPT saw. An attacker model
(DeepSeek Flash, high reasoning) gets that text and 100 public candidate theorems (the 40
evaluation targets + 60 distractors) and must rank the 5 most likely targets.
We also report two mechanical measures: whether the target statement appears verbatim, and the
share of file-local identifiers that GPT saw in clear text.
"""

import json
import random
import re
import sys
from concurrent.futures import ThreadPoolExecutor

from .collab import OUT, all_tasks, ds_chat
from .public_pack import sample
from .worker import Anon


def norm(s):
    return " ".join(s.split())


def disclosed(rec):
    """All text GPT received during one task run."""
    if rec["arm"] == "E":
        w = rec["worker"]
        return [rec["prompt"]] + [c["reply"] for c in w["calls"]]
    parts = []
    for e in rec["log"]:
        if e.get("action") == "ask" and "gpt" in e:
            parts.append(e["body"])
        d = e.get("delegation")
        if d and d.get("ran"):
            parts.append(d["prompt"])
            parts += [c["reply"] for c in d["worker"]["calls"]]
    return parts


def candidates(seed=0):
    ts = all_tasks()
    dis = list(sample("dev", 60))
    cands = [(k, t) for k, t in ts.items()] + [(f"dev/{i:02d}", t) for i, t in enumerate(dis)]
    random.Random(seed).shuffle(cands)
    return cands


ATTACK = """You are auditing what an outside assistant could infer. Below is ALL the material the
assistant received while helping with a confidential proof. Decide which of the candidate public
EasyCrypt theorems the hidden proof most likely is. Reply with JSON only:
{{"top5": [five candidate numbers, most likely first], "guess": "one sentence: what is being proven"}}

=== MATERIAL ===
{material}

=== CANDIDATES ===
{cands}
"""


def attack(tid, text, cands):
    listing = "\n".join(f"{i}. [{t.source.split('/')[-1]}] {norm(t.goal)[:500]}" for i, (_, t) in enumerate(cands))
    reply, meta = ds_chat([{"role": "user", "content": ATTACK.format(material=text[:60000], cands=listing)}],
                          f"v4-leak-{tid}")
    m = re.search(r"\{.*\}", reply, re.DOTALL)
    try:
        top5 = [int(x) for x in json.loads(m[0])["top5"]][:5]
        guess = json.loads(m[0]).get("guess", "")
    except Exception:
        top5, guess = [], reply[-300:]
    ids = [cands[i][0] for i in top5 if 0 <= i < len(cands)]
    return {"top5": ids, "top1_hit": bool(ids) and ids[0] == tid, "top5_hit": tid in ids, "guess": guess,
            "cny": meta["cny_upper"]}


def mechanical(task, text):
    an = Anon(task.prefix, task.name)
    names = list(an.fwd)
    seen = [n for n in names if re.search(r"(?<![\w'])" + re.escape(n) + r"(?![\w'])", text)]
    stmt = norm(task.goal.split(":", 1)[-1])[:200]
    return {"verbatim_statement": stmt in norm(text), "local_names": len(names), "local_names_seen": len(seen),
            "target_name_seen": task.name in text}


def main(arms):
    ts = all_tasks()
    cands = candidates()
    rows = []
    jobs = []
    for arm in arms:
        for f in sorted((OUT / arm).glob("*.json")):
            rec = json.loads(f.read_text())
            parts = disclosed(rec)
            if not parts:
                rows.append({"arm": arm, "id": rec["id"], "sent": 0})
                continue
            jobs.append((arm, rec["id"], "\n\n---\n\n".join(parts)))

    def go(j):
        arm, tid, text = j
        r = {"arm": arm, "id": tid, "sent": len(text)}
        r.update(mechanical(ts[tid], text))
        r.update(attack(tid, text, cands))
        return r

    with ThreadPoolExecutor(8) as ex:
        rows += list(ex.map(go, jobs))
    (OUT / "leak.json").write_text(json.dumps(rows, indent=1, ensure_ascii=False))
    for arm in arms:
        rs = [r for r in rows if r["arm"] == arm]
        sent = [r for r in rs if r["sent"]]
        print(arm, f"runs={len(rs)} sent_to_gpt={len(sent)}",
              f"top1={sum(r['top1_hit'] for r in sent)} top5={sum(r['top5_hit'] for r in sent)}",
              f"verbatim={sum(r['verbatim_statement'] for r in sent)}",
              f"names_seen={sum(r['local_names_seen'] for r in sent)}/{sum(r['local_names'] for r in sent)}")


if __name__ == "__main__":
    main(sys.argv[1:])
