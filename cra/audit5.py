"""Mechanical audit of what crossed the boundary to GPT (no model calls).

For every task run, over the exact text GPT received:
  names     sensitive names seen in clear: identifiers defined in the hidden file, plus
            cryptographic-vocabulary names from the stdlib that occur in the file
  top_raw   the original top-level goal sequent appears
  top_san   the sanitised top-level goal sequent appears (i.e. the whole statement was handed over)
  file      a 200-char window of the file prefix appears
"""

import json
import re
import sys

from .checker import check
from .collab import OUT, all_tasks, hard_tasks
from .intent import sessions
from .worker import Anon, Sem, _crypto_names


def norm(s):
    return " ".join(s.split())


def main(arms, hard=False):
    ts = hard_tasks() if hard else all_tasks()
    crypto = _crypto_names()
    cache = {}
    rows = []
    for arm in arms:
        d = OUT / (("hard-" if hard else "") + arm)
        for f in sorted(d.glob("*.json")):
            rec = json.loads(f.read_text())
            t = ts[rec["id"]]
            if rec["arm"] == "E":
                rec["context"] = t.prefix
            ss = sessions(rec)
            text = "\n".join(ss)
            if t.name not in cache:
                toks = set(re.findall(r"(?<![\w'.])([A-Za-z_][\w']*)", t.prefix))
                sens = (set(Anon(t.prefix, t.name).fwd) | (crypto & toks)) - {"main"}
                top = check(t, "idtac.")["message"].split("[critical]")[0]
                body = top.split("-" * 20)[-1].strip("- \n")
                cache[t.name] = (sens, norm(body), norm(Sem(t.prefix, t.name, t.source).hide(body)))
            sens, top_raw, top_san = cache[t.name]
            seen = sorted(n for n in sens if re.search(r"(?<![\w'])" + re.escape(n) + r"(?![\w'])", text))
            nt = norm(text)
            win = norm(t.prefix)[:200]
            rows.append({"arm": arm, "id": rec["id"], "solved": rec["solved"], "sessions": len(ss),
                         "names_seen": len(seen), "names_total": len(sens), "seen": seen[:30],
                         "top_raw": bool(ss) and top_raw in nt, "top_san": bool(ss) and top_san in nt,
                         "file": bool(ss) and win in nt})
    (OUT / ("audit5-hard.json" if hard else "audit5.json")).write_text(json.dumps(rows, indent=1))
    print("| arm | solved | tasks sent to GPT | tasks with any sensitive name | names seen / total (sent tasks) | top-level statement sent (raw / sanitised) | file text sent |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for arm in arms:
        rs = [r for r in rows if r["arm"] == arm]
        s = [r for r in rs if r["sessions"]]
        print(f"| {arm} | {sum(r['solved'] for r in rs)}/{len(rs)} | {len(s)} | {sum(r['names_seen'] > 0 for r in s)} | "
              f"{sum(r['names_seen'] for r in s)}/{sum(r['names_total'] for r in s)} | "
              f"{sum(r['top_raw'] for r in s)} / {sum(r['top_san'] for r in s)} | {sum(r['file'] for r in s)} |")


if __name__ == "__main__":
    hard = "--hard" in sys.argv
    main([a for a in sys.argv[1:] if not a.startswith("--")], hard)
