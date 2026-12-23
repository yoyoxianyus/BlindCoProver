"""Clean mechanical audit separating SERVER-SENT text (prompt + checker/query replies)
from WORKER-GUESSED commands (c['text']), and classifying residual names into:
  - crypto_vocab: crypto/encryption/modules/query_counting + SDist crypto terms
  - local_defs: file-local definitions (length >= 2)
  - single_char: single-character identifiers
  - algebra_group: cyclic-group math names (group, exp, dt, order)
"""

import json
import re
import sys

from .checker import check
from .collab import OUT, all_tasks, bbm_tasks, fresh_tasks, hard_tasks, linexp_tasks
from .worker import Anon, Sem, Sem2, _crypto_names


def server_sent_text(rec, task):
    """Exact text sent FROM the local orchestrator/server TO GPT (excluding GPT's own typed commands)."""
    if rec["arm"] == "E":
        return rec["prompt"] + "\n\ncontext.ec:\n" + task.prefix + "\n" + "\n".join(c["reply"] for c in rec["worker"]["calls"])
    parts = []
    for e in rec["log"]:
        if e.get("action") == "ask" and "gpt" in e:
            parts.append(e["body"])
        for d in [x for x in (e.get("delegation"), e.get("lemma")) if x]:
            if d.get("ran"):
                parts.append(d["prompt"])
                parts.extend(c["reply"] for c in d["worker"]["calls"])
    return "\n".join(parts)


def worker_cmd_text(rec):
    if rec["arm"] == "E":
        return "\n".join(c["text"] for c in rec["worker"]["calls"])
    parts = []
    for e in rec["log"]:
        for d in [x for x in (e.get("delegation"), e.get("lemma")) if x]:
            if d.get("ran"):
                parts.extend(c["text"] for c in d["worker"]["calls"])
    return "\n".join(parts)


def audit_arms(arms, suite="main"):
    ts = {"main": all_tasks, "hard": hard_tasks, "fresh": fresh_tasks, "bbm": bbm_tasks, "linexp": linexp_tasks}[suite]()
    crypto = _crypto_names() | Sem2.SDIST_CRYPTO
    prefix = "" if suite == "main" else f"{suite}-"
    print("| arm | solved | sent | server-sent local_defs+crypto (>=2) | server-sent single_char | server-sent algebra | worker-guessed local/crypto |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    out = {}
    for arm in arms:
        d = OUT / (prefix + arm)
        if not d.exists():
            continue
        rows = []
        for f in sorted(d.glob("*.json")):
            rec = json.loads(f.read_text())
            if rec["id"] not in ts:
                continue
            t = ts[rec["id"]]
            sent_txt = server_sent_text(rec, t)
            cmd_txt = worker_cmd_text(rec)
            has_gpt = bool(sent_txt.strip())
            toks = set(re.findall(r"(?<![\w'])([A-Za-z_][\w']*)", t.prefix))
            local_defs = set(Anon(t.prefix, t.name).fwd) - {"main"}
            sens_multi = ((local_defs | (crypto & toks)) - {"group", "exp", "dt", "order"})
            sens_multi = {n for n in sens_multi if len(n) >= 2}
            sens_single = {n for n in (crypto & toks) if len(n) == 1} | set(re.findall(r"\b(?:declare\s+)?module(?:\s+type)?\s+([A-Z])(?![\w'])", t.prefix))
            alg = {"group", "exp", "dt", "order"} & toks

            def find_in(names, txt):
                return sorted(n for n in names if re.search(r"(?<![\w'])" + re.escape(n) + r"(?:(?=')|(?![\w']))", txt))

            s_multi = find_in(sens_multi, sent_txt) if has_gpt else []
            s_single = find_in(sens_single, sent_txt) if has_gpt else []
            s_alg = find_in(alg, sent_txt) if has_gpt else []
            w_multi = find_in(sens_multi, cmd_txt) if has_gpt else []
            rows.append({
                "id": rec["id"], "solved": rec["solved"], "has_gpt": has_gpt,
                "s_multi": s_multi, "s_multi_tot": len(sens_multi),
                "s_single": s_single, "s_alg": s_alg, "w_multi": w_multi,
            })
        sent_rows = [r for r in rows if r["has_gpt"]]
        print(f"| {arm} | {sum(r['solved'] for r in rows)}/{len(rows)} | {len(sent_rows)} | "
              f"{sum(len(r['s_multi']) for r in sent_rows)}/{sum(r['s_multi_tot'] for r in sent_rows)} | "
              f"{sum(len(r['s_single']) for r in sent_rows)} | "
              f"{sum(len(r['s_alg']) for r in sent_rows)} | "
              f"{sum(len(r['w_multi']) for r in sent_rows)} |")
        out[arm] = rows
    return out


if __name__ == "__main__":
    suite = "main"
    args = sys.argv[1:]
    if "--suite" in args:
        i = args.index("--suite")
        suite = args[i + 1]
        args = args[:i] + args[i + 2:]
    audit_arms(args, suite)
