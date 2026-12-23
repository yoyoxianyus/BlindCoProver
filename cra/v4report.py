"""Tables for the v4 collaboration round: pass counts, paired gains, cost and GPT exposure."""

import json
import sys

from .collab import OUT, all_tasks

ARMS = sys.argv[1:] or ["A", "Bchat", "Bdel", "Banon", "E"]


def load(arm):
    return {json.loads(f.read_text())["id"]: json.loads(f.read_text()) for f in (OUT / arm).glob("*.json")}


def gpt_cost(rec):
    """GPT calls, wall seconds and tokens spent on GPT inside one task run."""
    runs = []
    if rec["arm"] == "E":
        runs.append(rec["worker"])
    for e in rec.get("log", []):
        if e.get("gpt"):
            runs.append({"seconds": e["gpt"]["meta"].get("seconds", 0), "usage": e["gpt"]["meta"].get("usage")})
        for d in (e.get("delegation"), e.get("lemma")):
            if d and d.get("ran"):
                runs.append(d["worker"])
    tok = sum((r.get("usage") or {}).get("input_tokens", 0) + (r.get("usage") or {}).get("output_tokens", 0) for r in runs)
    out = sum((r.get("usage") or {}).get("output_tokens", 0) + (r.get("usage") or {}).get("reasoning_output_tokens", 0) for r in runs)
    return len(runs), sum(r.get("seconds", 0) for r in runs), tok, out


def main():
    ts = all_tasks()
    data = {a: load(a) for a in ARMS}
    lines = []
    p = lines.append
    for split, n in (("test", 28), ("holdout", 12)):
        ids = [k for k in ts if k.startswith(split)]
        p(f"\n### {split} ({n} tasks)\n")
        p("| arm | ran | pass | +vs A | -vs A | solved after GPT involvement | DeepSeek CNY | GPT calls | GPT wall min |")
        p("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
        A = data["A"]
        sc = {}
        for arm in ARMS:
            d = data[arm]
            ran = [k for k in ids if k in d]
            ok = {k for k in ran if d[k]["solved"]}
            aok = {k for k in ids if k in A and A[k]["solved"]}
            both = [k for k in ran if k in A]
            gain = sum(1 for k in both if k in ok and k not in aok)
            loss = sum(1 for k in both if k not in ok and k in aok)
            helped = sum(1 for k in ok if arm != "E" and (d[k].get("asks") or d[k].get("delegations") or d[k].get("lemmas")))
            cny = sum(d[k].get("ds_cny") or 0 for k in ran)
            g = [gpt_cost(d[k]) for k in ran]
            sc[arm] = len(ok)
            p(f"| {arm} | {len(ran)} | {len(ok)} | {gain} | {loss} | {helped if arm != 'E' else '-'} | {cny:.2f} | "
              f"{sum(x[0] for x in g)} | {sum(x[1] for x in g) / 60:.0f} |")
        if sc["E"] > sc["A"]:
            p("\nGap closed (B-A)/(E-A): " + ", ".join(
                f"{a} {(sc[a] - sc['A']) / (sc['E'] - sc['A']):.0%}" for a in ARMS if a not in ("A", "E")))
        p("\nPer task (1 = verified):\n")
        p("| id | name | " + " | ".join(ARMS) + " |")
        p("|---|---|" + "---:|" * len(ARMS))
        for k in ids:
            p(f"| {k} | {ts[k].name} | " + " | ".join(
                ("1" if data[a][k]["solved"] else "0") if k in data[a] else "-" for a in ARMS) + " |")
    text = "\n".join(lines)
    (OUT / "tables.md").write_text(text)
    print(text)


if __name__ == "__main__":
    main()
