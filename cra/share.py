"""How much of each final proof GPT authored, and whether the hand-off was at the top-level goal."""
import json
import sys
from .collab import OUT


def toks(s):
    return len((s or "").split())


def main(arms, prefix=""):
    print("| arm | solved | solved w/ GPT | top-level hand-offs | GPT share of final proof (tokens, median) | DeepSeek partial before hand-off (median tokens) |")
    print("|---|---:|---:|---:|---:|---:|")
    for arm in arms:
        rs = [json.loads(f.read_text()) for f in sorted((OUT / (prefix + arm)).glob("*.json"))]
        shares, partial, top, helped = [], [], 0, 0
        for r in rs:
            ds = [e["delegation"] for e in r["log"] if (e.get("delegation") or {}).get("ran")]
            top += sum(1 for d in ds if not d["script"])
            if r["solved"] and ds:
                win = [d for d in ds if d.get("solved")]
                if win:
                    helped += 1
                    d = win[-1]
                    shares.append((toks(r["proof"]) - toks(d["script"])) / max(1, toks(r["proof"])))
                    partial.append(toks(d["script"]))
        med = lambda x: sorted(x)[len(x) // 2] if x else 0
        print(f"| {arm} | {sum(r['solved'] for r in rs)}/{len(rs)} | {helped} | {top} | {med(shares):.0%} | {med(partial)} |")


if __name__ == "__main__":
    main([a for a in sys.argv[1:] if not a.startswith("--")], "hard-" if "--hard" in sys.argv else "")
