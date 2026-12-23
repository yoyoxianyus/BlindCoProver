"""Where can the decision policy gain points? No further generation."""

from collections import Counter

from .live import LOG, OUT, build, feedback, freeze, read, sha, write
from .live_agent import decide, fixed_advice, load_policy, prepend
from .live_play import broadcast, stage
from .live_policy import row
from .live_query import payload, unmask


def measure():
    rs = freeze()
    study = {}
    for part in ("dev", "validation", "test", "holdout"):
        cases = {}
        policies = {m: load_policy(m) for m in ["live", "fixed"]}
        for k, t in rs.items():
            if t.split != part:
                continue
            data = row(k, t)
            if not data["eligible"]:
                continue
            f = read(LOG / k / "first.json")
            d = {a: read(LOG / k / f"{stage(a)}.json") for a in "NLSAB"}
            picks = {m: decide(t, f, p, legacy=True) for m, p in policies.items()}
            for a in "NLSAB":
                if a in ("L", "S"):
                    q, table = payload(t, f, a, legacy=True)
                    msg = read(LOG / k / f"ask{a}.json")
                    assert msg["query"] == q
                    text = unmask(msg["reply"], table)
                else:
                    text = fixed_advice(broadcast(), a)
                assert d[a]["prompt_hash"] == sha(build(t, prepend(text), feedback(f)))
            cases[k] = {
                "success": "".join(a for a in "NLS" if data["passed"][a]) or "none",
                "advice_changed_prompt": d["L"]["prompt_hash"] != d["N"]["prompt_hash"],
                "changed_first_candidate": d["L"]["candidates"][0]
                != d["N"]["candidates"][0],
                "changed_any_candidate": d["L"]["candidates"] != d["N"]["candidates"],
                "selected": picks,
            }
        study[part] = {
            "counts": dict(Counter(x["success"] for x in cases.values())),
            "first_changed": sum(x["changed_first_candidate"] for x in cases.values()),
            "prompt_changed": sum(x["advice_changed_prompt"] for x in cases.values()),
            "cases": cases,
        }
    write(OUT / "mechanism.json", study)
    for part, data in study.items():
        print(part, data["counts"], data["first_changed"])


if __name__ == "__main__":
    measure()
