"""Offline exploratory recovery for a synchronized conditional after an assignment."""

import re

from .checker import check
from .evolve import entries
from .pir import target
from .run import write
from .tasks import ROOT


def variants(body, diagnostic):
    if "invalid first instruction" not in diagnostic:
        return
    m = re.search(r"(?m)^(\s*)wp\.\s+if\.", body)
    if not m:
        return
    for intro in ["sp; wp; if.", "sp; wp; if; first by auto."]:
        yield body[: m.start()] + m[1] + intro + body[m.end() :]


def main():
    t = target()
    log = []
    for row in entries("demo", "compose", t):
        for index, (b, c) in enumerate(zip(row["candidates"], row["checks"])):
            for v in variants(b, c["message"]):
                r = check(t, v)
                log.append(
                    {"round": row["round"], "index": index, "body": v, "check": r}
                )
                print(v, r["ok"], r["message"][-240:], flush=True)
                if "all goals are closed" in r["message"]:
                    # A goal discharged earlier than the model expected.
                    trimmed = v.strip().rsplit("\n", 1)[0].rstrip()
                    r = check(t, trimmed)
                    log.append(
                        {
                            "round": row["round"],
                            "index": index,
                            "body": trimmed,
                            "check": r,
                        }
                    )
                    print("trim", r["ok"], r["message"][-180:], flush=True)
                if r["ok"]:
                    break
    write(ROOT / "reports/repair.json", log)


if __name__ == "__main__":
    main()
