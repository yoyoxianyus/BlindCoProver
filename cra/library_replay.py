"""Post-hoc dependency ablation for the same scripts, with no further inference."""

import json
import re
from dataclasses import replace

from .checker import check
from .library_test import HEAD, OUT, PRIVATE, arm, artifacts, make
from .local_score import guard
from .run import write
from .tasks import sha


def main():
    guard()
    keys, pack, hints = artifacts()
    data = []
    for path in sorted((OUT / "evidence").glob("*.json")):
        r = json.loads(path.read_text())
        if not r["passed"]:
            continue
        k, i = map(int, path.stem.split("-"))
        base = make(i, keys["seeds"][i])
        t, _ = arm(base, k, pack, hints)
        ans = json.loads((PRIVATE / path.name).read_text())
        b = ans["candidates"][len(r["checks"]) - 1]
        assert sha(t.render(b)) == r["replay"]["digest"]
        lib = pack["sources"][k // 2]["library"] if k % 2 else {}
        common = (
            replace(
                base,
                prefix=HEAD + lib["cancel_right"] + "\n" + base.prefix[len(HEAD) :],
            )
            if lib
            else base
        )
        row = {
            "group": k,
            "index": i,
            "mentions": [n for n in lib if re.search(r"\b" + n + r"\b", b)],
        }
        variants = [("original", t)]
        if lib:
            variants.extend([("cancel_only", common), ("without", base)])
        for name, task in variants:
            result = check(task, b, True)
            row[name] = {
                "ok": result["ok"],
                "timeout": result["message"] == "Checker timeout",
            }
        data.append(row)
        print(k, i, row["mentions"], [row[n]["ok"] for n, _ in variants], flush=True)
    write(OUT / "dependency.json", data)


if __name__ == "__main__":
    main()
