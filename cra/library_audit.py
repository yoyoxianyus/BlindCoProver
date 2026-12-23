"""Serial scoring and removal of identifiers. No inference."""

import json
import random
import re
import statistics

from .checker import check, compile_ec
from .followup import get_tokens, price
from .library_test import OUT, PRIVATE, arm, artifacts, make
from .local_score import guard
from .prompt import build
from .run import write
from .tasks import ROOT, sha


def clean(src, tag):
    src = src.replace(tag, "demo")
    ids = list(dict.fromkeys(re.findall(r"\bv[0-9a-f]{6}\b", src)))
    for n, alias in zip(ids, ["hidden", "fuel", "hist", "pad", "selected", "seen"]):
        src = re.sub(r"\b" + n + r"\b", alias, src)
    assert tag not in src and not re.search(r"\bv[0-9a-f]{6}\b", src)
    return src


def main():
    guard()
    keys, pack, hints = artifacts()
    manifest = json.loads((OUT / "manifest.json").read_text())
    assert manifest["frozen"] == keys["frozen"]
    jobs = [(i, k) for i in range(4) for k in range(4)]
    random.Random(415).shuffle(jobs)
    rows = []
    exports = []
    for i, k in jobs:
        path = PRIVATE / f"{k}-{i}.json"
        if not path.exists():
            continue
        r = json.loads(path.read_text())
        tag = keys["seeds"][i]
        t, hint = arm(make(i, tag), k, pack, hints)
        expected = manifest["records"][i]["groups"][k]
        assert expected["context"] == r["source_hash"] == t.fingerprint
        assert expected["query"] == r["prompt_hash"] == sha(build(t, hint))
        assert (
            r["thinking"] == "enabled"
            and r["reasoning_effort"] == "high"
            and r["max_tokens"] == 393216
        )
        assert r["model"] == "deepseek-flash"
        dest = OUT / "evidence" / path.name
        if not dest.exists():
            out = {q: v for q, v in r.items() if q != "candidates"}
            out.update(passed=False, checks=[], replay=None)
            for b in r["candidates"]:
                a = check(t, b)
                out["checks"].append(
                    {
                        "ok": a["ok"],
                        "timeout": a["message"] == "Checker timeout",
                        "digest": sha(b),
                    }
                )
                if a["ok"]:
                    ret = check(t, b, True)
                    out["replay"] = {
                        "ok": ret["ok"],
                        "timeout": ret["message"] == "Checker timeout",
                        "digest": ret["sha256"],
                    }
                    out["passed"] = ret["ok"]
                    break
            write(dest, out)
        out = json.loads(dest.read_text())
        rows.append(out)
        print(k, i, out["passed"], flush=True)
        if out["passed"] and k in (1, 3):
            b = r["candidates"][len(out["checks"]) - 1]
            assert sha(t.render(b)) == out["replay"]["digest"]
            src = clean(t.render(b), tag)
            assert all(s not in src for s in keys["seeds"])
            ok, _ = compile_ec(src, replay=True)
            target = f"Library_{k}_{i}.ec"
            if ok:
                (ROOT / "examples" / target).write_text(src)
            exports.append({"file": target, "ok": ok, "digest": sha(src)})
    groups = {}
    for k in range(4):
        group = [r for r in rows if r["arm"] == f"X{k}"]
        if not group:
            continue
        groups[k] = {
            "n": len(group),
            "solved": sorted(int(r["task"]) for r in group if r["passed"]),
            "requests": len(group),
            "estimate": round(sum(price(r) for r in group), 6),
            "truncated": sum(r["finish"] == "length" for r in group),
            "timeouts": sum(
                s["timeout"]
                for r in group
                for s in r["checks"] + ([r["replay"]] if r["replay"] else [])
            ),
            "reasoning_median": statistics.median(get_tokens(r) for r in group),
        }
    write(
        OUT / "audit.json",
        {"groups": groups, "canary_absent": True, "exports": exports},
    )
    print(groups)


if __name__ == "__main__":
    main()
