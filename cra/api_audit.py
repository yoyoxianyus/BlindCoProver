"""No new inference. Audit a teacher/student run, export only marker-free demo proofs."""

import json
import re
import statistics

from .api_transfer import OUT, PRIVATE, generate
from .checker import check, compile_ec
from .followup import get_tokens, price
from .local_score import guard
from .run import write
from .tasks import ROOT, sha
from .teacher_api import prompt, source


def main():
    guard()
    cfg = json.loads((PRIVATE / "inputs.json").read_text())
    f = (OUT / "frozen.json").read_text()
    pack = json.loads(f)
    info = json.loads((OUT / "manifest.json").read_text())
    assert pack["prompt_hash"] == sha(prompt()) and pack["source_hash"] == sha(source())
    assert cfg["frozen"] == info["teacher"] == sha(f)
    assert sha(pack["guide"]) == pack["guide_hash"]
    assert all(tag not in prompt() + f for tag in cfg["seeds"])
    summary = {}
    proof_exports = []
    repeated = []
    for k in range(3):
        rs = []
        used = []
        for i, tag in enumerate(cfg["seeds"]):
            t = generate(i, tag)
            file = OUT / "evidence" / f"{k}-{i}.json"
            assert t.fingerprint == info["targets"][i]["source_hash"]
            if not file.exists():
                continue
            r = json.loads(file.read_text())
            for x in r["attempts"]:
                assert (
                    x["model"] == "deepseek-flash" and x["reasoning_effort"] == "high"
                )
                assert x["max_tokens"] == 393216 and x["thinking"] == "enabled"
                assert x["source_hash"] == t.fingerprint
            rs.append(r)
            if not any(r["attempts"][-1]["checks"]):
                continue
            last = r["attempts"][-1]
            p = json.loads(
                (PRIVATE / str(k) / t.name / f"{last['round']}.json").read_text()
            )
            idx = last["checks"].index(True)
            b = p["candidates"][idx]
            assert sha(t.render(b)) == r["digest"]
            ret = check(t, b, True)
            repeated.append(
                {
                    "group": k,
                    "id": i,
                    "original": r["passed"],
                    "serial": ret["ok"],
                    "timeout": ret["message"] == "Checker timeout",
                }
            )
            if not r["passed"]:
                continue
            # Drop all markers and synthetic identifier choices. Never send proof text to the teacher.
            if k == 2:
                src = t.render(b).replace(tag, "demo")
                ids = list(dict.fromkeys(re.findall(r"\bv[0-9a-f]{6}\b", src)))
                for name, alias in zip(
                    ids, ["hidden", "fuel", "hist", "pad", "selected", "seen"]
                ):
                    src = re.sub(r"\b" + name + r"\b", alias, src)
                assert all(marker not in src for marker in cfg["seeds"])
                path = PRIVATE / f"clean-{i}.ec"
                path.write_text(src)
                used.append(i)
        xs = [x for r in rs for x in r["attempts"]]
        summary[k] = {
            "total": len(rs),
            "passed": [r["id"] for r in rs if r["passed"]],
            "first": [r["id"] for r in rs if r["passed"] and len(r["attempts"]) == 1],
            "checks": sum(len(x["checks"]) for x in xs),
            "requests": len(xs),
            "estimate": round(sum(price(x) for x in xs), 6),
            "truncated": sum(x["finish"] == "length" for x in xs),
            "reasoning_median": statistics.median([get_tokens(x) for x in xs])
            if xs
            else None,
        }
        if k == 2 and len(rs) == 6:
            for i in used:
                src = (PRIVATE / f"clean-{i}.ec").read_text()
                ok, _ = compile_ec(src, replay=True)
                if ok:
                    (ROOT / f"examples/Transfer_{i}.ec").write_text(src)
                proof_exports.append({"id": i, "ok": ok, "hash": sha(src)})
    write(
        OUT / "audit.json",
        {
            "teacher": cfg["frozen"],
            "canary_absent": True,
            "ip_probe": guard(),
            "groups": summary,
            "exports": proof_exports,
            "additional_replay": repeated,
        },
    )
    print(summary, proof_exports)


if __name__ == "__main__":
    main()
