"""Audit the high-effort pilot separately, preserving historical records."""

import argparse
import csv
import json
import statistics
from concurrent.futures import ThreadPoolExecutor

from .evolve import entries
from .replay import audit
from .run import write
from .tasks import ROOT, tasks

OUT = ROOT / "reports/followup"
NAMES = {
    "A": "Flash 基础",
    "B": "Flash + B",
    "C": "Flash + C",
    "P": "V4 Pro + B + 8 示例",
    "H": "Flash 24K",
    "I": "Flash 24K + B",
    "R": "V4 Pro 24K",
    "U": "Flash 384K",
    "W": "Flash 384K + B",
    "V": "V4 Pro 384K",
    "L": "6.1 Sol",
    "D": "6.3 Astra",
    "E": "6.2 Astra",
}
OLD = "ABCPDE"
NEW = "HLRIUVW"


def settings(arm):
    if arm in "UVW":
        return [("high", 393216)] * 2
    if arm in "ABCP":
        return [("off", 3072), ("low", 12288 if arm == "P" else 24576)]
    return [("high", None if arm in "LDE" else 24576)] * 2


def get_tokens(row):
    u = row.get("usage", {})
    if "reasoning_output_tokens" in u:
        return u["reasoning_output_tokens"]
    if not u:
        return None
    return u.get("completion_tokens_details", {}).get(
        "reasoning_tokens", 0 if row["arm"] in "ABCP" and row["round"] == 0 else None
    )


def price(x):
    if x["arm"] in "LDE" or not x.get("usage"):
        return 0
    miss, hit, out = (9, 0.30, 27) if x["arm"] in "RPV" else (2, 0.04, 8)
    u = x["usage"]
    total = (
        u["prompt_cache_miss_tokens"] * miss
        + u["prompt_cache_hit_tokens"] * hit
        + u["completion_tokens"] * out
    )
    return total / (2e6 if x["arm"] in OLD else 1e6)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--fresh",
        action="store_true",
        help="replay from scratch without overwriting the primary records",
    )
    opt = ap.parse_args()
    ts = tasks("test")
    locked = json.loads((ROOT / "protocol.json").read_text())["eligible"]
    cache = OUT / "audit.json"
    seen = {} if opt.fresh or not cache.exists() else json.loads(cache.read_text())
    jobs = [(t, a, seen, locked) for a in NEW for t in ts]
    with ThreadPoolExecutor(2) as ex:
        records = dict(r for r in ex.map(audit, jobs) if r)
    if opt.fresh:
        primary = json.loads(cache.read_text())
        assert set(primary) == set(records)
        d = {
            k: {"initial": primary[k]["passed"], "repeat": v["passed"]}
            for k, v in records.items()
        }
        print(
            "replay differences",
            [k for k, v in d.items() if v["initial"] != v["repeat"]],
        )
        write(OUT / "stability.json", d)
        return
    write(cache, records)
    records.update(json.loads((ROOT / "reports/replay.json").read_text()))
    byarm = {
        a: {
            t.name: records["test/" + a + "/" + t.name]
            for t in ts
            if "test/" + a + "/" + t.name in records
        }
        for a in NAMES
    }
    report = {}
    individual = []
    for arm, rs in byarm.items():
        data = [x for t in ts for x in entries("test", arm, t)]
        for rec in data:
            if arm in "UVW" and not rec.get("timeout"):
                assert (
                    rec["reasoning_effort"] == "high"
                    and rec["thinking"] == "enabled"
                    and rec["max_tokens"] == 393216
                )
        stages = []
        for i, (effort, limit) in enumerate(settings(arm)):
            xs = [x for x in data if x["round"] == i]
            tots = [get_tokens(x) for x in xs if get_tokens(x) is not None]
            stages.append(
                {
                    "effort": effort,
                    "max_tokens": limit,
                    "n": len(xs),
                    "reasoning_count": len(tots),
                    "reasoning_total": sum(tots),
                    "reasoning_median": statistics.median(tots) if tots else None,
                    "empty": sum(not any(x["candidates"]) for x in xs),
                    "timeout": sum(bool(x.get("timeout")) for x in xs),
                    "length": sum(x.get("finish") == "length" for x in xs),
                    "solved": sum(
                        v["passed"] and (v["rank"] - 1) // 3 == i for v in rs.values()
                    ),
                }
            )
            for x in xs:
                individual.append(
                    {
                        "arm": arm,
                        "model": NAMES[arm],
                        "task": x["task"],
                        "round": i + 1,
                        "effort": effort,
                        "cap": limit,
                        "reasoning_tokens": get_tokens(x),
                        "output_tokens": x.get("usage", {}).get(
                            "completion_tokens", x.get("usage", {}).get("output_tokens")
                        ),
                        "seconds": x["seconds"],
                        "status": "timeout"
                        if x.get("timeout")
                        else x.get("finish", "completed"),
                        "empty": not any(x["candidates"]),
                        "cost_cny": round(price(x), 6) if arm not in "DEL" else None,
                    }
                )
        report[arm] = {
            "model": NAMES[arm],
            "n": len(rs),
            "solved": sum(v["passed"] for v in rs.values()),
            "all_empty_tasks": sum(
                not any(any(x["candidates"]) for x in entries("test", arm, t))
                for t in ts
                if t.name in rs
            ),
            "passes_over_24576": [
                x["task"]
                for x in data
                if x["task"] in rs
                and rs[x["task"]]["passed"]
                and (rs[x["task"]]["rank"] - 1) // 3 == x["round"]
                and get_tokens(x)
                and get_tokens(x) > 24576
            ],
            "attempts_over_24576": sum(
                1 for x in data if get_tokens(x) and get_tokens(x) > 24576
            ),
            "rounds": stages,
            "cost_cny": round(sum(price(x) for x in data), 6)
            if arm not in "LDE"
            else None,
        }
    diffs = {}
    for a, b in [
        "HA",
        "IB",
        "IH",
        "RH",
        "RP",
        "LH",
        "LD",
        "LE",
        "RD",
        "HD",
        "UH",
        "VR",
        "VU",
        "WU",
        "WI",
        "VD",
        "UD",
        "VL",
        "UL",
    ]:
        left, right = byarm[a], byarm[b]
        common = sorted(set(left) & set(right))
        diffs[a + "-" + b] = {
            "n": len(common),
            "gains": [
                k for k in common if left[k]["passed"] and not right[k]["passed"]
            ],
            "losses": [
                k for k in common if right[k]["passed"] and not left[k]["passed"]
            ],
        }
    write(OUT / "stats.json", {"arms": report, "diffs": diffs})
    with (OUT / "calls.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(individual[0]))
        w.writeheader()
        w.writerows(individual)
    with (OUT / "matrix.csv").open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["source", "task", *NAMES])
        for t in ts:
            w.writerow(
                [t.source, t.name]
                + [
                    (
                        "pending"
                        if t.name not in vs
                        else (vs[t.name]["rank"] if vs[t.name]["passed"] else "-")
                    )
                    for vs in byarm.values()
                ]
            )
    lines = [
        "# EasyCrypt 公开引理复测 · 思考强度与用量",
        "",
        "每题最多两轮，每轮至多 3 个候选。解题数只统计已结束且复核完的题。用量含已收到的全部回执，包括未完成两轮的题。未满 28 题时不要比较胜率。",
        "",
        "|组别|首轮 / 修复强度|输出上限|首轮过|累计过|推理 token 中位数|截断|空回答|超时|人民币估算|",
        "|---|---|---|---:|---:|---|---|---|---|---:|",
    ]
    for a, x in report.items():
        z = x["rounds"]

        def both(field, z=z):
            return " / ".join(
                str(round(i[field]))
                if isinstance(i[field], float)
                else str(i[field])
                if i[field] is not None
                else "—"
                for i in z
            )

        amt = "订阅" if x["cost_cny"] is None else f"{x['cost_cny']:.2f}"
        lines.append(
            f"|{a} {x['model']}|{both('effort')}|{both('max_tokens')}|{z[0]['solved']}|{x['solved']}/{x['n']}|{both('reasoning_median')}|{both('length')}|{both('empty')}|{both('timeout')}|{amt}|"
        )
    lines += [
        "|S 6.1 Astra|请求 high 未获支持|—|—|未运行|—|—|—|—|—|",
        "",
        "斜线左侧是首轮，右侧是修复。首轮通过后不请求修复，所以后者只覆盖更难的子集。截断、空回答和超时可以重叠。中位数按有用量记录的请求计算并四舍五入。未开启推理且无推理字段的请求记 0，超时无回执从中位数剔除。Codex 未设置显式输出 token 上限。厂商间 high 不代表相同算力。原实验走非高峰价，复测走高峰价。",
        "",
        "[逐次用量](calls.csv) · [逐题槽位](matrix.csv) · [配对差异和完整统计](stats.json) · [复核记录](audit.json) · [6.1 Astra 返回](astra61.json)",
    ]
    (OUT / "effort.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines[6:17]))


if __name__ == "__main__":
    main()
