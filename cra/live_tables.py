"""Produce a compact appendix from saved statistics, with no new model calls."""

from .live import LOG, OUT, read
from .live_audit import cost
from .live_play import stage
from .run import write

NAMES = {
    "N": "A 自主修复",
    "L": "B 总问类别",
    "S": "B 扩展 总问结构",
    "live_when": "动态只学是否问",
    "live_how": "动态只学怎么问",
    "live_joint": "D 动态联合",
    "live_batch": "动态一次拟合",
    "live_ungated": "动态去验证门控",
    "A": "固定排错卡",
    "B": "固定数学卡",
    "fixed_when": "广播只学是否用",
    "fixed_how": "广播只学选卡",
    "fixed_joint": "广播联合",
    "fixed_batch": "广播一次拟合",
    "fixed_ungated": "广播去验证门控",
    "Astra": "E 原时限",
    "extended": "E 超时题延长",
}


def pct(x):
    return "—" if x is None else f"{x:.1%}"


def appendix():
    stats = read(OUT / "statistics.json")
    stability = read(OUT / "stability.json")["summary"]
    rows = [
        "# 完整消融与推理强度",
        "",
        "[主报告](report.md) · [交互查看](dashboard.html) · [逐题矩阵](matrix.csv) · [逐次回执](usage.csv) · [稳定性](stability.json)",
        "",
        "双验为原独立编译和串行复查均通过。严格子集剔除补充参考或任何主动作有传输失败的题。「主动」指部署时向 GPT 发送的目标相关咨询次数，固定广播可在引入目标前取得。费用只算该策略使用的 DeepSeek 回执，含共享首轮，不含开发与其他分支。各行复用轨迹，不能相加。",
        "",
    ]
    extra = {}
    for part, d in stats.items():
        title = "公开主比较" if part == "test" else "跨文件复测"
        g = d["groups"]
        n = d["size"]
        matrix = d["matrix"]
        rows += [
            f"## {title} · {n} 题",
            "",
            f"DeepSeek 首轮通过 {d['first_passed']} 题，{d['eligible']} 题进入修复。原定 GPT 有 {len(d['primary_missing'])} 题至少一次无回执。严格子集保留 {g['N']['strict_n']} 题。",
            "",
            "|策略|通过|复查|双验|相对自主修复独赢 / 独输|弥补率原 / 延长|严格子集通过|主动|元|",
            "|---|---:|---:|---:|---|---|---:|---:|---:|",
        ]
        details = {}
        for a, name in NAMES.items():
            v = g[a]
            s = stability[part][a]
            z = v["N"]
            ref = a in ("Astra", "extended")
            if not ref:
                choices = [(k, r["actions"][a]) for k, r in matrix.items()]
                requests = sum(x in ("L", "S") for k, x in choices)
                amount = sum(
                    cost(read(LOG / k / "first.json"))
                    + (0 if x == "-" else cost(read(LOG / k / (stage(x) + ".json"))))
                    for k, x in choices
                )
                details[a] = {
                    "paid_cny": amount,
                    "dynamic_requests": requests,
                    "routes": v["actions"],
                }
            shown = "—" if ref else f"{pct(v['gcr'])} / {pct(v['gcr_extended'])}"
            rows.append(
                f"|{name}|{v['passed']}|{s['serial']}|{s['both']}|{len(z['wins'])} / {len(z['losses'])}|{shown}|{v['strict_solved']}|"
                + ("—|订阅|" if ref else f"{requests}|{amount:.2f}|")
            )
        rows += [
            "",
            "### 观察者与请求内容",
            "",
            "|策略|识别具体题|识别来源|识别目的|唯一匹配数|事件 bit|全文经验 bit|原题名命中|",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ]
        for a, name in list(NAMES.items())[:-2]:
            v = g[a]["privacy"]
            rows.append(
                f"|{name}|{pct(v['match_top1'])}|{pct(v['file_match'])}|{pct(v.get('intent_match'))}|{v['unique_match']}|{abs(v['event_bits']):.2f}|{abs(v['empirical_bits']):.2f}|{v['raw_name_hits']}|"
            )
        rows += [
            "",
            "固定广播的单条公开请求与题目无关。即使本地只使用一张卡，外部没有收到选择结果。具体题按均匀随机打破匹配平局，来源和目的按候选中的多数类猜测。全文经验 bit 用单次观测统计，不能当作真实信道泄漏的保证。",
            "",
            "### 策略选择的作用",
            "",
        ]
        for m, alts in [("live", "NLS"), ("fixed", "NAB")]:
            v = g[m + "_joint"]
            random = v["random"]
            oracle = sum(any(r["passed"][a] for a in alts) for r in matrix.values())
            counts = "、".join(f"{a} {v['actions'].get(a, 0)}" for a in alts)
            win = v["N"]["wins"]
            loss = v["N"]["losses"]
            render = lambda seq, matrix=matrix: (
                "、".join(matrix[k]["task"] for k in seq) or "无"
            )
            rows += [
                f"- **{NAMES[m + '_joint']}** 在失败题分配 {counts}。实测 {v['passed']} 题。同样行动次数均匀置换的期望为 {random['mean']:.2f} 题，置换结果至少同样好的概率为 {pct(random['at_least_observed'])}。若事后偷看三条分支答案，最多可通过 {oracle} 题，这仅作潜在空间诊断。",
                f"  - 相对自主修复，净增 {v['N']['delta']}，双侧符号检验 p={v['N']['p']:.3f}，逐个剔除一个来源文件时净增范围 {v['leave_one_file_out_net']}。",
                f"  - 独赢题为 {render(win)}。独输题为 {render(loss)}。",
            ]
            details[m + "_joint"]["oracle"] = oracle
        extra[part] = details
        rows += [""]
    rows += [
        "## 实际采集量",
        "",
        "全部使用 high。N、L、S、broadcastA、broadcastB 行都是 DeepSeek Flash 修复。askL 和 askS 行才是 GPT 咨询。ref 是原时限，extended 只计另跑的 GPT 轨迹。cover 是原定槽位已记录的请求，另有 5 个中止进程无回执。原日志中的 A、B 为两种废弃的预分配卡片，另加前缀 pilot 标明，与上文的实验组 A、B 区分。推理 token 中位数仅使用收到用量的请求。",
        "",
        "|记录|请求|有回执|推理中位数|截断|检查超时|API 估算元|",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for k, v in sorted(read(OUT / "usage.json").items()):
        rows.append(
            f"|{('pilot-' + k) if k in ('A', 'B') else k}|{v['n']}|{v['received']}|{v['median']}|{v['truncated']}|{v['check_timeouts']}|{v['total']:.3f}|"
        )
    (OUT / "tables.md").write_text("\n".join(rows) + "\n")
    write(OUT / "deployment.json", extra)


if __name__ == "__main__":
    appendix()
