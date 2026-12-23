# BlindCoProver

**面向密码学形式化验证的隐私感知协作证明代理：国产模型统筹 + 最小切片脱敏外包 + 本地 EasyCrypt 严格验真**

[English README](README.md) | [v7 完整报告（后量子混合 KEM 新定理）](reports/v7_mu_linexp/report.md) | [v6 完整报告（诱饵坍塌修复、侧信道消融与 BBM2000）](reports/v6/report.md)

---

## 核心思路

建立在密码学科的敏感性与当前外部 AI 对密码研究监管趋严的背景下，本项目提出并实现了一套**协作式形式化密码定理证明代理（**BlindCoProver**，包名 `cra`）**：

- **国产模型管全局（`DeepSeek V4 Flash`）**：负责统筹整条证明路线、交互式查询本地 EasyCrypt 环境并直接处理常规步骤，避免把完整定理与研究背景直接暴露给外部模型。
- **最小切片 + 语义脱敏外包（`GPT-6.3 Astra`）**：遇到高难度子目标（如关系逻辑 `byequiv`、`upto-bad`、`PROM` 随机预言机转换、概率测度划分）时，仅抽取最小必要上下文并进行语义脱敏（`Bsem` / `Bsem2`），在独立新会话中外包给更强的外部模型。
- **本地验证器严格验真（`EasyCrypt`）**：外部模型返回的每段证明脚本都会还原回原始符号，由本地 EasyCrypt + Z3/CVC5 严格检查并最终独立从头重放验证，确保**零 `admit`、零额外数学公理**。

> **信任边界说明**：当前实现中 DeepSeek 通过 API 充当受信任的统筹方，EasyCrypt 在本地执行验真，仅对外部 GPT-6.3 Astra 实施最小切片与语义脱敏隔离。

---

## 核心实验结果

### 1. 多基准显著能力跃升（`A` 纯 DeepSeek vs `Bsem` 协作代理 vs `E` 纯明文 GPT-6.3 Astra）

| 测试基准 | `A`（纯 DeepSeek） | `Bsem` / `Bsem2`（协作框架） | `E`（纯明文 GPT-6.3 Astra） | 独立重放零 `admit` 交付物 |
|---|---:|---:|---:|---|
| **主测试集（40 题）** | 18 / 40 (45.0%) | **38 / 40 (95.0%)** | 40 / 40 (100%) | — |
| **困难测试集（30 题）** | 4 / 30 (13.3%) | **25 / 30 (83.3%)** | 30 / 30 (100%) | — |
| **全新未公开自写题（10 题）** | 2 / 10 (20.0%) | **10 / 10 (100%)** | 10 / 10 (100%) | [`cra/fresh/`](cra/fresh/) |
| **BBM2000 多查询 ElGamal 紧致证明** | 1 / 9 (11.1%) | **8 / 8 分解链**（最小切片 5/5） | 9 / 9 (100%) | [`BBM2000_Bsem_verified.ec`](cra/bbm2000/BBM2000_Bsem_verified.ec)（344 行，0 `admit`） |
| **后量子混合 KEM 定理（`MU_LinExp_HybridKEM`）** | 3 / 21 (14.3%) | **21 / 21 (100%)**\* | 20 / 21 (95.2%)\* | [`MU_LinExp_HybridKEM_Bsem_verified.ec`](cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec)（1,550 行，0 `admit`，**17.05 s** 重放通过） |

*\*方法学诚实说明：`MU_LinExp_HybridKEM` 的 21 条记录在骨架迭代过程中保留了不同历史前缀（13/21 存在前缀演进）且检查预算不同（`Bsem` 合计 174 次 vs `E` 130 次），因此不宣称 `Bsem` 在严格同口径下超越纯明文 `E`；真正实锤的结果是协作框架将纯 DeepSeek 无法闭环（3/21）的高难定理完整推进到 **1,550 行、0 `admit`、逐字节可复现的机证成品**（独立重放日志见 [`replay_verification.log`](reports/v7_mu_linexp/replay_verification.log)）。*

### 2. 机证的后量子混合 KEM 定理：`MU_LinExp_HybridKEM`

我们形式化并端到端零 `admit` 机器验证了一类**自适应跨用户线性密钥暴露下的多用户混合经典（Okamoto-HPS）+ 后量子（抽象群值 `PQ_KEM`）密钥封装精确安全归约定理**：

- **构造**：每用户经典密钥/密文开销与用户数 $N$ 无关（$\mathrm{pk}_i = g^{X_1[i]} h^{X_2[i]}$，$c_{\mathrm{cl}} = (g^y, h^y)$），与任意群值后量子 KEM 直接群乘组合 $K_{\mathrm{hyb}} = K_{\mathrm{cl}} \cdot K_{\mathrm{pq}}$，组合器本身**不额外调用随机预言机（ROM）或 PRF**。
- **后挑战跨用户线性暴露可容许性（`L02`）**：基于平移见证矩阵（`valid_witness`），机证普通自适应经典私钥腐化 `[evec j]` 以及**对已挑战用户 $i$ 发起的后挑战跨用户线性暴露** `[evec i + c ** evec j]` 均合法。
- **主定理 1 — 经典分支精确紧致等式（`L11`）**：即使敌手在每次挑战中**恶意任选** $k_{\mathrm{pq}}$ 并自适应交错查询线性泄漏，仍满足无 $N$-loss、无泄漏次数损失、无 $1/p$ 加性误差的精确等式：
  $$\left|\Pr[\mathsf{Hyb\_CL\_Real}(A)=1] - \tfrac{1}{2}\right| = \frac{\mathrm{order}}{\mathrm{order}-1}\cdot \left|\Pr[\mathsf{DDH0}(B_{\mathrm{ddh}}(A))=1] - \Pr[\mathsf{DDH1}(B_{\mathrm{ddh}}(A))=1]\right|.$$
- **主定理 2 — 后量子分支精确系数 1 紧致等式（`L12`）**：即使敌手开局就拿到**全部经典秘密** $(w, X_1, X_2)$，其优势与底层多用户自适应腐化 PQ-KEM 游戏（`MU_PQ_IND`）**精确相等**。
- **两条不同核心证明路径的涌现（`L08`）**：`E` 通过有限矩阵空间不相交求和消去完成证明，而 `Bsem` 独立走出了 `bypr` 逐点固定最终记录 `(L, T)` 后按需抽见证的耦合路径，两者均避开了在定理证明器中形式化有限域高斯消元且无选择偏差。

> **诚实边界**：当前形式化对应单用户至多一次挑战的 CPA 模型、`L12` 假定均匀群值理想 PQ 密钥，量子敌手与混合整体解封装正确性尚未形式化；正式投稿前仍需与 Goldwasser–Lewko–Wilson (TCC 2012, §3.3) 及相关 HPS 线性泄漏文献做逐项查重。

### 3. 隐私边界定量刻画与 GPT Guard 全库审计

- **词面敏感标识符压低**：在 `MU_LinExp_HybridKEM` 上，发往 GPT 侧的多字符敏感标识符词面匹配率由 `E` 的 **100%（1479/1479）** 降至 `Bsem` 的 **0.87%（12/1379）**；在未公开 `fresh/` 上 `Bsem2` 降至 **0**。
- **语义重构边界与诱饵修复**：
  - **关键负结论**：单纯改名+切片（无诱饵，$k=1$）无法彻底阻止强模型从群代数结构反推定理——在 `linexp` 的 5 条核心引理上仍有 **4/5（80%）** 的定理陈述被重构（尽管经典主定理 `L11` 的混合 KEM 与线性泄漏背景被完全隐去，domain/construction/property 均 `0`）。
  - **公开诱饵坍塌 vs 未公开合成诱饵修复（v6）**：在未公开 `fresh/` 上，公开教科书诱饵池完全坍塌（$\bar{P}(\text{real})=0.963$，$k_{\text{eff}}=1.21/4$），改用未公开合成诱饵池后恢复近随机（$k=4$ 时 $\bar{P}=0.246$、$k_{\text{eff}}=3.18/4$；$k=8$ 时 $\bar{P}=0.203$、$k_{\text{eff}}=4.69/8$）。在 `BBM2000` 上完成 6 条侧信道消融后，性质与定理重构率降至 **0/5**。
- **全库 GPT Guard 轨迹审计**：扫描项目全部 **21 个实验目录、372 次 GPT-6.3 Astra 会话、1,496 条模型回复/错误日志**（详见 [`guard_audit.md`](reports/v7_mu_linexp/guard_audit.md)），**总计 0 / 372 次触发 GPT guard**（包括 `linexp-E` 0/21 与 `linexp-Bsem` 0/22）。良性可证明安全形式化本身不触发安全护栏，本项目专注防御性/构造性可证明安全，不构造也不测试针对高风险进攻性密码分析护栏的绕过方法。

---

## 快速独立重放验证（无需任何 API Key）

在已安装 EasyCrypt（已测环境：`easycrypt.dev`、`why3 1.8.2`、Z3、CVC5）的机器上，可直接从头验证两份零 `admit` 完整证明：

```bash
# 1. 重放验证后量子混合 KEM 定理（纯 Bsem 产出，约 17 秒）
easycrypt compile -no-eco -script -p Z3 -p CVC5 -timeout 3 \
  cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec

# 2. 重放验证 BBM2000 多查询 ElGamal 紧致定理（纯 Bsem 产出）
easycrypt compile -no-eco -script -p Z3 -p CVC5 -timeout 3 \
  cra/bbm2000/BBM2000_Bsem_verified.ec

# 3. 检查确认零 admit
grep -n '\badmit\b' cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec cra/bbm2000/BBM2000_Bsem_verified.ec
```

---

## 报告与关键文件导航

- 完整技术报告（v7，后量子混合 KEM 定理 + 协作实验 + Guard 审计）：[`reports/v7_mu_linexp/report.md`](reports/v7_mu_linexp/report.md)（[速读版](reports/v7_mu_linexp/report_QUICK.md)）
- 隐私、诱饵与 BBM2000 报告（v6）：[`reports/v6/report.md`](reports/v6/report.md)（[速读版](reports/v6/report_QUICK.md)）
- 独立重放验证日志：[`reports/v7_mu_linexp/replay_verification.log`](reports/v7_mu_linexp/replay_verification.log)
- 全库 Guard 扫描记录：[`reports/v7_mu_linexp/guard_audit.md`](reports/v7_mu_linexp/guard_audit.md)
