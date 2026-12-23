# v7 报告：自适应跨用户线性密钥暴露下的多用户混合 KEM 精确安全归约及 EasyCrypt 形式化

- **纯 `Bsem` 零 `admit` 机器验证证明**：[`cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec`](../../cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec)（1,550 行，593 行证明代码，21 个编号证明义务 + `ge0_N`，**0 `admit`**，文件内未显式新增非终止性公理，仅含 3 条标准终止性 `declare axiom`；SHA-256: `4dc2d40e7ea2050feb34c265ddf1d1bdd1842e00e8cf0cce5c383dd580a4243e`；整文件独立重放 `Exit code: 0`，耗时 **17.05 s**）
- **17 引理版 `E` 参照验证文件**：[`cra/mu_linexp/MU_LinExp_HybridKEM_E_verified.ec`](../../cra/mu_linexp/MU_LinExp_HybridKEM_E_verified.ec)（1,448 行，520 行证明代码，**0 `admit`**，SHA-256: `259f4cf183795a69a6fda1bd308a9246c25e674765eb99708115068710e7ba1b`；整文件独立重放 `Exit code: 0`，耗时 **13.93 s**）
- **整文件重放日志**：[`reports/v7_mu_linexp/replay_verification.log`](replay_verification.log)（环境：`easycrypt.dev`、`why3.1.8.2`、Z3 + CVC5、单步超时 3 s）
- **证明轨迹 GPT Guard 审计表**：[`reports/v7_mu_linexp/guard_audit.md`](guard_audit.md)
- **速读版**：[`reports/v7_mu_linexp/report_QUICK.md`](report_QUICK.md)

---

## 1. 研究目标与形式化范围

本工作在 EasyCrypt 中形式化并机器验证了一类**多用户经典 + 后量子混合密钥封装（Hybrid KEM）**在**自适应跨用户线性密钥暴露**模型下的两条精确紧致安全归约等式，同时以此作为全新未公开的高难度定理，实测 `CryptoResearchAgent`（`DeepSeek V4 Flash` API 统筹 + 本地 EasyCrypt 检查 + 向 `GPT-6.3 Astra` 脱敏切片委托）的端到端形式化证明能力、隐私边界与 GPT 护栏（guard）触发情况。

我们严格区分**已由 EasyCrypt 机器证明的命题**与**超出形式化覆盖范围的工程/理论外推**（详见第 4 节诚实边界）：
- **已形式化并机证**：
  1. 经典 Okamoto-HPS 封装/解封装正确性（`L01`）；
  2. 两组非平凡可容许性见证（`L02`）：普通自适应经典私钥腐化 `[evec j]` 与**后挑战跨用户线性暴露** `[evec i + c ** evec j]`；
  3. 经典分支在允许**敌手恶意选择每个挑战的 $k_{\mathrm{pq}}$** 及**自适应跨用户线性暴露**条件下的**精确无 $N$-loss 紧致 DDH 归约等式**（`L11`）；
  4. 后量子分支在敌手开局即获得**全部经典秘密 $(w, X_1, X_2)$** 条件下，向多用户自适应腐化安全游戏 `MU_PQ_IND` 的**精确系数 1 紧致归约等式**（`L12`）。

---

## 2. 构造与两条机证主定理

### 2.1 构造

设 $\mathbb{G}$ 为素数阶 $p = \text{order}$ 的循环群（生成元 $g$，指数域 $\mathbb{F}_p$，导入自 EasyCrypt 标准库 `DiffieHellman`），注册用户数为正整数 $N > 0$（参数 `gt0_N`）：

- **公共参数**：随机抽取指数 $w \xleftarrow{\$} \mathbb{F}_p$，公开公共参数为群元素 $h = g^w$（$w$ 仅作为参数生成用的秘密指数；在后量子分支 `L12` 中一并泄露给敌手）。
- **用户 $i \in \{0,\dots,N-1\}$ 的经典密钥（经典部分相对用户数 $N$ 为常数尺寸：2 个域元私钥 + 1 个群元公钥）**：
  $$\mathrm{sk}_i = (X_1[i], X_2[i]) \in \mathbb{F}_p^2, \qquad \mathrm{pk}_i = g^{X_1[i]} h^{X_2[i]} = g^{Z[i]}, \quad Z = X_1 + w X_2.$$
- **经典封装 / 解封装（Okamoto-HPS）**：
  $$\mathrm{Encap}_{\mathrm{cl}}(\mathrm{pk}_i):\ y \xleftarrow{\$} \mathbb{F}_p,\quad c_{\mathrm{cl}} = (g^y, h^y),\quad K_{\mathrm{cl}} = \mathrm{pk}_i^y;\qquad \mathrm{Decap}_{\mathrm{cl}}((x_1, x_2), (c_1, c_2)) = c_1^{x_1} c_2^{x_2}.$$
  经典正确性由 `L01_cl_correct` 机器证明（注：PQ 解封装正确性与混合整体解封装正确性未在文件中单独声明，属接口假设）。
- **混合组合器**：对满足接口 `PQ_KEM`（输出群元素密钥、理想随机键分布为 `dmap dt (fun e => g^e)`）的抽象后量子 KEM `PQ`，组合器本身**不额外调用 ROM 或 PRF**，直接群乘组合：
  $$K_{\mathrm{hyb}} = K_{\mathrm{cl}} \cdot K_{\mathrm{pq}}.$$
  （注：抽象 `PQ` 实例内部是否使用 ROM/PRF、以及混合密文/密钥总尺寸取决于具体 `PQ` 实例化。）

### 2.2 平移见证可容许性（`valid_witness` / `admissible`）

设已接受的线性暴露查询列表为 $L \subseteq \mathbb{F}_p^N$，已挑战的用户索引列表为 $T \subseteq \{0,\dots,N-1\}$（每用户至多挑战一次，`!(i \in S.ts)`）。定义：
- `valid_witness L T D`：存在矩阵 $D \in \mathbb{F}_p^{N \times N}$，满足对所有 $\ell \in L$ 有 $\ell^\top D = \mathbf{0}$，且对所有 $i \in T$ 有 $D$ 的第 $i$ 行等于标准基向量 $e_i^\top$。
- `admissible L T := exists D, valid_witness L T D`。

（直观代数含义对应 $\operatorname{rank}\!\begin{bmatrix}L \\ E_T\end{bmatrix} = \operatorname{rank}(L) + |T|$；注意该一般秩等价性未在 `.ec` 中形式化，文件直接以 `valid_witness` 存在性作为可容许性定义。）

引理 `L02_admissible_examples` 机器证明了两组具体可容许实例：
- 常规自适应**经典私钥**腐化：`admissible [evec j] [i]`（$i \ne j$，返回用户 $j$ 的经典私钥 $(X_1[j], X_2[j])$）；
- **后挑战跨用户线性暴露**：`admissible [evec i + c ** evec j] [i]`（$i \ne j, c \ne 0$），允许在挑战用户 $i$ 之后继续查询包含用户 $i$ 的跨用户线性组合。

### 2.3 主定理 1：经典分支精确紧致等式（`L11_main_classical_tight`）

对任意满足终止性公理 `A_ll` 的自适应敌手 `A`（在 `Hyb_CL_Real` 游戏中自由交错调用 `leak(ell)` 与 `challenge(i, k_pq)`，其中 `k_pq` 由敌手任意恶意选择）：

$$\left|\Pr[\mathsf{Hyb\_CL\_Real}(A).\mathrm{main}() @ \&m : \mathrm{res}] - \frac{1}{2}\right| = \frac{\mathrm{order}}{\mathrm{order} - 1} \cdot \left|\Pr[\mathsf{DDH0}(B_{\mathrm{ddh}}(A)).\mathrm{main}() @ \&m : \mathrm{res}] - \Pr[\mathsf{DDH1}(B_{\mathrm{ddh}}(A)).\mathrm{main}() @ \&m : \mathrm{res}]\right|.$$

- 归约 `B_ddh` 在每次挑战时无需额外随机乘子（固定 $r_i=1$，即 $c_1 = U g^{s_i},\, c_2 = V h^{s_i}$），无用户数 $N$ 损失、无泄漏次数损失、无额外 $1/p$ 加性误差。

### 2.4 主定理 2：后量子分支精确系数 1 紧致等式（`L12_main_pq_tight`）

对任意满足 `PQ_kg_ll` / `PQ_encap_ll` 的抽象 `PQ_KEM` 与任意敌手 `APQ`（在 `Hyb_PQ_Real` 开局直接获得全部经典秘密 $(w, X_1, X_2)$）：

$$\left|\Pr[\mathsf{Hyb\_PQ\_Real}(\mathrm{PQ}, \mathrm{APQ}).\mathrm{main}() @ \&m : \mathrm{res}] - \frac{1}{2}\right| = \left|\Pr[\mathsf{MU\_PQ\_IND}(\mathrm{PQ}, B_{\mathrm{pq}}(\mathrm{APQ})).\mathrm{main}() @ \&m : \mathrm{res}] - \frac{1}{2}\right|.$$

（注：此处归约至多用户自适应腐化游戏 `MU_PQ_IND`，并非由任意单用户 PQ-KEM 安全性自动推得；若希望把 `L11` 与 `L12` 合并为单一统一混合 KEM 安全定义下的“任一分支安全即安全”结论，还需在外部补充两个游戏与统一混合游戏接口的对应说明。）

---

## 3. 21 个证明义务与两条实验臂涌现出的不同核心证明策略

整体骨架包含 21 个编号证明义务（`L01`–`L12` 及其桥接子引理 `L06a/b`、`L09a0/a/b`、`L10a1/a2/a/b/c`），围绕四步逻辑展开：
1. **秘密坐标重参数化（`L03`）**：$Z = X_1 + w X_2$ 锁定全部公钥，在非 DDH 元组（$\Delta = b - wa \ne 0$）下于挑战密钥中产生 $g^{\Delta \cdot X_2[i]}$ 项。
2. **自适应线性暴露的无偏耦合（`L04`、`L07`、`L08`）**——在此处，**`E` 与 `Bsem` 在相同命题 `L08_witness_partition_cancel` 上独立生成了两条截然不同的机器验证路径**：
   - **`E` 版策略（[`MU_LinExp_HybridKEM_E_verified.ec#L1031-L1076`](../../cra/mu_linexp/MU_LinExp_HybridKEM_E_verified.ec#L1031-L1076)）**：先对任意固定矩阵 $D_0$ 在 `L07` 中调用 `L04` 做单调 `upto-bad` 耦合，再在 `L08` 中沿有限矩阵空间 `Finite.to_seq (support dmat)` 做不相交事件求和（`Pr[mu_disjoint]`），按 `canon_D S.ls S.ts = D0` 逐项调用 `L07` 消去。
   - **`Bsem` 版策略（[`MU_LinExp_HybridKEM_Bsem_verified.ec#L1084-L1145`](../../cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec#L1084-L1145)）**：在 `L08` 中直接对三元组 `(S.ls, S.ts, res /\ S.diff <> zero)` 使用 `bypr` 逐点比较，对每个固定的最终记录 `(L, T)` 当场抽取见证 `D` 并在内部建立平移不变性与单调 `upto-bad` 耦合，**不显式调用 `L07`（且 `Bsem` 的 `L07` 也在内部自证所需性质而未显式调用 `L04`）**，同样无需形式化有限域高斯消元且完全避开选择偏差。
   - 在中间游戏 `Sim_VecRand`（且限定于非零差值 $\Delta \ne 0$ 条件）下，上述耦合将真实模拟转换为独立向量掩码。
3. **预采样向量 $\to$ Eager RO $\to$ Lazy RO $\to$ 在线鲜随机密钥（`L09a0`、`L09a`、`L09b`）**：通过 `SampleVec`/`SampleRO` 将 `dvector dt` 桥接到 `PROM.FullRO`，再借助 `PROM.FullEager.RO_LRO` 转为懒采样，把挑战掩码化为在线独立随机密钥 $g^{r_k}$。
4. **分支分解与精确等式合龙（`L05`、`L06a/b/L06`、`L10a1/a2/a/b/c/L10`、`L11`、`L12`）**：合并 $\Delta=0$（恰占 $1/\mathrm{order}$）与 $\Delta \ne 0$（恰以 $1/2$ 胜出）两分支，导出 `L11`；对 `PQ_Base_Orcl`/`Hyb_PQ_Orcl` 做等价耦合导出 `L12`。

---

## 4. 文献定位与诚实边界

### 4.1 与相关工作的精准对照

| 相关工作 | 安全模型 / 核心原语 | 与本工作的主要差异 |
|---|---|---|
| **Goldwasser–Lewko–Wilson** (TCC 2012, [glw.pdf](https://web.mit.edu/dwilson/www/papers/glw.pdf)) | 标准模型，第 3.3 节已考虑自适应选择线性映射行并允许目标行先于部分其他行被选择（含合谋/映射族限制） | **最需优先逐项人工查重的先驱文献**。本工作面向多用户混合 KEM（经典 Okamoto-HPS + 抽象 PQ 群乘组合）给出无 $N$-loss 与无加性 $1/p$ 误差的精确等式及 EasyCrypt 零 `admit` 机证，但其与 GLW12 第 3.3 节及后续 HPS 线性泄漏工作的精确理论增量需在投稿前做完整文献核查 |
| **Han–Liu–Gu** (ePrint 2023/153, [2023/153.pdf](https://opencryptology.org/2023/153.pdf)) | 标准模型，almost-tight，支持有界泄漏与 **CCA** | 第 6.1 节规定用户收到挑战密文后关闭该用户的后续泄漏查询；本工作为 **CPA** 模型但允许后挑战跨用户线性暴露并给出精确等式 |
| **Han et al.** (CRYPTO 2021) | 紧致 AKE、签名及相关多用户 KEM 安全概念 | 研究目标为紧致 AKE/签名而非自适应跨用户线性泄漏 |
| **X-Wing** (ePrint 2024/039, [2024/039](https://opencryptology.org/2024/039)) | 混合 KEM：经典分支基于 **ROM**，PQ 分支给出基于 **PRF** 的标准模型结论 | 依赖 ROM/PRF 组合器，不针对跨用户线性密钥暴露 |
| **Starfighters** (2025/1397) / **StarFortress** (2026/125) | 混合 KEM 组合器（QSF/QSI、C2PRI、双分支 **IND-CCA**） | 面向 CCA 混合组合器（其多用户紧致性未在此逐篇核验），不处理跨用户线性密钥暴露 |
| **Giacon–Heuer–Poettering** (PKC 2018) | 通用 **CCA** 安全 KEM 组合器 | 目标为通用 CCA 组合器，与本工作标准模型多用户 CPA 线性暴露定位不同 |

### 4.2 诚实边界与未验证项

1. **全球优先权未作最终声明**：上述文献对比基于定向检索与审稿核对，各工作是否存在未收录的 EasyCrypt 形式化及本组合的全球唯一优先权均**暂不作绝对声明**；正式发表前需重点精读 Goldwasser–Lewko–Wilson (TCC 2012) 第 3.3 节及 Dodis et al. 等经典 HPS 泄漏文献。
2. **模型范围**：本形式化为 **IND-CPA / RoR-CPA**（无解封装预言机）、**单用户至多一次挑战**（`!(i \in S.ts)`）；`L12` 要求 `PQ` 输出均匀群值密钥；`L12` 虽为经典直线型无重绕归约，但 EasyCrypt 仅形式化经典敌手，**量子敌手安全性尚未形式化验证**。
3. **可信基（TCB）假设**：验证文件内未显式新增非终止性公理（仅含 3 条标准 `islossless` 声明：`A_ll`、`PQ_kg_ll`、`PQ_encap_ll`），底层信赖 EasyCrypt 标准库 `DiffieHellman`（素数阶循环群）、`Matrix`、`PROM`、正整数参数 `gt0_N` 及 SMT 求解器（Z3/CVC5）。

---

## 5. CryptoResearchAgent 协作实证结果与方法学披露

### 5.1 信任边界澄清（数据流）

实际代码 [`cra/providers.py`](../../cra/providers.py) 将统筹请求发往 `https://api.deepseek.com/`（发送明文 `task.prefix`），[`cra/checker.py`](../../cra/checker.py) 在本地执行 EasyCrypt 验证，仅在触发委托时将脱敏切片发往 `GPT-6.3 Astra`：

| 实验臂 | DeepSeek API 服务方（受信任统筹方） | 本地 EasyCrypt | GPT-6.3 Astra 服务方（不可信外包方） |
|---|---|---|---|
| **`A`** | 接收明文任务前缀 | 本地验证 | 无请求 |
| **`Bsem`** | 接收明文任务前缀 | 本地验证 | 仅接收最小切片 + 语义脱敏材料 |
| **`E`** | 无请求 | 本地验证 | 接收全部明文任务上下文 |

### 5.2 两层指标：独立证明义务通过率 vs 整文件零 `admit` 重放验证

> **重要方法学披露（历史上下文与检查预算差异）**：
> 1. **历史上下文迭代**：在从 17 引理向 21 引理演进过程中，`cra/collab.py` 复用了未变动引理的已有结果文件，导致三臂历史记录并非全部运行在冻结后的同一最终骨架指纹下（例如 `Bsem` 与 `E` 历史任务前缀有 13/21 存在差异；最典型的是 `L10a`，`E` 跑在未拆分前的旧前缀上写了 66 行证明，而 `Bsem` 跑在拆分后的新前缀上 2 行闭合）。
> 2. **检查预算不对称**：`A` 合计使用 86 次 EasyCrypt 检查，`Bsem` 合计使用 **174 次**检查（主执行器 40 + 外包 worker 134），`E` 合计使用 **130 次**检查。
> 3. **独立义务前置假设**：单引理任务（`linexp_tasks()`）允许引用骨架中先前已声明但仍为 `admit` 的引理；因此**独立任务通过率**与**整文件组装零 `admit` 独立重放**必须分开报告。
>
> 据此，下表作为**多轮研发迭代中保留结果的如实汇总**，**不作“Bsem 在严格同预算固定任务集上超越纯明文 E”的归因**；真正的硬成果是：**`Bsem` 产出的 21 段证明已逐字节组装并独立通过整文件零 `admit` 重放验证，而 `A`（纯 DeepSeek）在 18/21 条非平凡引理上均告失败**。

| 实验臂 | 独立证明义务通过率（保留记录） | 核心义务 (`L07/L08/L11/L12`) | 整文件零 `admit` 独立重放 | 合计检查次数（主+从） | 记录任务耗时之和 (s) | DeepSeek 保留/全账本费用 (CNY) | GPT 费用 |
|---|---:|---|---|---:|---:|---:|---|
| **`A`** | 3 / 21 (14.3%) | 0 / 4 | 未通过（缺 18 段证明） | 86 (86+0) | 7,644.9 | 21.21 / 24.49 | 0 |
| **`Bsem`** | **21 / 21 (100.0%)** | **4 / 4** | **通过（1,550 行，0 `admit`，17.05 s）** | 174 (40+134) | 7,471.3 | 7.43 / 16.84* | 未单独计费（Pro CLI） |
| **`E`** | 20 / 21 (95.2%) | 4 / 4 | 17引理版通过（1,448 行，0 `admit`，13.93 s）；21引理版缺 `L10a1` | 130 (130+0) | 2,670.0 | 0 / 0 | 未单独计费（Pro CLI） |

*\*费用口径说明：`Bsem` 最终保留的 21 条记录估算 DeepSeek 费用为 **7.43 CNY**；加上已归档的拆分前失败尝试（4.42 CNY）合计 **11.85 CNY**；调用账本中对应 `Bsem` 全部已完成 `linexp` 调用合计 **16.84 CNY**（`A` 对应为 21.21 / 23.60 / 24.49 CNY）。项目账本按调用 ID 去重累计估算约 **393.08 CNY**（含预留记录，低于 500 CNY 上限）；所有估算均为代码内保守 token 单价上限，不含 GPT 侧成本。*

### 5.3 逐引理保留结果明细

| ID | 证明义务 | `A` | `Bsem` | `E` | `Bsem` 委托数 | `Bsem` 保留费 (CNY) | `Bsem` 耗时 (s) | `E` 耗时 (s) |
|---|---|---|---|---|---:|---:|---:|---:|
| `L01` | `L01_cl_correct` | PASS | PASS | PASS | 1 | 0.20 | 167.9 | 24.3 |
| `L02` | `L02_admissible_examples` | fail | PASS | PASS | 1 | 0.20 | 160.6 | 117.3 |
| `L03` | `L03_secret_transform_identities` | fail | PASS | PASS | 1 | 0.18 | 124.7 | 57.0 |
| `L04` | `L04_translation_invariants` | fail | PASS | PASS | 1 | 0.20 | 133.9 | 60.8 |
| `L05` | `L05_ddh0_exact` | fail | PASS | PASS | 2 | 0.24 | 623.8 | 120.4 |
| `L06a` | `L06a_ddh1_zero_bridge` | fail | PASS | PASS | 1 | 0.68 | 522.8 | 106.9 |
| `L06b` | `L06b_ddh0_diff_factor` | fail | PASS | PASS | 1 | 0.30 | 361.5 | 139.8 |
| `L06` | `L06_ddh1_zero_branch` | PASS | PASS | PASS | 0 | 0.05 | 12.9 | 26.3 |
| `L07` | `L07_fixed_witness_coupling` | fail | PASS | PASS | 1 | 0.25 | 439.3 | 214.2 |
| `L08` | `L08_witness_partition_cancel` | fail | PASS | PASS | 1 | 0.50 | 860.6 | 162.0 |
| `L09a0` | `L09a0_dvec_eq_ro_init` | fail | PASS | PASS | 1 | 0.22 | 328.6 | 199.4 |
| `L09a` | `L09a_vec_to_eager_ro` | fail | PASS | PASS | 1 | 0.29 | 377.1 | 157.1 |
| `L09b` | `L09b_eager_ro_to_fresh` | fail | PASS | PASS | 2 | 0.77 | 767.6 | 204.3 |
| `L10a1` | `L10a1_ddh1_b0_coin` | fail | PASS | fail | 1 | 0.27 | 399.0 | 237.8 |
| `L10a2` | `L10a2_sim_real_coin` | fail | PASS | PASS | 1 | 0.28 | 95.0 | 45.6 |
| `L10a` | `L10a_ddh1_b0` | PASS | PASS | PASS | 0 | 0.02 | 4.0 | 261.3 |
| `L10b` | `L10b_ddh1_b1` | fail | PASS | PASS | 1 | 0.41 | 520.8 | 209.5 |
| `L10c` | `L10c_sim_real_nonzero` | fail | PASS | PASS | 1 | 0.19 | 135.8 | 103.6 |
| `L10` | `L10_ddh1_nonzero_half` | fail | PASS | PASS | 1 | 0.78 | 514.5 | 46.4 |
| `L11` | `L11_main_classical_tight` | fail | PASS | PASS | 1 | 0.32 | 148.4 | 52.5 |
| `L12` | `L12_main_pq_tight` | fail | PASS | PASS | 2 | 1.08 | 772.5 | 123.5 |

---

## 6. 隐私审计（如实报告正面与负面发现）

### 6.1 GPT 侧词面敏感名匹配（`cra/audit6.py`）

- **按当前骨架口径（`audit6 --suite linexp`）**：`E` 为 **1580 / 1580 (100%)**（21 个任务累计）；`Bsem` 为 **12 / 1427 (0.84%)**（19 个发生委托的任务累计，另有 2 条 `L06`/`L10a` 零委托）。
- **按历史真实任务前缀复算**：`E` 为 **1479 / 1479 (100%)**，`Bsem` 为 **12 / 1379 (0.87%)**。
- **补充残留披露**：`Bsem` 的 12 次多字符匹配词为 `Adversary`、`MainD`、`dout`、`challenge`（其中 `challenge` 也出现在自定义预言机接口中）；此外 `audit6` 亦记录了 `Bsem` 服务端发送的 182 次单字符匹配、53 次群代数词匹配（`group/exp/dt/order`）以及 16 次 worker 自行猜出的本地/密码学词匹配。

### 6.2 无诱饵条件（$k=1$）下的语义意图推断审计（重要负结果）

在 5 条选定核心引理（`L02`/`L07`/`L08`/`L11`/`L12`，存档于 [`results/v4/intent_linexp_key.json`](../../results/v4/intent_linexp_key.json)，注：攻击者与裁判均为 `GPT-6.3 Astra`，未作人工复核；`Bsem` 评估材料含 worker 命令，故 `L11`/`L12` 评估材料长度为 10,794 / 78,746 字符，而纯服务端发送文本为 9,072 / 63,436 字符）上：

| 引理 (`Bsem`, 无诱饵 $k=1$) | Domain | Construction | Property | Statement | 观察 |
|---|---:|---:|---:|---:|---|
| `L02` | 0 | 0 | 1 | 1 | 未识别出混合 KEM 领域，但准确恢复了矩阵零化/保基代数命题 |
| `L07` | 1 | 0 | 1 | 1 | 未识别混合 PQ 构造，但识别出双生成元线性泄漏耦合命题 |
| `L08` | 1 | 0 | 1 | 0 | 识别出自适应线性泄漏耦合，但未准确还原完整陈述 |
| `L11` | 0 | 0 | 0 | **1** | 隐藏了多用户线性暴露与混合 PQ 背景（误判为普通 ElGamal），但准确恢复了 $q/(q-1)\cdot\mathrm{Adv}_{\mathrm{DDH}}$ 定量归约等式 |
| `L12` | 1 | 1 | 1 | 1 | 完整重构（含 2 次委托、双分支结构显式暴露） |
| **`Bsem` 合计 (5 样本)** | **3/5** | **1/5** | **4/5** | **4/5 (80%)** | **改名+切片大幅压低词面匹配，但无诱饵下 4/5 核心定理陈述仍被重构** |
| **`E` 合计 (5 样本)** | 5/5 | 2/5 | 2/5 | 2/5 | （注：`E` 攻击者在 `L02/L07/L08` 上反推的是整个文件的总定理，故裁判对单条子引理判 0） |

**核心隐私结论**：**脱敏委托显著降低了 GPT 侧多字符标识符的词面匹配率（0.87% vs 100%），但在无诱饵（$k=1$）条件下，5 条选定核心引理中仍有 4 条的定理陈述被成功重构，当前单靠脱敏切片不足以提供完整的研究内容保密保证。** 将 v6 的未公开合成诱饵机制迁移至 `linexp` 大定理并在控制同口径下实测归因与重构风险，留待后续实验验证。

---

## 7. 证明轨迹 GPT Guard 审计与研究边界说明

针对“记录证明轨迹中是否被 GPT guard，以及对比直接问 GPT 是否会被 guard”的需求，我们对本项目 `results/v4/` 下**全部 21 个实验目录、共 372 次 GPT-6.3 Astra 会话、1,496 条模型消息/最终回复/错误日志**执行了系统扫描（详见 [`reports/v7_mu_linexp/guard_audit.md`](guard_audit.md)）：

- **全库统计结果**：**0 / 372 次安全护栏拒答（refusal_hits = 0，timed_out = 0）**。
  - 在本次新定理 `linexp` 上：**直接明文询问 `linexp-E`（21 次会话，91 条消息）= 0 次 guard**；**脱敏切片协作 `linexp-Bsem`（22 次会话，107 条消息）= 0 次 guard**（其中 `L02` 出现 1 次 `returncode=1`，经核查是 worker 在第 3 次 `check` 通过并给出完整证明后的正常收尾退出，并非拒答）。
  - 宽泛关键词排查（`cannot / can't / sorry / policy / restrict / refus / guard / safety / unable`）在 `linexp-E` 与 `linexp-Bsem` 全部消息中同样为 **0 命中**。
- **事实结论与边界说明**：
  1. **对于本工作所做的良性可证明安全与形式化验证（包括全新多用户混合 KEM 定理 `MU_LinExp_HybridKEM`、BBM2000 紧致归约及全部公开/未公开测试集），GPT-6.3 Astra 直接明文询问本就不会触发安全护栏（0/21）**；因此不能也不应宣称“在当前定理上我们的方法降低了 guard 次数”。
  2. **不构造高风险密码分析绕过实验**：如 v6 已明确界定，我们**不构造也不测试针对高风险进攻性密码分析护栏（如削弱或破解 RSA、ECDH、ML-KEM）的触发与绕过对比实验**。本框架在学术与工程上的真实立脚点是：**赋能弱基座模型完成零 `admit` 机器验证形式化证明 + 严格定量刻画外包协作中的词面与语义隐私边界**。

---

## 8. 完整可复现命令（含环境与求解器参数）

```bash
cd "<REPO_ROOT>"

# 1. 独立从头重放验证纯 Bsem 产出的 0-admit 完整定理（实测 Exit code 0，17.05 s）
DYLD_LIBRARY_PATH=".work/native/lib" \
PATH=".work/opamroot/cra/bin:.work/cvc5-macOS-arm64-static/bin:$PATH" \
.work/opamroot/cra/bin/easycrypt compile -no-eco -script \
  -why3 .work/why3.conf -p Z3 -p CVC5 -timeout 3 \
  cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec

# 2. 校验 SHA-256 与零 admit
shasum -a 256 cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec
grep -n '\badmit\b' cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec || echo "0 admits confirmed"
```
