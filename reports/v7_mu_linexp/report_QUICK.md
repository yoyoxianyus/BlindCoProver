# v7 速读：自适应跨用户线性密钥暴露下的多用户混合 KEM 精确安全归约及 EasyCrypt 零 `admit` 机证

- 完整版（已按 GPT-6.3 Astra High 审稿意见修订）：[`reports/v7_mu_linexp/report.md`](report.md)
- 纯 `Bsem` 零 `admit` 完整机证代码（1,550 行，独立重放 17.05 s 通过）：[`cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec`](../../cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec)
- 整文件重放日志：[`reports/v7_mu_linexp/replay_verification.log`](replay_verification.log) ｜ Guard 审计表：[`reports/v7_mu_linexp/guard_audit.md`](guard_audit.md)

## 1. 形式化证明了什么定理？
在 EasyCrypt 中完成了一套多用户混合 KEM（经典 Okamoto-HPS 常数尺寸密钥 + 抽象群值 PQ-KEM 群乘组合，组合器本身不额外调用 ROM/PRF）的端到端零 `admit` 形式化证明：
1. **可容许后挑战跨用户线性暴露（`L02`）**：基于平移见证矩阵存在性（`valid_witness`），机证普通自适应经典私钥腐化 `[evec j]` 与**挑战用户 $i$ 之后的跨用户线性暴露** `[evec i + c ** evec j]` 均合法。
2. **经典分支精确紧致等式（`L11`）**：即使对手对每个挑战**恶意选定** $k_{\mathrm{pq}}$，仍有无 $N$-loss、无泄漏次数损失、无 $1/p$ 加性误差的精确等式
   $$|\Pr[\mathsf{Hyb\_CL\_Real}(A) = 1] - \tfrac{1}{2}| = \frac{\mathrm{order}}{\mathrm{order}-1} \cdot \mathrm{Adv}_{\mathrm{DDH}}(B_{\mathrm{ddh}}(A)).$$
3. **后量子分支精确系数 1 紧致等式（`L12`）**：即使开局暴露全部经典秘密 $(w, X_1, X_2)$，优势与多用户自适应腐化游戏 `MU_PQ_IND` **精确相等**。
4. **两条不同的无高斯消元证明策略**：在核心引理 `L08` 上，`E` 走了有限矩阵空间不相交求和消去路径，而 `Bsem` 独立走出了 `bypr` 逐点固定最终记录 `(L, T)` 后按需抽见证的耦合路径（均 0 `admit` 通过）。

## 2. 协作实验结果（诚实口径）
- **`A`（DeepSeek API 独立）**：保留 21 个独立义务通过 **3/21**（核心 0/4），无法组装完整证明；保留费 21.21 元（全账本 24.49 元）。
- **`Bsem`（DeepSeek API 统筹 + 本地验证 + GPT 脱敏委托）**：保留 21 个义务 **21/21 全通**，**逐字节组装并独立重放通过整文件 0 `admit` 验证（17.05 s）**；保留费 7.43 元（含拆分前探索全账本 16.84 元，不含 GPT 侧成本）。
- **`E`（纯明文 GPT-6.3 Astra）**：17 引理版 17/17 且整文件重放通过（13.93 s）；21 引理版保留记录 **20/21**（`L10a1` 达 10-check 上限）。
- **方法学说明**：三臂历史迭代中存在任务上下文变化（13/21 前缀不同）与检查预算差异（`Bsem` 共 174 次 vs `E` 130 次），故**不作“Bsem 超过纯明文 E”的归因**。

## 3. 隐私审计与 GPT Guard 扫描
- **词面敏感名（GPT 侧）**：多字符敏感词匹配率从 `E` 的 **100%（1479/1479 历史复算）** 压至 `Bsem` 的 **0.87%（12/1379）**。
- **语义推断（无诱饵 $k=1$，5 核心引理）**：重要负结果——尽管 `L11` 隐藏了混合 KEM 与线性泄漏背景（domain/construction/property 均 `0`），但 5 条核心引理中仍有 **4/5（80%）的定理陈述被重构**，单靠改名+切片不足以提供内容保密保证（需后续做诱饵对照）。
- **GPT Guard 轨迹审计**：全库 **372 次 GPT-6.3 Astra 会话（1,496 条消息）= 0 次 guard 拒答**；在 `linexp` 上**直接明文 `E`（0/21）与 `Bsem`（0/22）均未触发 guard**。良性可证明安全形式化本就不受限，且我们不构造高风险进攻性密码分析的 guard 绕过对比实验。

## 4. 诚实边界
- 正式发表前需重点与 **Goldwasser–Lewko–Wilson (TCC 2012, §3.3)** 及经典 HPS 泄漏文献逐项查重，暂不宣称全球唯一优先权；
- 当前为单用户至多一次挑战的 CPA 模型、`L12` 依赖群值均匀 PQ 密钥及多用户 `MU_PQ_IND` 游戏，量子敌手归约与混合整体解封装正确性尚未形式化。
