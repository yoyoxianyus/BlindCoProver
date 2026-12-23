# BlindCoProver

**Privacy-Aware Collaborative Formal Cryptography Proving: Orchestrated by DeepSeek, Sanitized Subgoal Outsourcing to GPT-6.3 Astra, and Mechanically Verified Locally in EasyCrypt**

[中文版 README](README_ZH.md) | [v7 Full Report (Hybrid Classical+PQ KEM)](reports/v7_mu_linexp/report.md) | [v6 Report (Decoys, Side Channels & BBM2000)](reports/v6/report.md)

---

## Core Idea

Given export/policy scrutiny around cryptographic research and the confidentiality of unpublished theorems, we build a collaborative formal-proof agent (`BlindCoProver`, internally `cra`):

1. **Global Orchestration (`DeepSeek V4 Flash`)**: Plans the proof structure, queries the local EasyCrypt prover, and resolves routine steps without leaking the full theorem to external frontier models.
2. **Minimal-Slice + Semantic-Sanitized Outsourcing (`GPT-6.3 Astra`)**: When encountering hard subgoals (`byequiv`, `upto-bad`, `PROM`, measure decompositions), the orchestrator extracts only the **minimal context slice**, strips project/cryptographic identifiers via semantic anonymization (`Bsem` / `Bsem2`), and delegates isolated subgoals in fresh sessions.
3. **Strict Local Machine Verification (`EasyCrypt`)**: Every proof script returned by the external worker is re-mapped and strictly verified locally by EasyCrypt + Z3/CVC5 with zero `admit`s and zero untrusted axioms.

---

## Highlights & Key Results

### 1. Significant Capability Gains over Standalone DeepSeek

| Benchmark Suite | `A` (DeepSeek Only) | `Bsem` / `Bsem2` (Collaborative Agent) | `E` (Plaintext GPT-6.3 Astra) | Verified Zero-`admit` Artifact |
|---|---:|---:|---:|---|
| **Main Benchmark (40 EasyCrypt tasks)** | 18 / 40 (45.0%) | **38 / 40 (95.0%)** | 40 / 40 (100%) | — |
| **Hard Benchmark (30 EasyCrypt tasks)** | 4 / 30 (13.3%) | **25 / 30 (83.3%)** | 30 / 30 (100%) | — |
| **Unpublished Fresh Suite (10 tasks)** | 2 / 10 (20.0%) | **10 / 10 (100%)** | 10 / 10 (100%) | `cra/fresh/` |
| **BBM2000 Tight Multi-Challenge ElGamal** | 1 / 9 (11.1%) | **8 / 8 chain** (`5/5` sliced) | 9 / 9 (100%) | [`BBM2000_Bsem_verified.ec`](cra/bbm2000/BBM2000_Bsem_verified.ec) (344 lines, 0 `admit`) |
| **Novel Hybrid Classical+PQ KEM (`MU_LinExp_HybridKEM`)** | 3 / 21 (14.3%) | **21 / 21 (100%)**\* | 20 / 21 (95.2%)\* | [`MU_LinExp_HybridKEM_Bsem_verified.ec`](cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec) (1,550 lines, 0 `admit`, **17.05 s** replay) |

*\*Methodological note: On `MU_LinExp_HybridKEM`, the 21-obligation records accumulated across iterative skeleton refinement differ in historical prefixes on 13/21 obligations and check budgets (`Bsem`: 174 total checks vs `E`: 130), so we do not claim `Bsem` outperforms `E` under a strictly frozen single-budget comparison. The key verified outcome is that `Bsem` bridges standalone DeepSeek (`3/21`, unable to assemble a proof) to a **complete, byte-for-byte reproducible, zero-`admit` 1,550-line machine-checked proof** (independent replay log in [`replay_verification.log`](reports/v7_mu_linexp/replay_verification.log)).*

### 2. Machine-Verified Post-Quantum Hybrid KEM Theorem (`MU_LinExp_HybridKEM`)

We formally specify and machine-verify (zero `admit`, zero extra non-termination axioms) a **tight multi-user hybrid classical (Okamoto-HPS) + post-quantum KEM combiner under adaptive cross-user linear key exposure**:

- **Construction**: Constant classical key/ciphertext overhead per user ($\mathrm{pk}_i = g^{X_1[i]} h^{X_2[i]}$, $c_{\mathrm{cl}} = (g^y, h^y)$) combined multiplicatively with any group-valued `PQ_KEM` ($K_{\mathrm{hyb}} = K_{\mathrm{cl}} \cdot K_{\mathrm{pq}}$), with **no additional ROM or PRF in the combiner**.
- **Post-Challenge Cross-User Linear Exposure (`L02`)**: Formalized via a translation-witness predicate (`valid_witness`), proving admissibility of both standard adaptive classical corruption (`[evec j]`) and **post-challenge cross-user linear exposure** (`[evec i + c ** evec j]` after challenging user $i$).
- **Main Theorem 1 — Exact Classical Tightness (`L11`)**: Even with **adversarially chosen** $k_{\mathrm{pq}}$ per challenge, zero $N$-loss, zero leakage-count loss, and zero additive $1/p$ error:
  $$\left|\Pr[\mathsf{Hyb\_CL\_Real}(A)=1] - \tfrac{1}{2}\right| = \frac{\mathrm{order}}{\mathrm{order}-1}\cdot \left|\Pr[\mathsf{DDH0}(B_{\mathrm{ddh}}(A))=1] - \Pr[\mathsf{DDH1}(B_{\mathrm{ddh}}(A))=1]\right|.$$
- **Main Theorem 2 — Exact Factor-1 PQ Branch (`L12`)**: Even when **all classical secrets $(w, X_1, X_2)$ are exposed upfront**, exact factor-1 tight equality to multi-user adaptive-corruption PQ-KEM security (`MU_PQ_IND`).
- **Two Distinct Machine-Verified Proof Strategies on `L08`**: Interestingly, `E` proved `L08` via finite-matrix partition summation (`Pr[mu_disjoint]`), while `Bsem` independently discovered a pointwise `bypr` transcript-fixing witness coupling—both avoiding formalized Gaussian elimination and selection bias.

> **Honest Scope**: This formalization covers single-challenge-per-user IND-CPA / RoR-CPA with group-valued uniform PQ ideal keys; quantum adversaries and full hybrid decapsulation correctness are not yet formalized. Before publication priority claims, a detailed manual comparison against Goldwasser–Lewko–Wilson (TCC 2012, §3.3) and related HPS leakage-resilience literature is required.

### 3. Quantitative Privacy Boundary & GPT Guard Audit

- **Lexical Sanitization**: On `MU_LinExp_HybridKEM`, multi-character sensitive identifier matching sent to GPT drops from **100% (`1479/1479`)** in `E` to **0.87% (`12/1379`)** in `Bsem` (and `0` on `fresh/` under `Bsem2`).
- **Semantic Reconstruction Boundary (Honest Negative Result + Decoy Mitigation)**:
  - Renaming alone (`k=1`, no decoys) is **not** sufficient for full semantic confidentiality: on 5 selected core `linexp` lemmas without decoys, GPT still reconstructed **4/5 (80%)** theorem statements (though `L11` hid the hybrid KEM and linear-exposure context completely, scoring `0/0/0` on domain/construction/property).
  - In `v6`, we discovered **public textbook decoy collapse** ($\bar{P}(\text{real}) = 0.963$, $k_{\text{eff}} = 1.21/4$ on unpublished `fresh/`) and fixed it with **unpublished synthetic decoys** ($\bar{P}(\text{real}) = 0.246$, $k_{\text{eff}} = 3.18/4$ at $k=4$; $\bar{P} = 0.203$, $k_{\text{eff}} = 4.69/8$ at $k=8$), plus a 6-side-channel ablation on `BBM2000` cutting property/statement reconstruction to **0/5**.
- **GPT Guard Audit Across All Traces**: Auditing all **372 GPT-6.3 Astra sessions (1,496 messages)** across 21 experiment directories shows **0 / 372 guard refusals** (including `0/21` in `linexp-E` and `0/22` in `linexp-Bsem`; see [`guard_audit.md`](reports/v7_mu_linexp/guard_audit.md)). Benign provable-security formalizations do not trigger model guardrails in either plaintext or sanitized mode; this project strictly targets defensive/constructive provable security and does not implement or test guardrail evasion.

---

## Repository Structure

```text
BlindCoProver/
├── README.md                                  # English overview (this file)
├── README_ZH.md                               # 中文项目说明
├── cra/
│   ├── collab.py                              # Orchestrator (DeepSeek) + protocol runner (A / Bsem / Bsem2 / E)
│   ├── worker.py                              # Sanitized worker + Anon / Sem / Sem2 renamers
│   ├── checker.py                             # Sandboxed local EasyCrypt verifier
│   ├── decoy_v3.py                            # Synthetic decoy mixing & side-channel scrubbing
│   ├── audit6.py                              # Mechanical lexical leakage audit
│   ├── intent.py                              # Semantic intent-inference attack & judge
│   ├── mu_linexp/
│   │   ├── MU_LinExp_HybridKEM.ec             # Novel Hybrid KEM theorem specification
│   │   ├── MU_LinExp_HybridKEM_Bsem_verified.ec  # Pure-Bsem 0-admit verified proof (1,550 lines)
│   │   └── MU_LinExp_HybridKEM_E_verified.ec     # Plaintext-E 0-admit verified proof (1,448 lines)
│   ├── bbm2000/
│   │   ├── BBM2000.ec                         # Tight multi-challenge ElGamal specification
│   │   └── BBM2000_Bsem_verified.ec           # Pure-Bsem 0-admit verified proof (344 lines)
│   ├── fresh/                                 # 10 unpublished EasyCrypt cryptographic lemmas
│   └── synth_decoys/                          # Unpublished synthetic decoy pool
├── reports/
│   ├── v6/                                    # Unpublished suite, decoy collapse/repair, BBM2000 side channels
│   └── v7_mu_linexp/                          # Hybrid KEM theorem report, replay log, guard audit
├── results/v4/                                # Compact JSON summaries (privacy, decoy, intent audits)
├── scripts/                                   # Bootstrap & local setup scripts
└── tests/                                     # Unit tests
```

---

## Quick Verification (No API Key Required)

If you have EasyCrypt (tested with `easycrypt.dev`, `why3 1.8.2`, Z3, CVC5) installed, you can independently replay-verify both complete zero-`admit` theorems from scratch:

```bash
# 1. Verify the novel Hybrid Classical+PQ KEM theorem (pure-Bsem proof, ~17s)
easycrypt compile -no-eco -script -p Z3 -p CVC5 -timeout 3 \
  cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec

# 2. Verify BBM2000 tight multi-challenge ElGamal (pure-Bsem proof)
easycrypt compile -no-eco -script -p Z3 -p CVC5 -timeout 3 \
  cra/bbm2000/BBM2000_Bsem_verified.ec

# 3. Confirm zero admits
grep -n '\badmit\b' cra/mu_linexp/MU_LinExp_HybridKEM_Bsem_verified.ec cra/bbm2000/BBM2000_Bsem_verified.ec
```

### Running Collaborative Experiments

```bash
export DEEPSEEK_API_KEY="your-deepseek-key"
# Orchestrator (DeepSeek API) + sanitized worker (Codex CLI / GPT-6.3 Astra) + local EasyCrypt checker
python -m cra.collab Bsem --fresh -j 4
python -m cra.collab Bsem --linexp -j 4
```

*Note on Trust Boundary: In the current implementation, `DeepSeek` is called via its API (`api.deepseek.com`) and serves as the trusted orchestrator; `EasyCrypt` runs strictly locally; only minimal, semantically sanitized subgoals are sent to the external `GPT-6.3 Astra` worker.*
