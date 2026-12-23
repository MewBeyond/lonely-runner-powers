# Good Times for Lonely Runners with Sparse Multiples and Separated Valuations

[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-blue.svg)](lean/README.md)
[![Paper PDF](https://img.shields.io/badge/Paper-40%20pages%20A4-brightgreen.svg)](paper/main.pdf)
[![Status](https://img.shields.io/badge/Theorems%201%E2%80%932-100%25%20Unconditional-blueviolet.svg)](lean/Conventions.lean)
[![Conditional](https://img.shields.io/badge/Theorems%203%E2%80%934-Pinned%20P%20%2F%20P%2BO-orange.svg)](AUDIT.md)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

[Paper (PDF)](paper/main.pdf) · [Paper Overview](paper/README.md) · [LaTeX Source](paper/main.tex) · [Lean 4 Verification](lean/README.md) · [Public Lean Statements](lean/Conventions.lean) · [Verification Audit](AUDIT.md) · [Verification Log](lean/verify.log) · [Third-Party Notices](THIRD_PARTY_NOTICES.md)

---

## 简介 / Overview

本仓库研究孤独跑者猜想（Lonely Runner Conjecture）及其修正谱（Amended Spectrum）在**无限维渐近、稀疏倍数族与高次幂/分离赋值速度**下的好时间测度下界，包含**两条 100% 无条件定理**与**两条面向任意实初相（Shifted LRC）的条件定理**：
- **无条件（零外部猜想）**：对任意避免线性等差高密度子列的速度族（涵盖全部 $`G_2`$ 速度集与**全部互异平方速度**）及固定分母初相，证明在 $`\mu|V_k|/k \le 1.508`$ 内严格好时间比例下极限 $`\ge 10^{-10}`$，特别推出充分大 $`k`$ 时 $`k\,\mathrm{ML} > 0.754`$（无条件突破 $`3/4`$，并附单点反例说明有界宽度前提不可或缺）；对**一切 $`k \ge 2`$** 的任意互异正整数速度，证明显式区间测度下界 $`P(x) > x^2(1/4000000 - (x-1)/2)`$（$`1 \le x \le 2`$），从而 $`P(1) > 1/4000000`$ 且 $`2k\,\mathrm{ML} > 1 + 5\cdot 10^{-7}`$。
- **条件于精确钉死的外部比较输入**：对任意**实数初相** $`c \in \mathbb{R}^V`$，在严格半径 $`13/(12k) > 1/k > 1/(k+1)`$ 处证明好时间比例 $`> 1/1000`$——**定理 3** 仅假设有理情形的 `P`（覆盖全部 $`G_3`$ 与**全部互异立方速度**，$`k \ge 2^{2^{26(18+15\cdot 2^{36})}}`$，无需非有理旗标或 `P Theorem 3.3`）；**定理 4** 仅假设 `P` 与 `O`（覆盖全部 $`G_4`$ 与**全部 $`h \ge 4`$ 次幂速度**，$`k \ge 2^{500000}`$）。零初相下两者同时确立完整孤独跑者猜想与修正谱高支，且无需任何小维归纳或有限算力证书。

This repository proves quantitative good-time lower bounds for the Lonely Runner Conjecture and the Amended Spectrum Conjecture across infinite-dimension speed families with sparse multiples or separated prime valuations. **Theorems 1 and 2 are 100% unconditional**: for progression-free speed families (including all $`G_2`$ sets and all sets of distinct squares) with fixed-denominator shifts, good times at radius $`\mu/(2k)`$ keep limit inferior $`\ge 10^{-10}`$ up to $`\mu|V_k|/k \le 1.508`$, giving $`k\,\mathrm{ML} > 0.754`$ unconditionally for all large $`k`$; and for **every** $`k \ge 2`$ at zero phase, $`2k\,\mathrm{ML} > 1 + 5\cdot 10^{-7}`$ with explicit measure $`P(1) > 1/4000000`$. **Theorems 3 and 4** establish full **arbitrary-real-phase (shifted)** good-time proportion $`> 1/1000`$ at radius $`13/(12k)`$ for explicit $`G_3`$ (all cubes, conditional only on rational `P`) and $`G_4`$ (all common powers $`h \ge 4`$, conditional only on `P` and `O`), establishing both the Lonely Runner Conjecture and the high alternative of the Amended Spectrum at zero phase with no induction on smaller dimensions. The repository contains a 40-page zero-warning A4 monograph and a standalone 384-file Lean 4.24.0 formalization verified at trust level zero (`--trust=0 -DwarningAsError=true`) with full kernel replay.

---

## 统一范围与假设边界 / Scope and Hypothesis Boundary

> Speeds are distinct positive integers. In $`G_h`$, unequal valuations at the same prime differ by at least $`h`$. A time is good if every shifted distance to the nearest integer strictly exceeds the stated radius. Write $`\mathrm{ML}`$ for the largest minimum distance at zero phase. Theorems 1 and 2 are unconditional. For $`|V_k|\le k`$, suppose that $`V_k`$ contains $`o(k)`$ multiples $`dj`$ with $`1\le j\le Ck`$, uniformly in positive integers $`d`$ for each fixed $`C\ge1`$. For phases in $`D^{-1}\mathbb Z`$ with fixed positive integer $`D`$ and varying $`0<\mu\le M`$ with fixed $`M>0`$ and $`\mu|V_k|/k\le1.508`$, the proportion of good times at $`\mu/(2k)`$ has limit inferior at least $`10^{-10}`$. In particular $`k\,\mathrm{ML}>0.754`$ for all sufficiently large sets of $`k`$ speeds in $`G_2`$, including squares. For any $`k\ge2`$ speeds at zero phase, $`2k\,\mathrm{ML}>1+5\cdot10^{-7}`$ and the good proportion at $`1/(2k)`$ exceeds $`1/4000000`$. For $`k`$ speeds with arbitrary real phases the good proportion at $`13/(12k)`$ exceeds $`1/1000`$ in two conditional cases. Theorem 3 assumes only P for $`G_3`$ and $`k\ge2^{2^{26(18+15\cdot2^{36})}}`$. Theorem 4 assumes only P and O for $`G_4`$ and $`k\ge2^{500000}`$.
>
> Both inputs refer to openai/math at commit $`\mathtt{25d68c071b4859f800ddbe07a3d51f37830104d2}`$. P denotes the rational single-interval case of Theorem 2.1 and Lemma 2.2 in blob $`\mathtt{35e2df39e877a246ec713b755ec3d49077cfd6c3}`$, lines 663 to 853 and 938 to 952. O denotes the $`X`$ comparison and local estimates for positive primitive integer sums in Sections 3 to 6 of blob $`\mathtt{45b9668f2eb9f6341586a3dc16d1b65d7ddaf8f5}`$, lines 711 to 2690.

* **Pinned external inputs (Theorems 3 and 4 only)**:
  * **P** (`Rational.PInput`, used by Theorems 3 and 4): [P, Theorem 2.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L663-L853) and [Lemma 2.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L938-L952), restricted to the single rational mark $`(1, 0)`$ over $`\mathbb{Q}`$.
  * **O** (`Twelve.OInput`, used by Theorem 4 only): [O, Sections 3–6](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L711-L2690) for positive pairwise coprime sums $`A = B + C`$.
* **Strict separation of unconditional proofs**: Theorems 1 and 2 (`one`, `one_gap`, `two`, `growing_width`) take **zero** comparison parameters and were additionally verified in a stripped 170-module build completely omitting both comparison branches (`2,744` distinct kernel-replayed declarations). Neither the general Lonely Runner Conjecture nor the full $`1/(k+1)`$ bound for all sets of squares is claimed here.

---

## 主要结果 / Main Results

For a finite set $`V`$ of distinct positive integers, real phases $`c_v`$, and scale parameter $`k`$, write

```math
P_{V,c}(x) = \mathrm{meas}\left\{ t \in [0, 1) : \forall v \in V,\ \|v t - c_v\| > \frac{x}{2k} \right\}, \qquad P(x) = P_{V,0}(x), \qquad \mathrm{ML}(V) = \max_{t \in [0, 1)} \min_{v \in V} \|v t\|.
```

* **Theorem 1 (Unconditional — Sparse multiples, $`G_2`$, and squares)** — Let $`|V_k| \le k`$ satisfy $`\sup_{d \ge 1} |V_k \cap d[1, Ck]| = o(k)`$ for every fixed $`C \ge 1`$. For fixed $`D \in \mathbb{Z}_{>0}`$, fixed $`M > 0`$, and varying $`c_v \in D^{-1}\mathbb{Z}`$, $`0 < \mu \le M`$ with $`\mu |V_k| / k \le 1.508`$:

```math
\liminf_{k \to \infty} P_{V_k, c}(\mu) \ge 10^{-10}.
```

  In particular, for all sufficiently large $`k`$, every $`G_2`$ set of size $`k`$ — and every set of $`k`$ distinct squares — satisfies $`k\,\mathrm{ML}(V) > 0.754`$ and $`P_{V,0}(1.508) > 10^{-10}`$ unconditionally. The fixed upper bound $`M`$ on $`\mu`$ is essential (`growing_width` certifies the singleton counterexample $`V = \{1\}, \mu = k`$).

* **Theorem 2 (Unconditional — Explicit uniform gap for every $`k \ge 2`$)** — For every set $`V`$ of $`|V| = k \ge 2`$ distinct positive integers at zero phase:

```math
P(x) > x^2\left(\frac{1}{4000000} - \frac{x - 1}{2}\right) \qquad (1 \le x \le 2),
```

  yielding $`P(1) > 1/4000000`$ and $`2k\,\mathrm{ML}(V) > 1 + 5 \cdot 10^{-7}`$ uniformly for all $`k \ge 2`$.

* **Theorem 3 (Conditional on rational `P` only — Arbitrary real phases for $`G_3`$ and cubes)** — Suppose $`|V| = k`$, $`V \in G_3`$ (in particular any set of $`k`$ distinct cubes), and

```math
k \ge k_3 := 2^{2^{26(18 + 15 \cdot 2^{36})}} < 2^{2^{2^{45}}}.
```

  Under the rational single-interval input from `P` alone, for **all real phases** $`c \in \mathbb{R}^V`$, $`P_{V,c}(13/6) > 1/1000`$ (strict radius $`13/(12k)`$). At zero phase, $`\mathrm{ML}(V) > 13/(12k) > 1/k > 1/(k+1)`$.

* **Theorem 4 (Conditional on `P` and `O` — Arbitrary real phases for $`G_4`$ and higher powers)** — Suppose $`|V| = k`$, $`V \in G_4`$ (in particular any set of $`k`$ distinct $`h`$-th powers of common degree $`h \ge 4`$), and $`k \ge 2^{500000}`$. Under `P` and `O`, for **all real phases** $`c \in \mathbb{R}^V`$, $`P_{V,c}(13/6) > 1/1000`$, and at zero phase $`\mathrm{ML}(V) > 13/(12k) > 1/k > 1/(k+1)`$.

---

## Lean 4 形式化与核验 / Lean 4 Formalization & Verification

| Metric | Value |
| --- | --- |
| Lean / Mathlib | `Lean 4.24.0` + `Mathlib v4.24.0` (`--trust=0 -DwarningAsError=true`) |
| Lean source files | `384` `.lean` files (`34,077` lines; `382` proof modules totaling `27,680` lines incl. `Conventions.lean`, plus `Check.lean` & `Kernel.lean`) |
| Verified named proofs | `2,296` (`Check.lean`: 2,296 dependency lists verified) |
| Kernel replay | `382` modules, `5,610` distinct declarations, `4,258` theorem entries (`Exact repeats = 52`) |
| Unconditional isolation check | Separate `170`-module build omitting `P` & `O` completely (`2,744` distinct replayed declarations, byte-identical supporting modules) |
| Conditional inputs | None for Theorems 1–2; `Rational.PInput` for Theorem 3; `Rational.PInput` & `Twelve.OInput` for Theorem 4 |
| Global axioms | `[propext, Classical.choice, Quot.sound]` only (`sorry`/`admit`/custom `axiom` = `0`) |
| Integrity manifests | `389` files in [`lean/files.sha256`](lean/files.sha256), `395` files in [`MANIFEST.sha256`](MANIFEST.sha256), byte-identical [`lean/verify.log`](lean/verify.log) (`777,631` bytes) |

Key public declarations in [`lean/Conventions.lean`](lean/Conventions.lean) (`namespace Runner.Article`):

* `one`, `one_gap`, `growing_width` (Theorem 1, $`G_2`$/squares corollary, and unbounded-width counterexample — **unconditional**)
* `two` (Theorem 2 — **unconditional**)
* `three` (Theorem 3 — conditional on `Rational.PInput` only)
* `four` (Theorem 4 — conditional on `Rational.PInput` and `Twelve.OInput`)
* `Sources.height`, `Sources.x_cover` (exact unfolded outer hypothesis signatures for `P` and `O`)

### 复现步骤 / Reproduce

**PDF (Tectonic `0.17.0`, offline deterministic rebuild):**

```powershell
# Copy paper/main.tex into an empty directory and run:
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs --color never main.tex
```

**Lean 4.24.0 (clean-directory build + `Check.lean` + `Kernel.lean` replay):**

```powershell
# From lean/, with LEAN_PATH (or -MathlibPath) pointing to compiled Mathlib v4.24.0:
powershell.exe -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4 -Threads 2
```

---

## 目录结构 / Repository Layout

```text
.
├── README.md                 # Overview (this file)
├── AUDIT.md                  # Full verification record & dependency audit
├── MANIFEST.sha256           # SHA-256 manifest for all 395 distribution files
├── LICENSE                   # MIT License
├── THIRD_PARTY_NOTICES.md    # Third-party attributions
├── paper/
│   ├── README.md             # Paper summary & build instructions
│   ├── main.tex              # LaTeX source (4 parts, 16 sections)
│   └── main.pdf              # 40-page A4 zero-warning PDF
└── lean/
    ├── README.md             # Lean architecture & verification guide
    ├── .gitattributes        # Pin LF line endings for hash verification
    ├── lean-toolchain        # Pinned Lean 4.24.0 toolchain
    ├── Conventions.lean      # Public theorem statements (namespace Runner.Article)
    ├── Check.lean            # Axiom & signature audit for all 2,296 named proofs
    ├── Kernel.lean           # Trust-level-0 kernel declaration replayer
    ├── verify.ps1            # Reproducible PowerShell verification script
    ├── verify.log            # Exact reference verification log (777,631 bytes)
    ├── files.sha256          # SHA-256 manifest for all 389 Lean tree files
    └── Orbit/                # 381 modular proof chapters
```

---

## 协作说明 / Credits

> 由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成：包括本仓库的 40 页零警告论文与 384 个 Lean 4 文件（34,077 行，382 个证明模块，2,296 条核验证明，5,610 条独立内核重放声明）。
>
> *Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: this repository contains a 40-page zero-warning monograph and 384 standalone Lean 4.24.0 files (34,077 lines, 382 proof modules, 2,296 verified proofs, 5,610 distinct kernel-replayed declarations).*
