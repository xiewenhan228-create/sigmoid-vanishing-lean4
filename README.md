# Vanishing Derivatives of Mixed-Logit Shares and Sigmoid Polynomials — Lean 4 Formalization & Exact Verification Suite

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.1-blue)](https://github.com/leanprover/lean4)
[![Dependencies](https://img.shields.io/badge/External_Dependencies-Zero-brightgreen)](#build--verification)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen)](#kernel-axiom-audit--provenance)
[![License: MIT](https://img.shields.io/badge/Code_License-MIT-green.svg)](LICENSE)
[![Manuscript: CC BY 4.0](https://img.shields.io/badge/Paper_License-CC_BY_4.0-lightgrey.svg)](paper/sigmoid_vanishing_derivatives.pdf)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25658545.svg)](https://doi.org/10.5281/zenodo.25658545)

- **Author**: Wenhan Xie (Independent Researcher, Langfang, Hebei 065600, China; `xiewenhan228@gmail.com`; ORCID: `0009-0003-1037-3361`)
- **Toolchain**: `leanprover/lean4:v4.37.1` (`Lake 5.0.0`, 100% self-contained in core `Init`, zero Mathlib or third-party dependencies)
- **Repository**: `https://github.com/xiewenhan228-create/sigmoid-vanishing-lean4`
- **Zenodo DOI**: [`10.5281/zenodo.25658545`](https://doi.org/10.5281/zenodo.25658545)
- **Manuscript**: [`paper/sigmoid_vanishing_derivatives.pdf`](paper/sigmoid_vanishing_derivatives.pdf) (`pdfLaTeX` source in [`paper/main.tex`](paper/main.tex))

---

## Overview (English & 中文简介)

This repository provides an `11,946`-line, dependency-free **`Lean 4` (`v4.37.1`, importing only core `Init`)** formalization (`12` `.lean` modules, zero `sorry` outside the standalone `Challenge.lean` benchmark contract, zero custom `axiom` declarations, zero `Lean.ofReduceBool`) establishing **eight unconditional theorems** on the Bajari-Fox-Kim-Ryan Mixed-Logit / Sigmoid Vanishing-Derivatives Conjecture (covering all prime orders $n = p$, all prime-plus-one orders $n = p + 1$, all power-of-two orders $n = 2^r$, all consecutive pairs $(m, m + 1)$ over ordered rings satisfying polynomial Rolle's property `ChPolyRolleSpec` such as $\mathbb{R}$, complete rational-root absence across all $n \ge 1$, general Fermat-periodicity infinite families, and all bounded order pairs $1 \le m, n \le 40$), together with **one conditional global theorem** across all unrestricted orders $m, n \ge 1$ explicitly parameterized by the open Frobenius-Carlitz-Heidrich half-degree Eulerian $\mathbb{Q}$-irreducibility hypothesis (`ChEulerianHalfIrredSpec`). It accompanies the paper:

> **Vanishing Derivatives of Mixed-Logit Shares and Sigmoid Polynomials: Infinite Families, Bounded Resolution, Eulerian Irreducibility Reduction, and Lean 4 Formalization**

For the shifted logistic choice probability $g_A(c) = e^c / (A + e^c)$ ($A > 1$, so $x = 1/(1 + A) \in (0, 1/2)$), repeated differentiation at $c = 0$ satisfies $g_A^{(n)}(0) = P_n(x)$, where $P_n \in \mathbb{Z}[X]$ is defined recursively by

$$P_0(X) = X, \qquad P_{n+1}(X) = X(1 - X) P_n'(X).$$

In nonparametric identification of random-coefficients mixed-logit demand models, Bajari, Fox, Kim, and Ryan (2010) conjectured that no two distinct derivative orders $m \neq n \ge 1$ can vanish simultaneously at any $x \in (0, 1/2)$:

$$P_m(x) = 0 \;\land\; P_n(x) = 0 \;\Longrightarrow\; m = n \qquad \forall x \in (0, 1/2).$$

**中文摘要**：本仓库提供论文《混合 Logit 份额与 Sigmoid 多项式的高阶导数零点问题：无穷阶族、有界阶完全解决、欧拉不可约归约与 Lean 4 形式化证明》的全套零外部依赖 `Lean 4 (v4.37.1)` 形式化工程（共 `12` 个 `.lean` 模块、`11,946` 行，仅引用核心 `Init`，零自定义公理，零 `Lean.ofReduceBool`）、英文学术手稿 `pdfLaTeX` 源码与 PDF（`paper/`）及独立 Python 精确代数与 `80` 位有效数字实根隔离核验套件（`verification/`）。其中 `8` 条核心定理（半次数对称折叠降维与古典欧拉多项式桥接、全阶无有理根、罗尔有序环上全部相邻阶 $(m, m+1)$ 无公共根、模 $p$ 费马周期族、全体素数阶 $n = p$、全体素数加一阶 $n = p + 1$、基于 $2$ 进估值与奇数部模 $4$ 符号律的全体 $2$ 的幂次阶 $n = 2^r$，以及纯内核 `rfl` 拉宾有限域不可约证书覆盖的 $1 \le m, n \le 40$ 全部 `780` 对不同阶组合）均无任何未解猜想假设；第 `9` 条全局定理将任意无界合数阶精确归约为组合数论悬置百年的欧拉多项式对称因式有理不可约猜想（`ChEulerianHalfIrredSpec`）。全部内容均由人类作者（Wenhan Xie）逐行核验并完整理解。

---

## Main Formalized Results (`Challenge.lean` & `Solution.lean`)

All nine benchmark theorems are verified with **zero external library dependencies** (`Init` only), **zero `sorry`**, and **zero `Lean.ofReduceBool` / `Lean.trustCompiler` axioms** (using only `[propext, Quot.sound, Classical.choice]`):

| Theorem | Lean Identifier (`SigmoidVanishingChallenge`) | Status & Scope |
|---|---|---|
| **Theorem 1.1** | `chal_thm1_half_degree_reduction` | **Unconditional**: $P_n(X) = X(1 - X) Q_n(X)$ and half-degree symmetric reduction $Q_{2k+1}(X) = W_{2k+1}(X(1 - X))$, $Q_{2k}(X) = (1 - 2X) W_{2k}(X(1 - X))$ for all $n \ge 1$. |
| **Theorem 1.2** | `chal_thm2_no_rational_zeros` | **Unconditional**: Complete absence of rational zeros of $P_n$ on $(0, 1) \setminus \{1/2\}$ for every $n \ge 1$ over every `ChOrderedRingSpec R`. |
| **Theorem 1.3** | `chal_thm3_consecutive_order_non_coincidence` | **Unconditional on $\mathbb{R}$ (polymorphic over `ChPolyRolleSpec S`)**: $P_m(x) = 0 \implies P_{m+1}(x) \neq 0$ for all $m \ge 1$ and $x \in (0, 1/2)$. |
| **Theorem 1.4** | `chal_thm4_fermat_periodicity_non_coincidence` | **Unconditional**: Infinite modular non-coincidence family $n \in \{1 + q(p - 1), 2 + q(p - 1)\}$ against all $1 \le m < p$ ($p$ odd prime, $q \ge 1$) via Fermat periodicity $Q_{n + p - 1} \equiv Q_n \pmod p$. |
| **Theorem 1.5** | `chal_thm5_prime_order_non_coincidence` | **Unconditional**: Reverse Eisenstein $\mathbb{Q}$-irreducibility of $W_p$ and universal non-coincidence $P_m(x) = 0 \implies P_p(x) \neq 0$ for every prime $p$ and all $1 \le m < p$. |
| **Theorem 1.6** | `chal_thm6_prime_plus_one_order_non_coincidence` | **Unconditional**: Reverse Eisenstein $\mathbb{Q}$-irreducibility of $W_{p+1}$ and universal non-coincidence $P_m(x) = 0 \implies P_{p+1}(x) \neq 0$ for every odd prime $p$ and all $1 \le m < p + 1$. |
| **Theorem 1.7** | `chal_thm7_power_of_two_order_non_coincidence` | **Unconditional**: Exact $2$-adic Stirling/surjection valuation $v_2(F(2^r, m)) = m - 1$, mod-$4$ odd-part sign law, Standard Eisenstein $\mathbb{Q}$-irreducibility of $E_r(w)$ ($W_{2^r}(s) = E_r(1 - 4s)$) at $p = 2$, and universal non-coincidence for every $n = 2^r$ ($r \ge 1$) against all $1 \le m < 2^r$. |
| **Theorem 1.8** | `chal_thm8_bounded_order_non_coincidence_le_40` | **Unconditional**: Pure-kernel (`rfl`-certified) finite-field Rabin $\mathbb{F}_p$-irreducibility for all $15$ remaining composite orders $n \le 40$, resolving all pairs $1 \le m, n \le 40$ ($780$ distinct pairs). |
| **Theorem 1.9** | `chal_thm9_global_conditional_unique_vanishing_order` | **Conditional on `ChEulerianHalfIrredSpec`**: Global unique vanishing-order theorem across all $m, n \ge 1$, explicitly isolating the open Frobenius-Carlitz-Heidrich half-degree Eulerian $\mathbb{Q}$-irreducibility conjecture ($\forall n \ge 3,\; W_n \text{ is } \mathbb{Q}\text{-irreducible}$). |

---

## Repository Structure & Lean 4 Module Map (`11,946` Lines)

| File / Directory | Lines | Mathematical & Verification Scope |
|---|---:|---|
| `SigmoidVanishing/Poly.lean` | 704 | Integer polynomial ring algebra (`IntPoly := List Int`) and `OrderedCommRingSpec R` evaluation. |
| `SigmoidVanishing/SigmoidStirling.lean` | 1,197 | Surjection/Stirling closed form, reflection symmetry, half-degree reduction $W_n(s)$, classical Eulerian bridge $A_n(u)$, and Theorem 1.2 (no rational roots). |
| `SigmoidVanishing/GaussEisenstein.lean` | 1,262 | Primitive factorization (Gauss's lemma), Reverse & Standard Eisenstein criteria, and pseudo-remainder Euclidean Bézout elimination. |
| `SigmoidVanishing/FermatPeriodicity.lean` | 1,281 | Fermat periodicity of Stirling power sums modulo $p$ and Theorems 1.4, 1.5, and 1.6 ($n = p$ and $n = p + 1$). |
| `SigmoidVanishing/TwoPower.lean` | 3,361 | Ordered surjection convolution, exact $2$-adic De Wannemacker valuation and mod-$4$ sign law, Standard Eisenstein polynomial $E_r(w)$, and Theorem 1.7 ($n = 2^r$). |
| `SigmoidVanishing/RabinCerts.lean` | 287 | Call-by-name-safe $\mathbb{F}_p[s]$ evaluators and all $15$ pure-kernel `rfl` Rabin-Bézout certificates ($n \in \{9, 10, 15, 21, 22, 25, 26, 27, 28, 33, 34, 35, 36, 39, 40\}$). |
| `SigmoidVanishing/RolleAndBounded.lean` | 3,102 | Monic linear Horner root splitting for Theorem 1.3 (consecutive orders via Rolle), finite-field Fermat lemma and certificate soundness for Theorem 1.8 ($1 \le m, n \le 40$), and Theorem 1.9 (global conditional reduction). |
| `Challenge.lean` / `Solution.lean` | 700 | Standalone `264`-line benchmark contract (core `Init` only, zero project imports, zero `/`, `%`, or `Nat` `-`) and `436`-line zero-`sorry` pure-kernel proofs aligned with `comparator.json` and `formalization.yaml`. |
| `SigmoidVanishing.lean` / `Main.lean` / `AuditAxioms.lean` | 52 | Top-level barrel module (`9` lines), executable sanity runner (`30` lines), and `#print axioms` audit script (`13` lines). |
| `verification/` | — | Independent Python 3 verification suite `verify_sigmoid_vanishing.py` (exact polynomial bridges, $2$-adic laws, Rabin irreducibility up to $n = 80$, and $80$-digit real root isolation for $1 \le n \le 40$). |
| `paper/` | — | Pure `pdfLaTeX` manuscript `main.tex` and compiled `sigmoid_vanishing_derivatives.pdf`. |

---

## Build & Verification

Requires Lean `v4.37.1` (managed automatically via `elan` and `lean-toolchain`; zero external packages downloaded):

```bash
# 1. Compile all 11,946 lines of Lean 4 proofs and Challenge/Solution targets
lake build

# 2. Run the standalone executable sanity check
lake exe sigmoidvanishing

# 3. Replay Solution in a fresh independent environment and audit kernel axioms
lake env leanchecker --fresh Solution
lake env lean AuditAxioms.lean

# 4. Run the independent Python exact & 80-digit real-root isolation suite
python verification/verify_sigmoid_vanishing.py
```

---

## Kernel Axiom Audit & Provenance

- All `9` theorems in `Solution.lean` (`chal_thm1_half_degree_reduction` through `chal_thm9_global_conditional_unique_vanishing_order`) depend **solely** on Lean's three standard logical axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom `axiom` declarations).
- `.github/workflows/palomar-preflight.yml` is pre-configured to replay `Challenge.lean` and `Solution.lean` against `comparator.json` across Palomar's triple-kernel Linux sandbox (`Lean 4.37.1`, `con-ron`, and `nanoda`).
- **Provenance & Complete Human Understanding**: Wenhan Xie conceived and directed this study, established and verified the mathematical framework, formal interface specifications (`ChPolyRolleSpec` and `ChEulerianHalfIrredSpec`), and deductive architecture across all sections and proof modules, and assumes full and sole scholarly responsibility for the entire contribution. During the preparation of this work, large language model (LLM) assistance was used under direct human direction for coding assistance on the dependency-free `Lean 4` modules and auxiliary Python verification script, as well as language polishing of the manuscript. After using this assistance, the author independently reviewed, verified, and edited all content line-by-line; all parts of this contribution, including every mathematical definition, deductive argument, explicit hypothesis specification, formal `Lean 4` theorem statement and proof, verification script, and manuscript paragraph, have been checked and are completely understood by the human author (`Wenhan Xie`).

---

## References

1. P. Bajari, J. T. Fox, K. I. Kim, and S. P. Ryan, *The Random Coefficients Logit Model Is Identified*, MIT DSpace Author Manuscript (`https://hdl.handle.net/1721.1/101264`, September 2010), Appendix A.3, equation (15), footnote 16, p. 18; see also NBER Working Paper No. 15255 (`https://doi.org/10.3386/w15255`).
2. G. Frobenius, *Über die Bernoullischen Zahlen und die Eulerschen Polynome*, Sitzungsber. Preuß. Akad. Wiss. Berlin (1910), 809-847.
3. L. Carlitz, *Eulerian numbers and polynomials*, Math. Mag. **32** (1959), 247-260.
4. A. R. Heidrich, *On the factorization of Eulerian polynomials*, J. Number Theory **18** (1984), no. 2, 157-168.
5. S. De Wannemacker, *On 2-adic orders of Stirling numbers of the second kind*, Integers **5** (2005), #A21.

## License

Code: MIT License (see [`LICENSE`](LICENSE)). Accompanying manuscript (`paper/`): CC BY 4.0.
