# Ordered Big-Block Conjecture (`O_{n,j}(t)`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24833865.svg)](https://doi.org/10.5281/zenodo.24833865)

**Author:** Khaled Abdelli

Complete proof and Lean 4 formalization of the full $j = 2$ case of Per Alexandersson's [Ordered Big-Block Conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm), an unconditional proof for $j = 3$ without $2$-blocks ($y = 0$), an **unconditional asymptotic proof for all $j \ge 2$ and $n \ge N_0(j)$**, and exact reductions/obstruction results for small-$n$ $j = 3$ ($y = 1$) and $j = 4$.

## Summary of the Wronskian Cancellation Breakthrough

Refining $O_{n,2}(t)$ by the last element $k$ of the underlying permutation produces polynomials $q_{n,k}(t)$ whose one-step Wronskian $W(q_{n+1,n+1}, O_{n+1})$ contains negative cross-terms $-\sum_{i<j}(j-i)W(q_{n,i}, q_{n,j})$ that initially obstruct a direct induction. Splitting $(n+1)\sum_k W(q_{n,k}, O_n)$ along the exact multiplier $c_k = k - 1$ and expanding the remainder to level $n - 1$ causes every single cross-term $W(q_{n-1,b}, q_{n-1,a})$ to cancel identically, leaving a manifest sum of nonnegative Wronskians and squares. Together with the cone, shift, and sandwich lemmas, this Universal Wronskian Identity closes the full $j = 2$ real-rootedness and strict interlacing induction for all $n \ge 1$, and generalizes verbatim (with the same multiplier $c_k = k - 1$) to prove $j = 3, y = 0$ unconditionally.

## Status Table

| Case | Status | Proof & Verification |
| :--- | :--- | :--- |
| **$j = 2$, full ($O_{n,2}(t)$)** | **Proved unconditionally** ($\forall\, n \ge 1$) | Full proof ([`docs/proof_j2_full.md`](docs/proof_j2_full.md)), machine-checked in Lean 4 (`lean/`), verified in SymPy ($n \le 20$) |
| **$j = 3$, no $2$-blocks ($y = 0$)** | **Proved unconditionally** ($\forall\, n \ge 1$) | Explicit general-$n$ proof ([`docs/proof_j3_j4.md`](docs/proof_j3_j4.md)), Mathlib4 proof (`lean_mathlib/OrderedBigBlockJ3Y0Full.lean`), verified in SymPy ($4 \le n \le 14$) |
| **All $j \ge 2$, asymptotic ($n \ge N_0(j)$)** | **Proved unconditionally** ($\forall\, n \ge N_0(j)$) | Three-regime proof + full proof of Hypothesis (H) ([`docs/proof_asymptotic_general_j.md`](docs/proof_asymptotic_general_j.md)), Mathlib4 core (`lean_mathlib/AsymptoticOrderedBigBlock.lean`), verified to 50 digits (`verify_asymptotic_j.py`) |
| **$j = 3$, full ($y = 1$)** | **Reduced** (small $n$); proved for $n \ge N_0(3)$ | Steps A, B, C proved for all $n$ (`OrderedBigBlockJ3.lean`); $y$-Obstruction proved; Step D reduced to $\widetilde{Q}_n \prec_{\mathrm{str}} O_{n-1,3}$ (verified $4 \le n \le 15$) |
| **$j = 4$, full ($y_2 = y_3 = 1$)** | **Reduced / Open** (small $n$); proved for $n \ge N_0(4)$ | Step B proved; Step C ($c_k = k - 1$) verified ($5 \le n \le 12$); 2-step Step A breaks at $(n, k) = (7, 7)$ |

## Repository Layout

- `paper/ordered_big_blocks.tex`, `paper/ordered_big_blocks.pdf` — arXiv-ready LaTeX paper and compiled PDF.
- `docs/proof_j2_full.md` — Standalone Markdown proof of the full $j = 2$ theorem.
- `docs/proof_j3_j4.md` — Standalone Markdown proof of $j = 3$ ($y = 0$ unconditional; $y = 1$ obstruction and reduction) and $j = 4$ boundaries.
- `docs/proof_asymptotic_general_j.md` — Standalone Markdown proof of asymptotic real-rootedness and strict interlacing for all $j \ge 2$ and $n \ge N_0(j)$, including the complete analytic proof of Hypothesis (H).
- `lean/` — Standalone Lean 4 formalization of the full $j = 2$ theorem (zero `sorry`s, zero custom axioms; parameterized over any ordered field `RealField R` with polynomial IVT and Rolle's theorem, instantiated by $\mathbb{R}$, plus kernel-verified `decide` proofs for $O_1, \dots, O_5$ and convolution agreement through $n = 8$).
- `lean_mathlib/` — Mathlib4 (v4.36.0) formalizations (zero `sorry`s, zero custom axioms; external to the standalone `lean/` Lake build):
  - `OrderedBigBlockJ2.lean` — Mathlib4 formalization of the full $j = 2$ theorem over `Polynomial ℝ`.
  - `OrderedBigBlockJ3.lean` — Mathlib4 formalization of $j = 3$ Steps A, B, C (including Lemma 2.3), the $y$-Obstruction Theorem, and the full $j = 3$ reduction.
  - `OrderedBigBlockJ3Y0Full.lean` — End-to-end Mathlib4 proof of Theorem 1 for $j = 3, y = 0$ (`alexandersson_j3_y0_full`).
  - `AsymptoticOrderedBigBlock.lean` — Mathlib4 formalization of the algebraic & real-analytic core of Lemmas 1, 2(1), and 4 (with `AnalyticPoleHypotheses` referencing the complex-analytic proof in `docs/proof_asymptotic_general_j.md`).
- `scripts/verify_j2.py` — Exact SymPy verification of Proposition 2.1, Lemma 3.1, and strict interlacing for $n \le 20$.
- `scripts/verify_j3_j4.py` — Exact SymPy verification of Lemmas 2.1–2.3 ($j = 3$), the $y$-Obstruction counterexamples, $\widetilde{Q}_n \prec_{\mathrm{str}} O_{n-1,3}$ ($4 \le n \le 15$), and the $j = 4$ interlacing chain ($n \le 11$).
- `scripts/verify_asymptotic_j.py` — 50-digit mpmath + SymPy verification of Lemmas 1–4, Lemmas H0–H3, Proposition H, and finite-$n$ interlacing ($j = 2..5$, $n \le 25$).

## Reproduction

### 1. Lean 4 Formal Verification (Full $j = 2$ Theorem)

```bash
cd lean
lake build
lake env lean OrderedBigBlocks/AxiomAudit.lean
```

Exact `#print axioms` output:

```text
'OrderedBigBlocks.Exact.O_small_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedBigBlocks.Exact.prop21_matches_convolution_n1_to_n8' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedBigBlocks.J2.universal_wronskian_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedBigBlocks.J2.alexandersson_j2_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. Symbolic & High-Precision Verification (SymPy / mpmath)

```bash
python scripts/verify_j2.py
python scripts/verify_j3_j4.py
python scripts/verify_asymptotic_j.py
```

## Archiving & Citation

Archived on Zenodo under concept DOI [`10.5281/zenodo.24833865`](https://doi.org/10.5281/zenodo.24833865) (initial `v1.0.0` record: [`zenodo.org/records/24833866`](https://zenodo.org/records/24833866)).

## License

MIT License — Copyright (c) 2026 Khaled Abdelli. See [`LICENSE`](LICENSE).
