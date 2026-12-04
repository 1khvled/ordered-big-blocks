# Ordered Big-Block Conjecture (`O_{n,j}(t)`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24833865.svg)](https://doi.org/10.5281/zenodo.24833865)

**Author:** Khaled Abdelli

Complete proof and Lean 4 formalization of the full <i>j</i> = 2 case of Per Alexandersson's [Ordered Big-Block Conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm), an unconditional proof for <i>j</i> = 3 without 2-blocks (<i>y</i> = 0), an **unconditional asymptotic proof for all <i>j</i> ≥ 2 and <i>n</i> ≥ <i>N</i><sub>0</sub>(<i>j</i>)**, and exact reductions/obstruction results for small-<i>n</i> <i>j</i> = 3 (<i>y</i> = 1) and <i>j</i> = 4.

## Summary of the Wronskian Cancellation Breakthrough

Refining <i>O</i><sub><i>n</i>,2</sub>(<i>t</i>) by the last element <i>k</i> of the underlying permutation produces polynomials <i>q</i><sub><i>n</i>,<i>k</i></sub>(<i>t</i>) whose one-step Wronskian <i>W</i>(<i>q</i><sub><i>n</i>+1,<i>n</i>+1</sub>, <i>O</i><sub><i>n</i>+1</sub>) contains negative cross-terms −∑<sub><i>i</i>&lt;<i>j</i></sub> (<i>j</i> − <i>i</i>) <i>W</i>(<i>q</i><sub><i>n</i>,<i>i</i></sub>, <i>q</i><sub><i>n</i>,<i>j</i></sub>) that initially obstruct a direct induction. Splitting (<i>n</i> + 1) ∑<sub><i>k</i></sub> <i>W</i>(<i>q</i><sub><i>n</i>,<i>k</i></sub>, <i>O</i><sub><i>n</i></sub>) along the exact multiplier <i>c</i><sub><i>k</i></sub> = <i>k</i> − 1 and expanding the remainder to level <i>n</i> − 1 causes every single cross-term <i>W</i>(<i>q</i><sub><i>n</i>−1,<i>b</i></sub>, <i>q</i><sub><i>n</i>−1,<i>a</i></sub>) to cancel identically, leaving a manifest sum of nonnegative Wronskians and squares. Together with the cone, shift, and sandwich lemmas, this Universal Wronskian Identity closes the full <i>j</i> = 2 real-rootedness and strict interlacing induction for all <i>n</i> ≥ 1, and generalizes verbatim (with the same multiplier <i>c</i><sub><i>k</i></sub> = <i>k</i> − 1) to prove <i>j</i> = 3, <i>y</i> = 0 unconditionally.

## Status Table

| Case | Status | Proof & Verification |
| :--- | :--- | :--- |
| **<i>j</i> = 2, full (<i>O</i><sub><i>n</i>,2</sub>(<i>t</i>))** | **Proved unconditionally** (∀ <i>n</i> ≥ 1) | Full proof ([`docs/proof_j2_full.md`](docs/proof_j2_full.md)), machine-checked in Lean 4 (`lean/`), verified in SymPy (<i>n</i> ≤ 20) |
| **<i>j</i> = 3, no 2-blocks (<i>y</i> = 0)** | **Proved unconditionally** (∀ <i>n</i> ≥ 1) | Explicit general-<i>n</i> proof ([`docs/proof_j3_j4.md`](docs/proof_j3_j4.md)), Mathlib4 proof (`lean_mathlib/OrderedBigBlockJ3Y0Full.lean`), verified in SymPy (4 ≤ <i>n</i> ≤ 14) |
| **All <i>j</i> ≥ 2, asymptotic (<i>n</i> ≥ <i>N</i><sub>0</sub>(<i>j</i>))** | **Proved unconditionally** (∀ <i>n</i> ≥ <i>N</i><sub>0</sub>(<i>j</i>)) | Three-regime proof + full proof of Hypothesis (H) ([`docs/proof_asymptotic_general_j.md`](docs/proof_asymptotic_general_j.md)), Mathlib4 core (`lean_mathlib/AsymptoticOrderedBigBlock.lean`), verified to 50 digits (`verify_asymptotic_j.py`) |
| **<i>j</i> = 3, full (<i>y</i> = 1)** | **Reduced** (small <i>n</i>); proved for <i>n</i> ≥ <i>N</i><sub>0</sub>(3) | Steps A, B, C proved for all <i>n</i> (`OrderedBigBlockJ3.lean`); <i>y</i>-Obstruction proved; Step D reduced to <i>Q&#771;</i><sub><i>n</i></sub> ≺<sub>str</sub> <i>O</i><sub><i>n</i>−1,3</sub> (verified 4 ≤ <i>n</i> ≤ 15) |
| **<i>j</i> = 4, full (<i>y</i><sub>2</sub> = <i>y</i><sub>3</sub> = 1)** | **Reduced / Open** (small <i>n</i>); proved for <i>n</i> ≥ <i>N</i><sub>0</sub>(4) | Step B proved; Step C (<i>c</i><sub><i>k</i></sub> = <i>k</i> − 1) verified (5 ≤ <i>n</i> ≤ 12); 2-step Step A breaks at (<i>n</i>, <i>k</i>) = (7, 7) |

## Repository Layout

- `paper/ordered_big_blocks.tex`, `paper/ordered_big_blocks.pdf` — arXiv-ready LaTeX paper and compiled 15-page PDF.
- `docs/proof_j2_full.md` — Standalone Markdown proof of the full <i>j</i> = 2 theorem.
- `docs/proof_j3_j4.md` — Standalone Markdown proof of <i>j</i> = 3 (<i>y</i> = 0 unconditional; <i>y</i> = 1 obstruction and reduction) and <i>j</i> = 4 boundaries.
- `docs/proof_asymptotic_general_j.md` — Standalone Markdown proof of asymptotic real-rootedness and strict interlacing for all <i>j</i> ≥ 2 and <i>n</i> ≥ <i>N</i><sub>0</sub>(<i>j</i>), including the complete analytic proof of Hypothesis (H).
- `lean/` — Standalone Lean 4 formalization of the full <i>j</i> = 2 theorem (zero `sorry`s, zero custom axioms; parameterized over any ordered field `RealField R` with polynomial IVT and Rolle's theorem, instantiated by ℝ, plus kernel-verified `decide` proofs for <i>O</i><sub>1</sub>, …, <i>O</i><sub>5</sub> and convolution agreement through <i>n</i> = 8).
- `lean_mathlib/` — Mathlib4 (v4.36.0) formalizations (zero `sorry`s, zero custom axioms; external to the standalone `lean/` Lake build):
  - `OrderedBigBlockJ2.lean` — Mathlib4 formalization of the full <i>j</i> = 2 theorem over `Polynomial ℝ`.
  - `OrderedBigBlockJ3.lean` — Mathlib4 formalization of <i>j</i> = 3 Steps A, B, C (including Lemma 2.3), the <i>y</i>-Obstruction Theorem, and the full <i>j</i> = 3 reduction.
  - `OrderedBigBlockJ3Y0Full.lean` — End-to-end Mathlib4 proof of Theorem 1 for <i>j</i> = 3, <i>y</i> = 0 (`alexandersson_j3_y0_full`).
  - `AsymptoticOrderedBigBlock.lean` — Mathlib4 formalization of the algebraic & real-analytic core of Lemmas 1, 2(1), and 4 (with `AnalyticPoleHypotheses` referencing the complex-analytic proof in `docs/proof_asymptotic_general_j.md`).
- `scripts/verify_j2.py` — Exact SymPy verification of Proposition 2.1, Lemma 3.1, and strict interlacing for <i>n</i> ≤ 20.
- `scripts/verify_j3_j4.py` — Exact SymPy verification of Lemmas 2.1–2.3 (<i>j</i> = 3), the <i>y</i>-Obstruction counterexamples, <i>Q&#771;</i><sub><i>n</i></sub> ≺<sub>str</sub> <i>O</i><sub><i>n</i>−1,3</sub> (4 ≤ <i>n</i> ≤ 15), and the <i>j</i> = 4 interlacing chain (<i>n</i> ≤ 11).
- `scripts/verify_asymptotic_j.py` — 50-digit mpmath + SymPy verification of Lemmas 1–4, Lemmas H0–H3, Proposition H, and finite-<i>n</i> interlacing (<i>j</i> = 2..5, <i>n</i> ≤ 25).

## Reproduction

### 1. Lean 4 Formal Verification (Full <i>j</i> = 2 Theorem)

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

## Credits & AI Workflow

The proofs, algebraic identities, counterexamples, formalizations, and verification suites in this repository were developed under a human-directed multi-agent AI workflow by **Khaled Abdelli** with AI agents **Neon**, **Hydrogen**, **HY4**, **Flash**, **DeepSeek v4.1**, and **1017**.

## Archiving & Citation

Archived on Zenodo under concept DOI [`10.5281/zenodo.24833865`](https://doi.org/10.5281/zenodo.24833865) (initial `v1.0.0` record: [`zenodo.org/records/24833866`](https://zenodo.org/records/24833866)).

## License

MIT License — Copyright (c) 2026 Khaled Abdelli. See [`LICENSE`](LICENSE).
