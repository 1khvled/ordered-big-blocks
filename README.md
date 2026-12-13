# Ordered Big-Block Conjecture (`O_{n,j}(t)`)

**Main Results (`v1.2.0`):**
1. **Complete, unconditional, Lean 4-verified proof for $j = 2$** (`OrderedBigBlockJ2.alexandersson_j2_full` & standalone `OrderedBigBlocks.J2.alexandersson_j2_full`) of [Per Alexandersson's Ordered Big-Block Conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm).
2. **Complete, unconditional, Lean 4-verified proof for $j = 3$ without $2$-blocks ($y = 0$)** (`OrderedBigBlockJ3Y0Full.alexandersson_j3_y0_full`), a restricted subfamily of the full $y = 1$ SymCat conjecture.
3. **Full $j = 3$ ($y = 1$) exact reduction & $y$-obstruction theorem**, plus **$j = 4$ structural boundaries**.
4. **Conjectural asymptotic outline for general $j \ge 2$**, with proved analytic ingredients (Lemmas 1, 2, 4 [non-circular simplicity & interlacing], H0–H2; Lean 4 algebraic/analytic core in `lean_mathlib/AsymptoticOrderedBigBlock.lean`) and an explicit statement of the remaining open bulk/overlap and $N_0(j)$ gaps.

---

## Status Summary (`v1.2.0`)

| Case | Status | Verification |
| :--- | :--- | :--- |
| **$j = 2$, full ($O_{n,2}(t)$)** | **Main Theorem 1** (proved $\forall\, n \ge 1$) | Lean 4 end-to-end (`propext`, `Classical.choice`, `Quot.sound` only) + SymPy ($n \le 20$) |
| **$j = 3$, no $2$-blocks ($y = 0$, restricted)** | **Main Theorem 2** (proved $\forall\, n \ge 1$) | Lean 4 end-to-end (`propext`, `Classical.choice`, `Quot.sound` only) + SymPy ($n \le 14$) |
| **$j = 3$, full ($y = 1$)** | **Reduced** to $\widetilde{Q}_n \prec_{\mathrm{str}} O_{n-1,3}$ | Steps A–C proved; $y$-Obstruction proved; $\widetilde{Q}_n$ verified ($n \le 15$) |
| **$j = 4$, full ($y_2 = y_3 = 1$)** | **Partial** (structural boundary) | Step B proved; Step C verified ($n \le 12$); 2-step Step A fails at $(7,7)$ |
| **General $j \ge 2$, asymptotic** | **Conjectural outline** | Lemmas 1, 2, 4, H0–H2 proved (fixed in `v1.2.0`); 50-digit `mpmath` audit; bulk error / overlap root count / $N_0(j)$ open |

---

## What Changed in `v1.2.0` (Addressing Referee Feedback on `v1.1.0`)

1. **End-to-end Lean 4 build & axiom audit for BOTH main theorems (`j = 2` and `j = 3, y = 0`):** Added `lean_mathlib/lakefile.toml`, `lean_mathlib/lean-toolchain`, and `lean_mathlib/AxiomAudit.lean` so `lake build` compiles `OrderedBigBlockJ2`, `OrderedBigBlockJ3`, `OrderedBigBlockJ3Y0Full`, `AsymptoticOrderedBigBlock`, and `AxiomAudit` with zero errors and zero `sorry`s, confirming that both `OrderedBigBlockJ2.alexandersson_j2_full` and `OrderedBigBlockJ3Y0Full.alexandersson_j3_y0_full` depend solely on `[propext, Classical.choice, Quot.sound]`.
2. **Removed tautological Section 5 from `AsymptoticOrderedBigBlock.lean`:** Deleted `AnalyticPoleHypotheses` and `asymptotic_real_rooted_and_interlacing` (which assumed the conclusion as an input); kept only genuinely proved lemmas (Sections 1–4) with an honest docstring.
3. **Fixed Lemma 4 circularity:** Proved simplicity of all positive zeros of $E_{j, r+1}(-x)$ non-circularly via the $D_\alpha = \alpha + x\frac{d}{dx}$ multiplicity-lowering lemma on genus-0 $\mathcal{LP}^+$ functions combined with the $j$-step differential cycle, then deduced strict interlacing.
4. **Fixed Lemmas H1 and H2(2) bounds:** Corrected the `j = 2` Lemma H1 constants (`> 0.09 r` on `(0, pi/3]`, `> 0.12 r` on `(pi/3, pi/2]` for `r <= 1.60`, including `r = 3/2`) and replaced the broken Lemma H2(2) ratios (`19.5` at `j = 3`, `47` at `j = 4`) with an elementary closed-form bound valid for all $j \ge 2$ (verified at 50 digits, including `j = 3, r = 21/20`).
5. **Honest framing of general-$j$ as a conjectural outline:** Explicitly noted that $y = 0$ is a restricted subfamily of the $y = 1$ SymCat conjecture, and reframed Section 4 of the paper (`paper/ordered_big_blocks.tex`) and `docs/proof_asymptotic_general_j.md` around the four remaining open gaps (certifying Lemma H3 analytically, uniform Cauchy-contour error control on $[-M_n, t_* - U/n^2]$ of length $\Theta(n^j)$, exact overlap root-count matching, and an effective cutoff $N_0(j)$).

---

## Repository Structure

```text
ordered-big-blocks/
├── lean/                        # Standalone Lean 4 project (zero dependencies) for j = 2
│   ├── lakefile.toml
│   ├── lean-toolchain
│   └── OrderedBigBlocks/
│       ├── MainJ2.lean          # Full j = 2 theorem (standalone)
│       └── AxiomAudit.lean
├── lean_mathlib/                # Mathlib4 Lean 4 project (j = 2, j = 3 y = 0, general-j lemmas)
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── OrderedBigBlockJ2.lean          # Full j = 2 proof (Mathlib4)
│   ├── OrderedBigBlockJ3.lean          # j = 3 Steps A, B, C (arbitrary y)
│   ├── OrderedBigBlockJ3Y0Full.lean    # Full j = 3, y = 0 theorem (end-to-end)
│   ├── AsymptoticOrderedBigBlock.lean  # Proved general-j lemmas (Sections 1-4 only)
│   └── AxiomAudit.lean                 # Prints axioms for both main theorems
├── paper/
│   ├── ordered_big_blocks.tex   # Publication-ready LaTeX paper (v1.2.0)
│   └── ordered_big_blocks.pdf   # Compiled PDF
├── docs/
│   ├── proof_j2.md
│   ├── proof_j3_j4.md
│   └── proof_asymptotic_general_j.md
└── scripts/
    ├── verify_j2.py             # Exact SymPy verification for j = 2 (n <= 20)
    ├── verify_j3_j4.py          # Exact SymPy verification for j = 3, 4 & counterexamples
    └── verify_asymptotic_j.py   # 50-digit mpmath verification for general-j lemmas & bounds
```

---

## Reproducing All Verifications

### 1. Lean 4 Verification (Mathlib4 — Both Main Theorems)

```bash
cd lean_mathlib
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

Expected output:
```text
'OrderedBigBlockJ2.alexandersson_j2_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrderedBigBlockJ3Y0Full.alexandersson_j3_y0_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. Lean 4 Verification (Standalone Zero-Dependency `j = 2`)

```bash
cd lean
lake build
lake env lean OrderedBigBlocks/AxiomAudit.lean
```

### 3. Symbolic & 50-Digit Numerical Verification (Python)

```bash
python3 scripts/verify_j2.py
python3 scripts/verify_j3_j4.py
python3 scripts/verify_asymptotic_j.py
```

---

## Citation & License

- **Author:** Khaled Abdelli
- **Problem:** P. Alexandersson, *Open problems on real-rootedness* (SymCat).
- **License:** MIT.
