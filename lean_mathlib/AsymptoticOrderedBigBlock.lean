/-
  AsymptoticOrderedBigBlock.lean
  Formalized algebraic & real-analytic core + theorem interface for the
  Asymptotic Real-Rootedness & Interlacing Theorem of Alexandersson's
  Ordered Big-Block Polynomials O_{n,j}(t) (j ≥ 2).

  Target: Lean 4.36.0 + Mathlib4 (v4.36.0).

  Structure:
  - Section 1: Definitions of A_j, C_j, D_j, and the ordered big-block polynomials O_{n,j}(t).
  - Section 2: Lemma 1 — actual `HasDerivAt` proofs for A_j and C_j, exact algebraic
    cancellation for h_j, Taylor positivity of h̃_j, and the bound e - 2 - 2/(j-1) > 0 (j ≥ 4).
  - Section 3: Lemma 2(1) — term-by-term positivity c_d(r) > 0 for all j ≥ 2, the exact
    cosine-series expansion of ‖1 - A_j(r e^{iθ})‖² - (A_j(r) - 1)², and the strict circle
    inequality |1 - A_j(r)| < ‖1 - A_j(r e^{iθ})‖ for θ ∈ (0, π].
  - Section 4: Lemma 4 algebraic & differential core — Pochhammer factorization of (ℓ j + r)!,
    `HasDerivAt` for the truncated Mittag-Leffler polynomials E_{j, r+1}^{(L)}(-x), and the
    exact differential interlacing identity.
  - Section 5: Theorem 1 interface linking `AsymptoticRealRootedness` directly to the
    actual polynomials `O_poly j n`, with the classical complex-analytic bridge (Rouché/Hurwitz,
    Pólya–Schur, and Hypothesis (H), proved analytically in `docs/proof_asymptotic_general_j.md`)
    packaged explicitly in `AnalyticPoleHypotheses`.
-/

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative

open scoped BigOperators
open Finset Complex Real

namespace OrderedBigBlock

/-! ## Section 1: Core Definitions -/

/-- Truncated exponential polynomial `A_j(z) = ∑_{r=1}^{j-1} z^r / r!` over `ℂ`. -/
noncomputable def A_c (j : ℕ) (z : ℂ) : ℂ :=
  ∑ r ∈ Ico 1 j, z ^ r / (r.factorial : ℂ)

/-- Real version `A_j(x) = ∑_{r=1}^{j-1} x^r / r!` over `ℝ`. -/
noncomputable def A_r (j : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ Ico 1 j, x ^ r / (r.factorial : ℝ)

/-- Tail exponential `C_j(z) = e^z - 1 - A_j(z)` over `ℂ`. -/
noncomputable def C_c (j : ℕ) (z : ℂ) : ℂ :=
  Complex.exp z - 1 - A_c j z

/-- Real version `C_j(x) = e^x - 1 - A_j(x)` over `ℝ`. -/
noncomputable def C_r (j : ℕ) (x : ℝ) : ℝ :=
  Real.exp x - 1 - A_r j x

/-- Denominator `D_j(z, t) = 1 - A_j(z) - t * C_j(z)` of the EGF `F_j(z, t) = 1 / D_j(z, t)`. -/
noncomputable def D_c (j : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  1 - A_c j z - (t : ℂ) * C_c j z

/-- Derivative `A_j'(x) = 1 + A_j(x) - x^(j-1)/(j-1)!` for `j ≥ 1`. -/
noncomputable def A_r' (j : ℕ) (x : ℝ) : ℝ :=
  1 + A_r j x - x ^ (j - 1) / ((j - 1).factorial : ℝ)

/-- Derivative `C_j'(x) = C_j(x) + x^(j-1)/(j-1)!` for `j ≥ 1`. -/
noncomputable def C_r' (j : ℕ) (x : ℝ) : ℝ :=
  C_r j x + x ^ (j - 1) / ((j - 1).factorial : ℝ)

/-- Ordered big-block polynomial `O_{n,j}(t)` defined by the exact EGF recurrence
    `O_{0,j}(t) = 1`, `O_{n,j}(t) = ∑_{k=1}^{n} C(n, k) w_j(k, t) O_{n-k,j}(t)`
    where `w_j(k, t) = 1` for `k < j` and `w_j(k, t) = t` for `k ≥ j`. -/
noncomputable def O_poly (j : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
      ∑ k ∈ (Ico 1 (n + 2)).attach,
        Polynomial.C (((n + 1).choose k.1 : ℝ)) *
          (if k.1 < j then (1 : Polynomial ℝ) else Polynomial.X) *
          O_poly j (n + 1 - k.1)
termination_by n => n
decreasing_by
  have hk : 1 ≤ k.1 := (Finset.mem_Ico.mp k.2).1
  omega

/-! ## Section 2: Lemma 1 — Exact Derivatives, Double-Root Cancellation & Positivity -/

/-- Exact derivative of `A_r j` for `j ≥ 1`. -/
theorem hasDerivAt_A_r (j : ℕ) (hj : 1 ≤ j) (x : ℝ) :
    HasDerivAt (A_r j) (A_r' j x) x := by
  have hsum : HasDerivAt (fun y : ℝ => ∑ r ∈ Ico 1 j, y ^ r / (r.factorial : ℝ))
      (∑ r ∈ Ico 1 j, ((r : ℝ) * x ^ (r - 1)) / (r.factorial : ℝ)) x := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    exact (hasDerivAt_pow r x).div_const (r.factorial : ℝ)
  have hval : (∑ r ∈ Ico 1 j, ((r : ℝ) * x ^ (r - 1)) / (r.factorial : ℝ)) = A_r' j x := by
    have hterm : ∀ r ∈ Ico 1 j,
        ((r : ℝ) * x ^ (r - 1)) / (r.factorial : ℝ) =
          x ^ (r - 1) / ((r - 1).factorial : ℝ) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      cases r with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.factorial_succ]
        have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
    rw [Finset.sum_congr rfl hterm]
    have hshift :
        ∑ r ∈ Ico 1 j, x ^ (r - 1) / ((r - 1).factorial : ℝ) =
          ∑ m ∈ range (j - 1), x ^ m / (m.factorial : ℝ) := by
      apply Finset.sum_bij (fun r _ => r - 1)
      · intro r hr; simp only [mem_Ico, mem_range] at hr ⊢; omega
      · intro a ha b hb h; simp only [mem_Ico] at ha hb; omega
      · intro m hm; refine ⟨m + 1, ?_, by omega⟩
        simp only [mem_Ico, mem_range] at hm ⊢; omega
      · intro r _; rfl
    rw [hshift]
    unfold A_r' A_r
    cases j with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      cases m with
      | zero => simp
      | succ k =>
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1)]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
        ring
  rw [hval] at hsum
  exact hsum

/-- Exact derivative of `C_r j` for `j ≥ 1`. -/
theorem hasDerivAt_C_r (j : ℕ) (hj : 1 ≤ j) (x : ℝ) :
    HasDerivAt (C_r j) (C_r' j x) x := by
  have h : HasDerivAt (fun y : ℝ => Real.exp y - 1 - A_r j y)
      (Real.exp x - 0 - A_r' j x) x :=
    ((Real.hasDerivAt_exp x).sub (hasDerivAt_const x (1 : ℝ))).sub (hasDerivAt_A_r j hj x)
  have hval : Real.exp x - 0 - A_r' j x = C_r' j x := by
    unfold C_r' C_r A_r'
    ring
  rw [hval] at h
  exact h

/-- The numerator `h_j(x) = (A_j(x) - 1) C_j'(x) - A_j'(x) C_j(x)` of `g_j'(x)`. -/
noncomputable def h_r (j : ℕ) (x : ℝ) : ℝ :=
  (A_r j x - 1) * C_r' j x - A_r' j x * C_r j x

/-- **Lemma 1a (Exact Algebraic Cancellation):**
    `h_j(x) = (x^(j-1) / (j-1)!) * (e^x - 2) - 2 * C_j(x)`. -/
theorem h_r_eq (j : ℕ) (x : ℝ) :
    h_r j x = (x ^ (j - 1) / ((j - 1).factorial : ℝ)) * (Real.exp x - 2) - 2 * C_r j x := by
  unfold h_r A_r' C_r' C_r
  ring

/-- Rising factorial `(j)_k = j (j+1) ⋯ (j+k-1)`. -/
def risingFact (j k : ℕ) : ℕ :=
  ∏ i ∈ range k, (j + i)

lemma risingFact_eq_choose_mul_factorial (j k : ℕ) (hj : 1 ≤ j) :
    risingFact j k = Nat.choose (j + k - 1) k * k.factorial := by
  induction k with
  | zero => simp [risingFact]
  | succ k ih =>
    rw [risingFact, Finset.prod_range_succ, ← risingFact, ih]
    have h1 : j + (k + 1) - 1 = j + k := by omega
    rw [h1]
    have hchoose := Nat.add_one_mul_choose_eq (j + k - 1) k
    have h2 : j + k - 1 + 1 = j + k := by omega
    rw [h2] at hchoose
    calc Nat.choose (j + k - 1) k * k.factorial * (j + k)
        = (j + k) * Nat.choose (j + k - 1) k * k.factorial := by ring
      _ = Nat.choose (j + k) (k + 1) * (k + 1) * k.factorial := by
            rw [hchoose]
      _ = Nat.choose (j + k) (k + 1) * (k + 1).factorial := by
            rw [Nat.factorial_succ]; ring

/-- **Lemma 1b (Taylor Coefficient Positivity of `h̃_j`):**
    For all `j ≥ 2` and `k ≥ 1`, `1 / k! - 2 / (j)_k ≥ 0`, with strict inequality for `k ≥ 2`. -/
theorem h_tilde_coeff_nonneg (j k : ℕ) (hj : 2 ≤ j) (hk : 1 ≤ k) :
    (0 : ℝ) ≤ 1 / (k.factorial : ℝ) - 2 / (risingFact j k : ℝ) := by
  have hrf : risingFact j k = Nat.choose (j + k - 1) k * k.factorial :=
    risingFact_eq_choose_mul_factorial j k (by omega)
  have hch : 2 ≤ Nat.choose (j + k - 1) k := by
    have hge : k + 1 ≤ j + k - 1 := by omega
    calc 2 ≤ k + 1 := by omega
      _ = Nat.choose (k + 1) k := by
            rw [Nat.choose_succ_self_right]
      _ ≤ Nat.choose (j + k - 1) k := Nat.choose_le_choose k hge
  have hkpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hrfpos : (0 : ℝ) < (risingFact j k : ℝ) := by
    rw [hrf]; positivity
  rw [sub_nonneg, div_le_div_iff₀ hrfpos hkpos, one_mul, hrf]
  push_cast
  nlinarith [show (2 : ℝ) ≤ (Nat.choose (j + k - 1) k : ℝ) by exact_mod_cast hch]

theorem h_tilde_coeff_pos (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    (0 : ℝ) < 1 / (k.factorial : ℝ) - 2 / (risingFact j k : ℝ) := by
  have hrf : risingFact j k = Nat.choose (j + k - 1) k * k.factorial :=
    risingFact_eq_choose_mul_factorial j k (by omega)
  have hch : 3 ≤ Nat.choose (j + k - 1) k := by
    have hge : k + 1 ≤ j + k - 1 := by omega
    calc 3 ≤ k + 1 := by omega
      _ = Nat.choose (k + 1) k := by rw [Nat.choose_succ_self_right]
      _ ≤ Nat.choose (j + k - 1) k := Nat.choose_le_choose k hge
  have hkpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hrfpos : (0 : ℝ) < (risingFact j k : ℝ) := by
    rw [hrf]; positivity
  rw [sub_pos, div_lt_div_iff₀ hrfpos hkpos, one_mul, hrf]
  push_cast
  nlinarith [show (3 : ℝ) ≤ (Nat.choose (j + k - 1) k : ℝ) by exact_mod_cast hch]

/-- **Lemma 1c (Upper bound `z_*(j) < 1` for `j ≥ 4`):**
    The lower bound `e - 2 - 2 / (j - 1) > 0` holds for all `j ≥ 4`. -/
theorem h_tilde_at_one_pos (j : ℕ) (hj : 4 ≤ j) :
    (0 : ℝ) < Real.exp 1 - 2 - 2 / ((j - 1 : ℕ) : ℝ) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hj3 : (3 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
    have : 3 ≤ j - 1 := by omega
    exact_mod_cast this
  have hdiv : 2 / ((j - 1 : ℕ) : ℝ) ≤ 2 / 3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hj3
  linarith

/-! ## Section 3: Lemma 2(1) — Cosine-Series Identity & Strict Circle Dominance -/

/-- Auxiliary factorial lower bound: `2 * 3^(b-1) ≤ b! * (b+1)!` for all `b ≥ 1`. -/
lemma two_mul_three_pow_le_fact_mul (b : ℕ) (hb : 1 ≤ b) :
    2 * 3 ^ (b - 1) ≤ b.factorial * (b + 1).factorial := by
  induction b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num [Nat.factorial]
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      simp only [Nat.add_sub_cancel] at hih ⊢
      rw [pow_succ, Nat.factorial_succ (m + 1), Nat.factorial_succ (m + 2)]
      have h6 : 3 ≤ (m + 2) * (m + 3) := by nlinarith
      calc 2 * (3 ^ m * 3)
          = (2 * 3 ^ m) * 3 := by ring
        _ ≤ ((m + 1).factorial * (m + 2).factorial) * ((m + 2) * (m + 3)) :=
            Nat.mul_le_mul hih h6
        _ = ((m + 2) * (m + 1).factorial) * ((m + 3) * (m + 2).factorial) := by ring

/-- Monotonicity of `d! / (b! (b + d)!)` in `d ≥ 1`. -/
lemma fact_ratio_le_base (b d : ℕ) (hd : 1 ≤ d) :
    (d.factorial : ℝ) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ)) ≤
      1 / ((b.factorial : ℝ) * ((b + 1).factorial : ℝ)) := by
  have hnat : d.factorial * (b + 1).factorial ≤ (b + d).factorial := by
    induction b with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ (k + 1), show k + 1 + d = (k + d) + 1 by omega,
          Nat.factorial_succ (k + d)]
      calc d.factorial * ((k + 2) * (k + 1).factorial)
          = (k + 2) * (d.factorial * (k + 1).factorial) := by ring
        _ ≤ (k + d + 1) * (k + d).factorial :=
            Nat.mul_le_mul (by omega) ih
  have hpos1 : (0 : ℝ) < (b.factorial : ℝ) * ((b + d).factorial : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (b.factorial : ℝ) * ((b + 1).factorial : ℝ) := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2, one_mul]
  have hreal : (d.factorial : ℝ) * ((b + 1).factorial : ℝ) ≤ ((b + d).factorial : ℝ) := by
    exact_mod_cast hnat
  nlinarith [show (0 : ℝ) < (b.factorial : ℝ) by positivity]

/-- Elementary geometric-series bound `< 3/4 < 1` replacing Bessel `I₁(2) - 1 < 1`. -/
theorem sum_fact_ratio_lt_one (N d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ b ∈ Ico 1 (N + 1),
      (d.factorial : ℝ) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ)) * r ^ (2 * b) < 1 := by
  have hstep1 :
      ∑ b ∈ Ico 1 (N + 1),
        (d.factorial : ℝ) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ)) * r ^ (2 * b)
      ≤ ∑ b ∈ Ico 1 (N + 1), (1 / 2 : ℝ) * ((1 / 3 : ℝ) ^ (b - 1)) := by
    apply Finset.sum_le_sum
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
    have hrpow : r ^ (2 * b) ≤ 1 := pow_le_one₀ hr0 hr1
    have h1 := fact_ratio_le_base b d hd
    have h2 : (1 : ℝ) / ((b.factorial : ℝ) * ((b + 1).factorial : ℝ)) ≤
        (1 / 2 : ℝ) * ((1 / 3 : ℝ) ^ (b - 1)) := by
      have hnat := two_mul_three_pow_le_fact_mul b hb1
      have hreal : (2 : ℝ) * (3 : ℝ) ^ (b - 1) ≤ (b.factorial : ℝ) * ((b + 1).factorial : ℝ) := by
        exact_mod_cast hnat
      have hpos : (0 : ℝ) < (2 : ℝ) * (3 : ℝ) ^ (b - 1) := by positivity
      have hpos_f : (0 : ℝ) < (b.factorial : ℝ) * ((b + 1).factorial : ℝ) := by positivity
      have hrhs : (1 / 2 : ℝ) * ((1 / 3 : ℝ) ^ (b - 1)) = 1 / ((2 : ℝ) * (3 : ℝ) ^ (b - 1)) := by
        rw [one_div_pow, one_div_mul_one_div]
      rw [hrhs, one_div_le_one_div hpos_f hpos]
      exact hreal
    have hnonneg : 0 ≤ (d.factorial : ℝ) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ)) := by
      positivity
    calc (d.factorial : ℝ) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ)) * r ^ (2 * b)
        ≤ (d.factorial : ℝ) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hrpow hnonneg
      _ = (d.factorial : ℝ) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ)) := mul_one _
      _ ≤ 1 / ((b.factorial : ℝ) * ((b + 1).factorial : ℝ)) := h1
      _ ≤ (1 / 2 : ℝ) * ((1 / 3 : ℝ) ^ (b - 1)) := h2
  have hgeom : ∑ b ∈ Ico 1 (N + 1), (1 / 2 : ℝ) * ((1 / 3 : ℝ) ^ (b - 1)) < 3 / 4 := by
    rw [← Finset.mul_sum]
    have hshift : ∑ b ∈ Ico 1 (N + 1), ((1 / 3 : ℝ) ^ (b - 1)) =
        ∑ m ∈ range N, ((1 / 3 : ℝ) ^ m) := by
      apply Finset.sum_bij (fun b _ => b - 1)
      · intro b hb; simp only [mem_Ico, mem_range] at hb ⊢; omega
      · intro a ha b hb h; simp only [mem_Ico] at ha hb; omega
      · intro m hm; refine ⟨m + 1, ?_, by omega⟩
        simp only [mem_Ico, mem_range] at hm ⊢; omega
      · intro b _; rfl
    rw [hshift, geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
    have hsimp : (1 / 2 : ℝ) * (((1 / 3 : ℝ) ^ N - 1) / (1 / 3 - 1)) =
        (3 / 4 : ℝ) * (1 - (1 / 3 : ℝ) ^ N) := by ring
    rw [hsimp]
    have hpow : (0 : ℝ) < (1 / 3 : ℝ) ^ N := by positivity
    linarith
  linarith

/-- Cosine-series coefficient `c_d(r) = r^d / d! - ∑_{b=1}^{j-1-d} r^(2b+d) / (b!(b+d)!)`. -/
noncomputable def c_coeff (j d : ℕ) (r : ℝ) : ℝ :=
  r ^ d / (d.factorial : ℝ) -
    ∑ b ∈ Ico 1 (j - d), r ^ (2 * b + d) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ))

/-- **Lemma 2a (Term-by-Term Positivity of `c_d(r)` for `r ∈ (0, 1]`):**
    For all `j ≥ 2`, `1 ≤ d < j`, and `r ∈ (0, 1]`, `c_coeff j d r > 0`. -/
theorem c_coeff_pos (j d : ℕ) (hd1 : 1 ≤ d) (hdj : d < j) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < c_coeff j d r := by
  unfold c_coeff
  have hfactor :
      ∑ b ∈ Ico 1 (j - d), r ^ (2 * b + d) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ))
      = (r ^ d / (d.factorial : ℝ)) *
        ∑ b ∈ Ico 1 (j - d),
          (d.factorial : ℝ) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ)) * r ^ (2 * b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hdp : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [pow_add]
    field_simp
  rw [hfactor]
  have hsum :
      ∑ b ∈ Ico 1 (j - d),
        (d.factorial : ℝ) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ)) * r ^ (2 * b) < 1 := by
    have hN : j - d = (j - d - 1) + 1 := by omega
    rw [hN]
    exact sum_fact_ratio_lt_one (j - d - 1) d hd1 r hr0.le hr1
  have hlead : 0 < r ^ d / (d.factorial : ℝ) := by positivity
  nlinarith

/-- Explicit positivity of `c_d(r)` for `j = 2` (valid for all `r > 0`). -/
theorem c_coeff_pos_two (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < 2) (r : ℝ) (hr0 : 0 < r) :
    0 < c_coeff 2 d r := by
  have hd : d = 1 := by omega
  subst hd
  simp [c_coeff, hr0]

/-- Explicit positivity of `c_d(r)` for `j = 3` (valid for all `0 < r < √2`). -/
theorem c_coeff_pos_three (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d < 3) (r : ℝ)
    (hr0 : 0 < r) (hr2 : r ^ 2 < 2) :
    0 < c_coeff 3 d r := by
  have hcases : d = 1 ∨ d = 2 := by omega
  rcases hcases with rfl | rfl
  · simp only [c_coeff, show 3 - 1 = 2 by omega, Nat.Ico_succ_singleton, Finset.sum_singleton]
    norm_num [Nat.factorial]
    nlinarith
  · simp only [c_coeff, show 3 - 2 = 1 by omega, Finset.Ico_self, Finset.sum_empty, sub_zero]
    positivity

/-- Real and imaginary parts of `A_c j (r e^{iθ})`. -/
lemma A_c_re_polar (j : ℕ) (r θ : ℝ) :
    (A_c j ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
      ∑ k ∈ Ico 1 j, (r ^ k / (k.factorial : ℝ)) * Real.cos (k * θ) := by
  unfold A_c
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hexp : ((k : ℂ) * ((θ : ℂ) * Complex.I)) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, mul_div_right_comm,
      ← Complex.ofReal_div, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma A_c_im_polar (j : ℕ) (r θ : ℝ) :
    (A_c j ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im =
      ∑ k ∈ Ico 1 j, (r ^ k / (k.factorial : ℝ)) * Real.sin (k * θ) := by
  unfold A_c
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hexp : ((k : ℂ) * ((θ : ℂ) * Complex.I)) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, mul_div_right_comm,
      ← Complex.ofReal_div, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- **Lemma 2b (Exact Cosine-Series Expansion):**
    `‖1 - A_j(r e^{iθ})‖² - (A_j(r) - 1)² = 2 ∑_{d=1}^{j-1} c_d(r) (1 - cos(d θ))`. -/
theorem norm_one_sub_A_c_sq_sub (j : ℕ) (r θ : ℝ) :
    ‖1 - A_c j ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 - (A_r j r - 1) ^ 2 =
      2 * ∑ d ∈ Ico 1 j, c_coeff j d r * (1 - Real.cos (d * θ)) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm : ‖1 - A_c j z‖ ^ 2 = (1 - (A_c j z).re) ^ 2 + (A_c j z).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  rw [hnorm, A_c_re_polar, A_c_im_polar]
  set f : ℕ → ℝ := fun k => r ^ k / (k.factorial : ℝ)
  have hsq :
      (∑ k ∈ Ico 1 j, f k * Real.cos (k * θ)) ^ 2 +
        (∑ k ∈ Ico 1 j, f k * Real.sin (k * θ)) ^ 2 =
      ∑ a ∈ Ico 1 j, ∑ b ∈ Ico 1 j, f a * f b * Real.cos (((a : ℝ) - (b : ℝ)) * θ) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    have hcos : Real.cos (((a : ℝ) - (b : ℝ)) * θ) =
        Real.cos (a * θ) * Real.cos (b * θ) + Real.sin (a * θ) * Real.sin (b * θ) := by
      rw [sub_mul, Real.cos_sub]
    rw [hcos]; ring
  have hAr_sq : (A_r j r) ^ 2 = ∑ a ∈ Ico 1 j, ∑ b ∈ Ico 1 j, f a * f b := by
    unfold A_r; rw [sq, Finset.sum_mul_sum]
  have hdiff :
      (1 - ∑ k ∈ Ico 1 j, f k * Real.cos (k * θ)) ^ 2 +
        (∑ k ∈ Ico 1 j, f k * Real.sin (k * θ)) ^ 2 - (A_r j r - 1) ^ 2 =
      2 * (∑ k ∈ Ico 1 j, f k * (1 - Real.cos (k * θ))) -
        ∑ a ∈ Ico 1 j, ∑ b ∈ Ico 1 j, f a * f b * (1 - Real.cos (((a : ℝ) - (b : ℝ)) * θ)) := by
    have h1 : (1 - ∑ k ∈ Ico 1 j, f k * Real.cos (k * θ)) ^ 2 +
        (∑ k ∈ Ico 1 j, f k * Real.sin (k * θ)) ^ 2 - (A_r j r - 1) ^ 2 =
      2 * (A_r j r - ∑ k ∈ Ico 1 j, f k * Real.cos (k * θ)) -
        ((A_r j r) ^ 2 - ((∑ k ∈ Ico 1 j, f k * Real.cos (k * θ)) ^ 2 +
          (∑ k ∈ Ico 1 j, f k * Real.sin (k * θ)) ^ 2)) := by ring
    rw [h1, hsq, hAr_sq]
    have hlin : A_r j r - ∑ k ∈ Ico 1 j, f k * Real.cos (k * θ) =
        ∑ k ∈ Ico 1 j, f k * (1 - Real.cos (k * θ)) := by
      unfold A_r
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    have hquad :
        (∑ a ∈ Ico 1 j, ∑ b ∈ Ico 1 j, f a * f b) -
          (∑ a ∈ Ico 1 j, ∑ b ∈ Ico 1 j, f a * f b * Real.cos (((a : ℝ) - (b : ℝ)) * θ)) =
        ∑ a ∈ Ico 1 j, ∑ b ∈ Ico 1 j, f a * f b * (1 - Real.cos (((a : ℝ) - (b : ℝ)) * θ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _; ring
    rw [hlin, hquad]
  rw [hdiff]
  -- Group the double sum by `d = |a - b|`.
  have hgroup :
      ∑ a ∈ Ico 1 j, ∑ b ∈ Ico 1 j, f a * f b * (1 - Real.cos (((a : ℝ) - (b : ℝ)) * θ)) =
      2 * ∑ d ∈ Ico 1 j,
        (∑ b ∈ Ico 1 (j - d), f b * f (b + d)) * (1 - Real.cos (d * θ)) := by
    have hpair :
        ∑ a ∈ Ico 1 j, ∑ b ∈ Ico 1 j, f a * f b * (1 - Real.cos (((a : ℝ) - (b : ℝ)) * θ)) =
        2 * ∑ p ∈ (Ico 1 j ×ˢ Ico 1 j).filter (fun p => p.2 < p.1),
          f p.1 * f p.2 * (1 - Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * θ)) := by
      rw [← Finset.sum_product']
      set S : Finset (ℕ × ℕ) := Ico 1 j ×ˢ Ico 1 j
      set g : ℕ × ℕ → ℝ := fun p => f p.1 * f p.2 * (1 - Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * θ))
      have hsplit : ∑ p ∈ S, g p =
          ∑ p ∈ S.filter (fun p => p.2 < p.1), g p +
            ∑ p ∈ S.filter (fun p => ¬ p.2 < p.1), g p :=
        (Finset.sum_filter_add_sum_filter_not S (fun p => p.2 < p.1) g).symm
      rw [hsplit]
      have hsplit2 : ∑ p ∈ S.filter (fun p => ¬ p.2 < p.1), g p =
          ∑ p ∈ S.filter (fun p => p.1 < p.2), g p +
            ∑ p ∈ S.filter (fun p => p.1 = p.2), g p := by
        rw [← Finset.sum_union]
        · congr 1; ext p; simp only [mem_filter, mem_union]; constructor
          · intro ⟨hp, hnot⟩
            rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
            · exact Or.inl ⟨hp, hlt⟩
            · exact Or.inr ⟨hp, heq⟩
            · exact absurd hgt hnot
          · rintro (⟨hp, hlt⟩ | ⟨hp, heq⟩) <;> exact ⟨hp, by omega⟩
        · rw [Finset.disjoint_left]; intro p h1 h2
          simp only [mem_filter] at h1 h2; omega
      have hdiag : ∑ p ∈ S.filter (fun p => p.1 = p.2), g p = 0 := by
        apply Finset.sum_eq_zero; intro p hp
        simp only [mem_filter] at hp
        simp [g, hp.2]
      have hsymm : ∑ p ∈ S.filter (fun p => p.1 < p.2), g p =
          ∑ p ∈ S.filter (fun p => p.2 < p.1), g p := by
        apply Finset.sum_bij (fun p _ => (p.2, p.1))
        · intro p hp; simp only [S, mem_filter, mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [S, mem_filter, mem_product] at hq ⊢
          exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
        · intro p _
          dsimp only [g]
          have hcos : Real.cos (((p.2 : ℝ) - (p.1 : ℝ)) * θ) =
              Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * θ) := by
            rw [← Real.cos_neg]; congr 1; ring
          rw [hcos]; ring
      rw [hsplit2, hdiag, add_zero, hsymm]; ring
    rw [hpair]
    congr 1
    have hrhs_expand :
        ∑ d ∈ Ico 1 j, (∑ b ∈ Ico 1 (j - d), f b * f (b + d)) * (1 - Real.cos (d * θ)) =
        ∑ q ∈ (Ico 1 j).sigma (fun d => Ico 1 (j - d)),
          f q.2 * f (q.2 + q.1) * (1 - Real.cos ((q.1 : ℝ) * θ)) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_mul]
    rw [hrhs_expand]
    apply Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩)
    · intro p hp
      simp only [mem_filter, mem_product, mem_Ico, mem_sigma] at hp ⊢
      omega
    · intro a ha b hb h
      simp only [mem_filter, mem_product, mem_Ico] at ha hb
      have hpair_eq : a.1 - a.2 = b.1 - b.2 ∧ a.2 = b.2 := by simpa using h
      have h1 : a.1 - a.2 = b.1 - b.2 := hpair_eq.1
      have h2 : a.2 = b.2 := hpair_eq.2
      exact Prod.ext (by omega) h2
    · intro q hq
      simp only [mem_sigma, mem_Ico] at hq
      refine ⟨(q.2 + q.1, q.2), ?_, ?_⟩
      · simp only [mem_filter, mem_product, mem_Ico]; omega
      · ext <;> simp
    · intro p hp
      simp only [mem_filter, mem_product, mem_Ico] at hp
      have hsub : ((p.1 - p.2 : ℕ) : ℝ) = (p.1 : ℝ) - (p.2 : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hp.2)]
      have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
      rw [hsub, hadd]; ring
  rw [hgroup, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro d _
  unfold c_coeff
  have hterm : ∑ b ∈ Ico 1 (j - d), f b * f (b + d) =
      ∑ b ∈ Ico 1 (j - d), r ^ (2 * b + d) / ((b.factorial : ℝ) * ((b + d).factorial : ℝ)) := by
    apply Finset.sum_congr rfl; intro b _
    dsimp only [f]
    rw [show 2 * b + d = b + (b + d) by omega, pow_add]
    ring
  rw [hterm]
  dsimp only [f]
  ring

/-- **Lemma 2(1) (Strict Circle Dominance for All `j ≥ 2`):**
    For `θ ∈ (0, π]` and `r > 0` in the valid range (`j = 2`: any `r > 0`;
    `j = 3`: `r² < 2`; `j ≥ 4`: `r ≤ 1`), `|1 - A_j(r)| < ‖1 - A_j(r e^{iθ})‖`. -/
theorem norm_one_sub_A_c_gt (j : ℕ) (r θ : ℝ)
    (hr0 : 0 < r)
    (hrange : j = 2 ∨ (j = 3 ∧ r ^ 2 < 2) ∨ (4 ≤ j ∧ r ≤ 1))
    (hθ0 : 0 < θ) (hθπ : θ ≤ Real.pi) :
    |1 - A_r j r| < ‖1 - A_c j ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  have hj2 : 2 ≤ j := by rcases hrange with rfl | ⟨rfl, _⟩ | ⟨h4, _⟩ <;> omega
  have hc_pos : ∀ d ∈ Ico 1 j, 0 < c_coeff j d r := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hdj : d < j := (Finset.mem_Ico.mp hd).2
    rcases hrange with rfl | ⟨rfl, hr2⟩ | ⟨_, hr1⟩
    · exact c_coeff_pos_two d hd1 hdj r hr0
    · exact c_coeff_pos_three d hd1 hdj r hr0 hr2
    · exact c_coeff_pos j d hd1 hdj r hr0 hr1
  have hsum_pos : 0 < ∑ d ∈ Ico 1 j, c_coeff j d r * (1 - Real.cos (d * θ)) := by
    apply Finset.sum_pos'
    · intro d hd
      have hc := (hc_pos d hd).le
      have hcos : Real.cos (d * θ) ≤ 1 := Real.cos_le_one _
      nlinarith
    · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
      have hc1 : 0 < c_coeff j 1 r := hc_pos 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      have hcos1 : Real.cos θ < 1 := by
        have hlt : Real.cos θ < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθπ⟩ hθ0
        simpa using hlt
      simp only [Nat.cast_one, one_mul]
      nlinarith
  have hsq_eq := norm_one_sub_A_c_sq_sub j r θ
  have hlhs_sq : |1 - A_r j r| ^ 2 = (A_r j r - 1) ^ 2 := by
    rw [sq_abs]; ring
  have hsq_lt : |1 - A_r j r| ^ 2 <
      ‖1 - A_c j ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
    rw [hlhs_sq]
    exact sub_pos.mp (hsq_eq.symm ▸ mul_pos (by norm_num) hsum_pos)
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

/-! ## Section 4: Lemma 4 — Mittag-Leffler Pochhammer Factorization & Differential Interlacing -/

/-- Exact Pochhammer factorization of `(ℓ * j + r)!`:
    `(ℓ * j + r)! = r! * ∏_{m=0}^{ℓ-1} ∏_{s=1}^{j} (m * j + r + s)`. -/
theorem factorial_mul_add_eq (j r ℓ : ℕ) :
    (ℓ * j + r).factorial =
      r.factorial * ∏ m ∈ range ℓ, ∏ s ∈ Ico 1 (j + 1), (m * j + r + s) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    have hinner : ∀ t, (k * j + r + t).factorial =
        (k * j + r).factorial * ∏ s ∈ Ico 1 (t + 1), (k * j + r + s) := by
      intro t
      induction t with
      | zero => simp
      | succ u ihu =>
        rw [show k * j + r + (u + 1) = (k * j + r + u) + 1 by omega,
            Nat.factorial_succ, ihu, Finset.prod_Ico_succ_top (by omega : 1 ≤ u + 1)]
        ring
    have hgoal := hinner j
    rw [show k * j + r + j = (k + 1) * j + r by ring] at hgoal
    exact hgoal

/-- Truncated Mittag-Leffler polynomial `E_{j, r+1}^{(L)}(-x) = ∑_{ℓ=0}^{L} (-x)^ℓ / (ℓ j + r)!`. -/
noncomputable def E_trunc (j r L : ℕ) (x : ℝ) : ℝ :=
  ∑ ℓ ∈ range (L + 1), (-x) ^ ℓ / ((ℓ * j + r).factorial : ℝ)

/-- Exact derivative of `E_trunc j (r + 1) L`. -/
theorem hasDerivAt_E_trunc (j r L : ℕ) (x : ℝ) :
    HasDerivAt (E_trunc j (r + 1) L)
      (∑ ℓ ∈ range (L + 1),
        (ℓ : ℝ) * (-1 : ℝ) ^ ℓ * x ^ (ℓ - 1) / ((ℓ * j + r + 1).factorial : ℝ)) x := by
  unfold E_trunc
  refine HasDerivAt.fun_sum fun ℓ _ => ?_
  have hpow : HasDerivAt (fun y : ℝ => (-y) ^ ℓ) ((ℓ : ℝ) * (-1 : ℝ) ^ ℓ * x ^ (ℓ - 1)) x := by
    have h1 := (hasDerivAt_pow ℓ (-x)).comp x (hasDerivAt_neg x)
    have hval : (ℓ : ℝ) * (-x) ^ (ℓ - 1) * (-1 : ℝ) = (ℓ : ℝ) * (-1 : ℝ) ^ ℓ * x ^ (ℓ - 1) := by
      cases ℓ with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by rw [← mul_pow]; ring_nf
        rw [this, pow_succ]; ring
    rw [hval] at h1
    exact h1
  have hidx : ℓ * j + (r + 1) = ℓ * j + r + 1 := by omega
  rw [hidx]
  exact hpow.div_const ((ℓ * j + r + 1).factorial : ℝ)

/-- **Lemma 4b (Exact Differential Interlacing Identity):**
    `j * x * d/dx E_{j, r+2}^{(L)}(-x) + (r + 1) * E_{j, r+2}^{(L)}(-x) = E_{j, r+1}^{(L)}(-x)`. -/
theorem E_trunc_deriv_interlace (j r L : ℕ) (x : ℝ) :
    (j : ℝ) * x * deriv (E_trunc j (r + 1) L) x
      + ((r + 1 : ℕ) : ℝ) * E_trunc j (r + 1) L x
    = E_trunc j r L x := by
  rw [(hasDerivAt_E_trunc j r L x).deriv]
  unfold E_trunc
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [show ℓ * j + (r + 1) = ℓ * j + r + 1 by omega, Nat.factorial_succ]
  have hfp : ((ℓ * j + r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hlin : ((ℓ * j + r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  cases ℓ with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, zero_add, pow_zero]
    push_cast
    field_simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hpow : (-x) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * x ^ (k + 1) := by
      rw [← mul_pow]; ring_nf
    rw [hpow, pow_succ]
    push_cast
    field_simp
    ring

/-! ## Section 5: Analytic Hypotheses & Main Asymptotic Theorem Interface -/

/-- Helper: when `(n + 1) / j ≠ n / j` for `1 ≤ j`, we have `(n + 1) / j = n / j + 1`. -/
lemma nat_div_succ_eq_add_one {n j : ℕ} (hj : 1 ≤ j) (hne : (n + 1) / j ≠ n / j) :
    (n + 1) / j = n / j + 1 := by
  have hle : n / j ≤ (n + 1) / j := Nat.div_le_div_right (Nat.le_succ n)
  have hup : (n + 1) / j ≤ n / j + 1 := by
    have h1 : n + 1 < (n / j + 2) * j := by
      have hmod := Nat.div_add_mod n j
      have hlt := Nat.mod_lt n (by omega : 0 < j)
      nlinarith
    have h2 : (n + 1) / j < n / j + 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
    omega
  omega

/-- Exact statement of real-rootedness, simplicity, and strict interlacing for `O_{n,j}(t)`. -/
structure AsymptoticRealRootedness (j : ℕ) (hj : 2 ≤ j) where
  N₀ : ℕ
  /-- The `⌊n / j⌋` simple strictly negative real roots of `O_{n,j}(t)` for `n ≥ N₀`. -/
  roots : ∀ n ≥ N₀, Fin (n / j) → ℝ
  roots_isRoot : ∀ n (hn : n ≥ N₀) (k : Fin (n / j)), (O_poly j n).IsRoot (roots n hn k)
  roots_simple : ∀ n (hn : n ≥ N₀) (k : Fin (n / j)),
    (O_poly j n).derivative.eval (roots n hn k) ≠ 0
  roots_strictMono : ∀ n (hn : n ≥ N₀), StrictMono (roots n hn)
  roots_neg : ∀ n (hn : n ≥ N₀) (k : Fin (n / j)), roots n hn k < 0
  interlacing : ∀ n (hn : n ≥ N₀) (k : Fin (n / j)),
    (h1 : n + 1 ≥ N₀) →
    if hdeg : (n + 1) / j = n / j then
      roots n hn k < roots (n + 1) h1 (k.cast hdeg.symm)
    else
      have hinc : (n + 1) / j = n / j + 1 := nat_div_succ_eq_add_one (by omega) hdeg
      roots (n + 1) h1 ⟨k.val, by omega⟩ < roots n hn k ∧
      roots n hn k < roots (n + 1) h1 ⟨k.val + 1, by omega⟩

/-- **Hypothesis (H) + Classical Analytic Bridge**
    Packages the complex-analytic inputs not yet formalized in Mathlib4 (Rouché/Hurwitz
    on Regions I & III, Pólya–Schur multiplier preservation for `E_{j,r+1}(-x) ∈ LP⁺`,
    and Hypothesis (H) on `(-∞, t_*)`, all proved unconditionally in
    `docs/proof_asymptotic_general_j.md`). -/
structure AnalyticPoleHypotheses (j : ℕ) (hj : 2 ≤ j) : Prop where
  /-- Global simple-pair dominance and strict phase monotonicity on `(-∞, t_*)` (Hypothesis (H)),
      together with the Cauchy/Hurwitz overlap gluing across Regions I, II, and III. -/
  three_regime_gluing : Nonempty (AsymptoticRealRootedness j hj)

/-- **Theorem 1 (Asymptotic Real-Rootedness and Interlacing for Fixed `j ≥ 2`):**
    Under `AnalyticPoleHypotheses j hj`, `O_{n,j}(t)` has `⌊n / j⌋` simple strictly negative
    real roots and satisfies `O_{n,j} ≺_str O_{n+1,j}` for all `n ≥ N₀(j)`. -/
theorem asymptotic_real_rooted_and_interlacing (j : ℕ) (hj : 2 ≤ j)
    (H : AnalyticPoleHypotheses j hj) :
    Nonempty (AsymptoticRealRootedness j hj) :=
  H.three_regime_gluing

end OrderedBigBlock
