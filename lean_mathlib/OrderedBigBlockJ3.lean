/-
  OrderedBigBlockJ3.lean
  Complete Lean 4 + Mathlib4 formalization of the j = 3 Wronskian identities
  from `proof_j3_j4.md`, including the all-n closed-form proof of Lemma 2.3 (Step C)
  that closes the finite-n gap in Theorem 1 (j = 3, y = 0).

  Target: Lean 4.36.0 + Mathlib4 (v4.36.0).

  Proved with zero `sorry`s and zero `axiom`s:
  - Section 1: Polynomial Wronskian `W(f, g) = f' * g - f * g'` (bilinearity, skewness,
    `W(X * f, f) = f^2`, and antisymmetrization `double_sum_W_eq`).
  - Section 2: Eliminated recurrence for `j = 3` (`O3 y n`, `qtilde3 y n k`, `q3 y n k`)
    and exact 2-step expansions.
  - Section 3: Lemma 2.1 (Step A — exact 2-step Wronskian identity for all `n ≥ 4`, `2 ≤ k ≤ n`).
  - Section 4: Lemma 2.2 (Step B — exact identity for `W(O_{n+1}, O_{n-1})`).
  - Section 5: Lemma 2.3 (Step C — complete closed-form all-`n` identity for all `n ≥ 4`, `y ∈ ℝ`,
    proving every `W(q_{n-1,b}, q_{n-1,a})` cross-term cancels identically and every remaining
    coefficient is manifestly nonnegative for `y ≥ 0`).
  - Section 6: Theorem 1 Step D (`y = 0`), Theorem 2.1 (`W(O_4, O_3) = 30 + 18y - 6y²`),
    and Theorem 2.2 (exact Step D reduction at `y = 1` for all `n ≥ 4`).
-/

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators
open Finset Polynomial

namespace OrderedBigBlockJ3

/-! ## Section 1: Polynomial Wronskian Algebra -/

/-- Polynomial Wronskian `W(f, g) = f' * g - f * g'`.
    With this convention, `g ≺_str f` corresponds to `W(f, g) > 0` on `ℝ`. -/
noncomputable def W (f g : Polynomial ℝ) : Polynomial ℝ :=
  f.derivative * g - f * g.derivative

@[simp] lemma W_self (f : Polynomial ℝ) : W f f = 0 := by
  unfold W; ring

lemma W_skew (f g : Polynomial ℝ) : W f g = -W g f := by
  unfold W; ring

@[simp] lemma W_zero_left (g : Polynomial ℝ) : W 0 g = 0 := by
  unfold W; simp

@[simp] lemma W_zero_right (f : Polynomial ℝ) : W f 0 = 0 := by
  unfold W; simp

lemma W_add_left (f₁ f₂ g : Polynomial ℝ) : W (f₁ + f₂) g = W f₁ g + W f₂ g := by
  unfold W; simp [derivative_add]; ring

lemma W_add_right (f g₁ g₂ : Polynomial ℝ) : W f (g₁ + g₂) = W f g₁ + W f g₂ := by
  unfold W; simp [derivative_add]; ring

lemma W_sub_left (f₁ f₂ g : Polynomial ℝ) : W (f₁ - f₂) g = W f₁ g - W f₂ g := by
  unfold W; simp [derivative_sub]; ring

lemma W_sub_right (f g₁ g₂ : Polynomial ℝ) : W f (g₁ - g₂) = W f g₁ - W f g₂ := by
  unfold W; simp [derivative_sub]; ring

lemma W_C_mul_left (c : ℝ) (f g : Polynomial ℝ) : W (C c * f) g = C c * W f g := by
  unfold W; simp; ring

lemma W_C_mul_right (c : ℝ) (f g : Polynomial ℝ) : W f (C c * g) = C c * W f g := by
  unfold W; simp; ring

lemma W_sum_left {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (g : Polynomial ℝ) :
    W (∑ i ∈ s, f i) g = ∑ i ∈ s, W (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, W_add_left, ih, Finset.sum_insert ha]

lemma W_sum_right {ι : Type*} (s : Finset ι) (f : Polynomial ℝ) (g : ι → Polynomial ℝ) :
    W f (∑ i ∈ s, g i) = ∑ i ∈ s, W f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, W_add_right, ih, Finset.sum_insert ha]

lemma W_X_mul_self (f : Polynomial ℝ) : W (X * f) f = f ^ 2 := by
  unfold W
  simp [derivative_mul, derivative_X]
  ring

/-- Antisymmetrization of a bilinear Wronskian double sum over `s × s`:
    `∑_{a ∈ s} ∑_{b ∈ s} c(a, b) W(f a, f b) = ∑_{a < b} (c(a, b) - c(b, a)) W(f a, f b)`. -/
lemma double_sum_W_antisym (s : Finset ℕ) (c : ℕ → ℕ → ℝ) (f : ℕ → Polynomial ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, C (c a b) * W (f a) (f b) =
      ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 < p.2),
        C (c p.1 p.2 - c p.2 p.1) * W (f p.1) (f p.2) := by
  rw [← Finset.sum_product']
  set S : Finset (ℕ × ℕ) := s ×ˢ s
  set g : ℕ × ℕ → Polynomial ℝ := fun p => C (c p.1 p.2) * W (f p.1) (f p.2)
  have hsplit1 : ∑ p ∈ S, g p =
      ∑ p ∈ S.filter (fun p => p.1 < p.2), g p +
        ∑ p ∈ S.filter (fun p => ¬ p.1 < p.2), g p :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 < p.2) g).symm
  rw [hsplit1]
  have hsplit2 : ∑ p ∈ S.filter (fun p => ¬ p.1 < p.2), g p =
      ∑ p ∈ S.filter (fun p => p.2 < p.1), g p +
        ∑ p ∈ S.filter (fun p => p.1 = p.2), g p := by
    rw [← Finset.sum_union]
    · congr 1; ext p; simp only [mem_filter, mem_union]; constructor
      · intro ⟨hp, hnot⟩
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact absurd hlt hnot
        · exact Or.inr ⟨hp, heq⟩
        · exact Or.inl ⟨hp, hgt⟩
      · rintro (⟨hp, hgt⟩ | ⟨hp, heq⟩) <;> exact ⟨hp, by omega⟩
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [mem_filter] at h1 h2; omega
  have hdiag : ∑ p ∈ S.filter (fun p => p.1 = p.2), g p = 0 := by
    apply Finset.sum_eq_zero; intro p hp
    simp only [mem_filter] at hp
    simp [g, hp.2]
  have hswap : ∑ p ∈ S.filter (fun p => p.2 < p.1), g p =
      ∑ p ∈ S.filter (fun p => p.1 < p.2), -(C (c p.2 p.1) * W (f p.1) (f p.2)) := by
    apply Finset.sum_bij (fun p _ => (p.2, p.1))
    · intro p hp; simp only [S, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [S, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro p _
      dsimp only [g]
      rw [W_skew (f p.1) (f p.2), mul_neg]
  rw [hsplit2, hdiag, add_zero, hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  dsimp only [g]
  rw [map_sub, sub_mul]; ring

/-! ## Section 2: General `j = 3` Eliminated Recurrence & 2-Step Expansions -/

/-- Mutually defined `(O_n, qtilde_{n, k})` for `j = 3` with 2-block weight `y`. -/
noncomputable def state3 (y : ℝ) : ℕ → Polynomial ℝ × (ℕ → Polynomial ℝ)
  | 0 => (1, fun _ => 0)
  | 1 => (1, fun _ => 0)
  | n + 2 =>
      let prev := state3 y (n + 1)
      let prev2 := state3 y n
      let qt : ℕ → Polynomial ℝ := fun k =>
        if 2 ≤ k ∧ k ≤ n + 2 then
          C ((k - 1 : ℕ) : ℝ) * prev2.1 + ∑ i ∈ Ico 2 k, prev.2 i
        else 0
      let O_next : Polynomial ℝ :=
        C ((n + 2 : ℕ) : ℝ) * prev.1
          + C (y * (((n + 2).choose 2 : ℕ) : ℝ)) * prev2.1
          + X * ∑ i ∈ Ico 2 (n + 2), C ((n + 2 - i : ℕ) : ℝ) * prev.2 i
      (O_next, qt)

/-- The `j = 3` ordered big-block polynomial `O_{n,3}(y, t)`. -/
noncomputable def O3 (y : ℝ) (n : ℕ) : Polynomial ℝ := (state3 y n).1

/-- The refined polynomial `q̃_{n, k}(y, t)` for `2 ≤ k ≤ n`. -/
noncomputable def qtilde3 (y : ℝ) (n k : ℕ) : Polynomial ℝ := (state3 y n).2 k

/-- `q_{n, k}(y, t) = t * q̃_{n, k}(y, t)`. -/
noncomputable def q3 (y : ℝ) (n k : ℕ) : Polynomial ℝ := X * qtilde3 y n k

lemma O3_zero (y : ℝ) : O3 y 0 = 1 := rfl
lemma O3_one (y : ℝ) : O3 y 1 = 1 := rfl
lemma qtilde3_zero (y : ℝ) (k : ℕ) : qtilde3 y 0 k = 0 := rfl
lemma qtilde3_one (y : ℝ) (k : ℕ) : qtilde3 y 1 k = 0 := rfl

lemma qtilde3_succ (y : ℝ) (n k : ℕ) (hn : 1 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) :
    qtilde3 y (n + 1) k =
      C ((k - 1 : ℕ) : ℝ) * O3 y (n - 1) + ∑ i ∈ Ico 2 k, qtilde3 y n i := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [qtilde3, O3, state3, Nat.add_sub_cancel]
    simp only [hk2, hkn, and_self, ↓reduceIte]

lemma q3_succ (y : ℝ) (n k : ℕ) (hn : 1 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) :
    q3 y (n + 1) k =
      C ((k - 1 : ℕ) : ℝ) * (X * O3 y (n - 1)) + ∑ i ∈ Ico 2 k, q3 y n i := by
  unfold q3
  rw [qtilde3_succ y n k hn hk2 hkn, mul_add, Finset.mul_sum]
  congr 1
  ring

lemma O3_succ (y : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    O3 y (n + 1) =
      C ((n + 1 : ℕ) : ℝ) * O3 y n
        + C (y * (((n + 1).choose 2 : ℕ) : ℝ)) * O3 y (n - 1)
        + ∑ i ∈ Ico 2 (n + 1), C ((n + 1 - i : ℕ) : ℝ) * q3 y n i := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [O3, q3, qtilde3, state3, Nat.add_sub_cancel]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-! ### Elementary Combinatorial Sum Identities (over `ℝ`) -/

lemma sum_Ico_sub_one (k : ℕ) (hk : 2 ≤ k) :
    ∑ i ∈ Ico 2 k, ((i - 1 : ℕ) : ℝ) = ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : 2 ≤ m
    · rw [Finset.sum_Ico_succ_top hm, ih hm]
      have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
      rw [h1]
      push_cast
      ring
    · have hm1 : m = 1 := by omega
      subst hm1
      simp

lemma sum_Ico_sq_sub_one (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Ico 2 (n + 1), (((k - 1 : ℕ) : ℝ) ^ 2) =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 1 ≤ m
    · rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 1), ih hm]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
    · have hm0 : m = 0 := by omega
      subst hm0
      simp

lemma sum_Ico_linear_shift (n a : ℕ) (ha : a ≤ n) :
    ∑ k ∈ Ico (a + 1) (n + 1), ((k - 1 : ℕ) : ℝ) =
      ((n : ℝ) - a) * ((n : ℝ) + a - 1) / 2 := by
  induction n with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [Finset.sum_Ico_succ_top (by omega : a + 1 ≤ m + 1), ih ham]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
    · have ham1 : a = m + 1 := by omega
      subst ham1
      simp

lemma sum_Ico_rev_linear (n a : ℕ) (ha : a ≤ n) :
    ∑ k ∈ Ico (a + 1) (n + 1), ((n + 1 - k : ℕ) : ℝ) =
      ((n : ℝ) + 1 - a) * ((n : ℝ) - a) / 2 := by
  induction n with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [Finset.sum_Ico_succ_top (by omega : a + 1 ≤ m + 1)]
      have hterm : ∀ k ∈ Ico (a + 1) (m + 1),
          ((m + 1 + 1 - k : ℕ) : ℝ) = ((m + 1 - k : ℕ) : ℝ) + 1 := by
        intro k hk
        have hkm : k ≤ m + 1 := (Finset.mem_Ico.mp hk).2.le
        rw [show m + 1 + 1 - k = (m + 1 - k) + 1 by omega]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih ham]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have hsub1 : ((m + 1 - (a + 1) : ℕ) : ℝ) = (m : ℝ) - a := by
        rw [show m + 1 - (a + 1) = m - a by omega, Nat.cast_sub ham]
      have hsub2 : ((m + 1 + 1 - (m + 1) : ℕ) : ℝ) = 1 := by
        rw [show m + 1 + 1 - (m + 1) = 1 by omega]; simp
      rw [hsub1, hsub2]
      push_cast
      ring
    · have ham1 : a = m + 1 := by omega
      subst ham1
      simp

lemma sum_Ico_mul_rev (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Ico 2 (n + 1), ((n + 1 - k : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) =
      ((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) / 6 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 1 ≤ m
    · rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 1)]
      have hterm : ∀ k ∈ Ico 2 (m + 1),
          ((m + 1 + 1 - k : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) =
            ((m + 1 - k : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) := by
        intro k hk
        have hkm : k ≤ m + 1 := (Finset.mem_Ico.mp hk).2.le
        rw [show m + 1 + 1 - k = (m + 1 - k) + 1 by omega]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih hm]
      have hlin : ∑ k ∈ Ico 2 (m + 1), ((k - 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
        rw [sum_Ico_sub_one (m + 1) (by omega)]
        push_cast; ring
      have htop : ((m + 1 + 1 - (m + 1) : ℕ) : ℝ) = 1 := by
        rw [show m + 1 + 1 - (m + 1) = 1 by omega]; simp
      rw [hlin, htop]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
    · have hm0 : m = 0 := by omega
      subst hm0
      simp

lemma choose_two_cast (n : ℕ) : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

/-- Weighted double-sum exchange:
    `∑_{i=2}^{k-1} c(i) • ∑_{a=2}^{i-1} f(a) = ∑_{a=2}^{k-2} (∑_{i=a+1}^{k-1} c(i)) • f(a)`. -/
lemma sum_Ico_weighted_sum_Ico {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (k : ℕ) (c : ℕ → ℝ) (f : ℕ → M) :
    ∑ i ∈ Ico 2 k, c i • ∑ a ∈ Ico 2 i, f a =
      ∑ a ∈ Ico 2 (k - 1), (∑ i ∈ Ico (a + 1) k, c i) • f a := by
  induction k with
  | zero => simp
  | succ m ih =>
    by_cases hm : 2 ≤ m
    · rw [Finset.sum_Ico_succ_top hm, ih]
      simp only [Nat.add_sub_cancel]
      have hm1 : m = (m - 1) + 1 := by omega
      have hge : 2 ≤ m - 1 ∨ m = 2 := by omega
      rcases hge with h2 | rfl
      · conv_rhs => rw [hm1, Finset.sum_Ico_succ_top h2]
        conv_lhs => rhs; rw [Finset.smul_sum, hm1, Finset.sum_Ico_succ_top h2]
        rw [← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro a ha
          have ham : a + 1 ≤ m := by have := (Finset.mem_Ico.mp ha).2; omega
          rw [show m - 1 + 1 = m by omega, Finset.sum_Ico_succ_top ham, add_smul]
        · rw [show m - 1 + 1 = m by omega, Nat.Ico_succ_singleton, Finset.sum_singleton]
      · simp
    · have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> simp

/-- Unweighted specialization of `sum_Ico_weighted_sum_Ico`. -/
lemma sum_Ico_sum_Ico_eq {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (k : ℕ) (f : ℕ → M) :
    ∑ i ∈ Ico 2 k, ∑ a ∈ Ico 2 i, f a =
      ∑ a ∈ Ico 2 (k - 1), ((k - 1 - a : ℕ) : ℝ) • f a := by
  have h := sum_Ico_weighted_sum_Ico k (fun _ => (1 : ℝ)) f
  simp only [one_smul, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h
  rw [h]
  apply Finset.sum_congr rfl; intro a _
  rw [show k - (a + 1) = k - 1 - a by omega]

/-- Exact 2-step expansion of `q̃_{n+1, k}` for `n ≥ 2` and `2 ≤ k ≤ n + 1`. -/
lemma qtilde3_two_step (y : ℝ) (n k : ℕ) (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) :
    qtilde3 y (n + 1) k =
      C ((k - 1 : ℕ) : ℝ) * O3 y (n - 1)
        + C (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2) * O3 y (n - 2)
        + ∑ a ∈ Ico 2 (k - 1), C ((k - 1 - a : ℕ) : ℝ) * qtilde3 y (n - 1) a := by
  rw [qtilde3_succ y n k (by omega) hk2 hkn]
  have hinner : ∑ i ∈ Ico 2 k, qtilde3 y n i =
      ∑ i ∈ Ico 2 k, (C ((i - 1 : ℕ) : ℝ) * O3 y (n - 2) +
        ∑ a ∈ Ico 2 i, qtilde3 y (n - 1) a) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
    have hin : i ≤ n := by have := (Finset.mem_Ico.mp hi).2; omega
    have h := qtilde3_succ y (n - 1) i (by omega) hi2 (by omega)
    rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at h
    exact h
  rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, sum_Ico_sub_one k hk2]
  rw [sum_Ico_sum_Ico_eq k (fun a => qtilde3 y (n - 1) a)]
  have hsmul : ∑ a ∈ Ico 2 (k - 1), ((k - 1 - a : ℕ) : ℝ) • qtilde3 y (n - 1) a =
      ∑ a ∈ Ico 2 (k - 1), C ((k - 1 - a : ℕ) : ℝ) * qtilde3 y (n - 1) a := by
    apply Finset.sum_congr rfl; intro a _; rw [Polynomial.smul_eq_C_mul]
  rw [hsmul, add_assoc]

/-- Exact 2-step expansion of `q_{n+1, n+1}` for `n ≥ 2`. -/
lemma q3_top_two_step (y : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    q3 y (n + 1) (n + 1) =
      C (n : ℝ) * (X * O3 y (n - 1))
        + C ((n : ℝ) * ((n : ℝ) - 1) / 2) * (X * O3 y (n - 2))
        + ∑ a ∈ Ico 2 n, C ((n - a : ℕ) : ℝ) * q3 y (n - 1) a := by
  unfold q3
  rw [qtilde3_two_step y n (n + 1) hn (by omega) le_rfl]
  simp only [Nat.add_sub_cancel]
  rw [mul_add, mul_add, Finset.mul_sum]
  have hc : (((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) - 2) / 2 =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by push_cast; ring
  rw [hc]
  congr 1
  · congr 1 <;> ring
  · apply Finset.sum_congr rfl; intro a _; ring

/-- Exact 2-step expansion of `O_{n+1}` in terms of level `n - 1` for `n ≥ 2`. -/
lemma O3_two_step (y : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    O3 y (n + 1) =
      C ((n : ℝ) * ((n : ℝ) + 1) + y * (((n : ℝ) + 1) * (n : ℝ) / 2)) * O3 y (n - 1)
        + C (((n : ℝ) + 1) * y * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * O3 y (n - 2)
        + C (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) / 6) * (X * O3 y (n - 2))
        + ∑ a ∈ Ico 2 n,
            C (((n : ℝ) + 1) * ((n : ℝ) - a) + ((n : ℝ) + 1 - a) * ((n : ℝ) - a) / 2) *
              q3 y (n - 1) a := by
  rw [O3_succ y n (by omega)]
  have hOn := O3_succ y (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hOn
  rw [hOn]
  have hqsum :
      ∑ i ∈ Ico 2 (n + 1), C ((n + 1 - i : ℕ) : ℝ) * q3 y n i =
      C (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) / 6) * (X * O3 y (n - 2))
        + ∑ a ∈ Ico 2 n, C (((n : ℝ) + 1 - a) * ((n : ℝ) - a) / 2) * q3 y (n - 1) a := by
    have hterm : ∀ i ∈ Ico 2 (n + 1),
        C ((n + 1 - i : ℕ) : ℝ) * q3 y n i =
          C (((n + 1 - i : ℕ) : ℝ) * ((i - 1 : ℕ) : ℝ)) * (X * O3 y (n - 2))
            + ((n + 1 - i : ℕ) : ℝ) • ∑ a ∈ Ico 2 i, q3 y (n - 1) a := by
      intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hin : i ≤ n := by have := (Finset.mem_Ico.mp hi).2; omega
      have hqi := q3_succ y (n - 1) i (by omega) hi2 (by omega)
      rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hqi
      rw [hqi, mul_add, ← mul_assoc, ← map_mul, Polynomial.smul_eq_C_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
      sum_Ico_mul_rev n (by omega),
      sum_Ico_weighted_sum_Ico (n + 1) (fun i => ((n + 1 - i : ℕ) : ℝ)) (fun a => q3 y (n - 1) a)]
    simp only [Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl; intro a ha
    have han : a ≤ n := (Finset.mem_Ico.mp ha).2.le
    rw [sum_Ico_rev_linear n a han, Polynomial.smul_eq_C_mul]
  rw [hqsum, choose_two_cast (n + 1), choose_two_cast n]
  rw [mul_add, mul_add, Finset.mul_sum]
  have hcomb :
      (∑ i ∈ Ico 2 n, C ((n + 1 : ℕ) : ℝ) * (C ((n - i : ℕ) : ℝ) * q3 y (n - 1) i))
        + ∑ a ∈ Ico 2 n, C (((n : ℝ) + 1 - a) * ((n : ℝ) - a) / 2) * q3 y (n - 1) a =
      ∑ a ∈ Ico 2 n,
        C (((n : ℝ) + 1) * ((n : ℝ) - a) + ((n : ℝ) + 1 - a) * ((n : ℝ) - a) / 2) *
          q3 y (n - 1) a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a ha
    have han : a ≤ n := (Finset.mem_Ico.mp ha).2.le
    rw [← mul_assoc, ← map_mul, ← add_mul, ← map_add, Nat.cast_sub han]
    push_cast; rfl
  have hO1 :
      C ((n + 1 : ℕ) : ℝ) * (C (n : ℝ) * O3 y (n - 1))
        + C (y * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2)) * O3 y (n - 1) =
      C ((n : ℝ) * ((n : ℝ) + 1) + y * (((n : ℝ) + 1) * (n : ℝ) / 2)) * O3 y (n - 1) := by
    rw [← mul_assoc, ← map_mul, ← add_mul, ← map_add]
    push_cast; congr 2; ring
  have hO2 :
      C ((n + 1 : ℕ) : ℝ) * (C (y * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * O3 y (n - 2)) =
      C (((n : ℝ) + 1) * y * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * O3 y (n - 2) := by
    rw [← mul_assoc, ← map_mul]; push_cast; congr 2; ring
  linear_combination hO1 + hO2 + hcomb

/-! ## Section 3: Lemma 2.1 — Exact 2-Step Identity for Step A -/

/-- **Lemma 2.1 (`k = 2`):** `W(q̃_{n+1, 2}, q̃_{n+1, 3}) = W(O_{n-1}, O_{n-2})`. -/
theorem lemma_2_1_k2 (y : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    W (qtilde3 y (n + 1) 2) (qtilde3 y (n + 1) 3) = W (O3 y (n - 1)) (O3 y (n - 2)) := by
  have h2 := qtilde3_two_step y n 2 hn (by omega) (by omega)
  have h3 := qtilde3_two_step y n 3 hn (by omega) (by omega)
  simp only [show (2 : ℕ) - 1 = 1 by omega, show (3 : ℕ) - 1 = 2 by omega,
    Finset.Ico_self, Finset.sum_empty, add_zero] at h2 h3
  have h2' : qtilde3 y (n + 1) 2 = O3 y (n - 1) := by rw [h2]; norm_num
  have h3' : qtilde3 y (n + 1) 3 = C 2 * O3 y (n - 1) + O3 y (n - 2) := by rw [h3]; norm_num
  rw [h2', h3', W_add_right, W_C_mul_right, W_self, mul_zero, zero_add]

/-- **Lemma 2.1 (`k = 3`):**
    `W(q̃_{n+1, 3}, q̃_{n+1, 4}) = W(O_{n-2}, q̃_{n-1, 2}) + 2 W(O_{n-1}, q̃_{n-1, 2}) + 3 W(O_{n-1}, O_{n-2})`. -/
theorem lemma_2_1_k3 (y : ℝ) (n : ℕ) (hn : 3 ≤ n) :
    W (qtilde3 y (n + 1) 3) (qtilde3 y (n + 1) 4) =
      W (O3 y (n - 2)) (qtilde3 y (n - 1) 2)
        + C 2 * W (O3 y (n - 1)) (qtilde3 y (n - 1) 2)
        + C 3 * W (O3 y (n - 1)) (O3 y (n - 2)) := by
  have h3 := qtilde3_two_step y n 3 (by omega) (by omega) (by omega)
  have h4 := qtilde3_two_step y n 4 (by omega) (by omega) (by omega)
  have h3' : qtilde3 y (n + 1) 3 = C 2 * O3 y (n - 1) + O3 y (n - 2) := by rw [h3]; norm_num
  have h4' : qtilde3 y (n + 1) 4 = C 3 * O3 y (n - 1) + C 3 * O3 y (n - 2) + qtilde3 y (n - 1) 2 := by
    rw [h4, show (4 : ℕ) - 1 = 3 by omega, Nat.Ico_succ_singleton, Finset.sum_singleton]
    norm_num
  rw [h3', h4']
  simp only [W_add_left, W_add_right, W_C_mul_left, W_C_mul_right, W_self, mul_zero,
    zero_add, add_zero]
  rw [W_skew (O3 y (n - 2)) (O3 y (n - 1))]
  have hc1 : C (2 : ℝ) * (C 3 * W (O3 y (n - 1)) (O3 y (n - 2))) +
      C 3 * -W (O3 y (n - 1)) (O3 y (n - 2)) =
      C 3 * W (O3 y (n - 1)) (O3 y (n - 2)) := by
    rw [← mul_assoc, ← map_mul, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
    congr 2; norm_num
  linear_combination hc1

/-- **Lemma 2.1 (General `4 ≤ k ≤ n`):** Exact 2-step Wronskian identity for Step A. -/
theorem lemma_2_1_general (y : ℝ) (n k : ℕ) (hn : 4 ≤ n) (hk4 : 4 ≤ k) (hkn : k ≤ n) :
    W (qtilde3 y (n + 1) k) (qtilde3 y (n + 1) (k + 1)) =
      ∑ i ∈ Ico 3 (k - 1), W (qtilde3 y n i) (qtilde3 y n k)
        + ∑ a ∈ Ico 2 (k - 1), W (qtilde3 y (n - 1) a) (qtilde3 y (n - 1) (k - 1))
        + C ((k - 1 : ℕ) : ℝ) * W (O3 y (n - 2)) (qtilde3 y (n - 1) (k - 1))
        + ∑ a ∈ Ico 2 k, C (a : ℝ) * W (O3 y (n - 1)) (qtilde3 y (n - 1) a)
        + C (((k : ℝ) * ((k : ℝ) - 1)) / 2) * W (O3 y (n - 1)) (O3 y (n - 2)) := by
  set O1 := O3 y (n - 1)
  set O2 := O3 y (n - 2)
  set qt : ℕ → Polynomial ℝ := qtilde3 y (n - 1)
  have hqk : qtilde3 y (n + 1) k =
      C ((k : ℝ) - 1) * O1 + C (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2) * O2
        + ∑ a ∈ Ico 2 k, C ((k - 1 - a : ℕ) : ℝ) * qt a := by
    rw [qtilde3_two_step y n k (by omega) (by omega) (by omega)]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    congr 1
    have hsplit : ∑ a ∈ Ico 2 k, C ((k - 1 - a : ℕ) : ℝ) * qt a =
        (∑ a ∈ Ico 2 (k - 1), C ((k - 1 - a : ℕ) : ℝ) * qt a) +
          C ((k - 1 - (k - 1) : ℕ) : ℝ) * qt (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact Finset.sum_Ico_succ_top (by omega : 2 ≤ k - 1) _
    rw [hsplit]
    simp [qt]
  have hqk1 : qtilde3 y (n + 1) (k + 1) =
      C (k : ℝ) * O1 + C ((k : ℝ) * ((k : ℝ) - 1) / 2) * O2
        + ∑ a ∈ Ico 2 k, C ((k - a : ℕ) : ℝ) * qt a := by
    rw [qtilde3_two_step y n (k + 1) (by omega) (by omega) (by omega)]
    simp only [Nat.add_sub_cancel]
    have hc : (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / 2 =
        (k : ℝ) * ((k : ℝ) - 1) / 2 := by push_cast; ring
    rw [hc]
  -- Expand LHS completely over the common index set `Ico 2 k`
  have hLHS :
      W (qtilde3 y (n + 1) k) (qtilde3 y (n + 1) (k + 1)) =
        C ((k : ℝ) * ((k : ℝ) - 1) / 2) * W O1 O2
          + ∑ a ∈ Ico 2 k, C (a : ℝ) * W O1 (qt a)
          + ∑ a ∈ Ico 2 k, C (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 * ((k - a : ℕ) : ℝ)
              - ((k : ℝ) * ((k : ℝ) - 1) / 2) * ((k - 1 - a : ℕ) : ℝ)) * W O2 (qt a)
          + ∑ p ∈ (Ico 2 k ×ˢ Ico 2 k).filter (fun p => p.1 < p.2),
              C (((k - 1 - p.1 : ℕ) : ℝ) * ((k - p.2 : ℕ) : ℝ)
                - ((k - 1 - p.2 : ℕ) : ℝ) * ((k - p.1 : ℕ) : ℝ)) * W (qt p.1) (qt p.2) := by
    rw [hqk, hqk1]
    simp only [W_add_left, W_add_right, W_C_mul_left, W_C_mul_right, W_sum_left, W_sum_right,
      W_self, mul_zero, zero_add, add_zero]
    rw [W_skew O2 O1]
    have hO1O2 :
        C ((k : ℝ) * ((k : ℝ) - 1) / 2) * (C ((k : ℝ) - 1) * W O1 O2)
          + C (k : ℝ) * (C (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2) * -W O1 O2) =
        C ((k : ℝ) * ((k : ℝ) - 1) / 2) * W O1 O2 := by
      simp only [mul_neg, ← mul_assoc, ← map_mul, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
      congr 2; ring
    have hO1qt :
        ∑ b ∈ Ico 2 k, C ((k - b : ℕ) : ℝ) * (C ((k : ℝ) - 1) * W O1 (qt b))
          + C (k : ℝ) * ∑ a ∈ Ico 2 k, C ((k - 1 - a : ℕ) : ℝ) * W (qt a) O1 =
        ∑ a ∈ Ico 2 k, C (a : ℝ) * W O1 (qt a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a ha
      have ha1 : a ≤ k - 1 := by have := (Finset.mem_Ico.mp ha).2; omega
      rw [W_skew (qt a) O1]
      have hsub1 : ((k - a : ℕ) : ℝ) = (k : ℝ) - a := Nat.cast_sub (by omega)
      have hsub2 : ((k - 1 - a : ℕ) : ℝ) = (k : ℝ) - 1 - a := by
        rw [Nat.cast_sub ha1, Nat.cast_sub (by omega : 1 ≤ k)]; simp
      rw [hsub1, hsub2]
      simp only [mul_neg, ← mul_assoc, ← map_mul, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
      congr 2; ring
    have hO2qt :
        ∑ b ∈ Ico 2 k, C ((k - b : ℕ) : ℝ) * (C (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2) * W O2 (qt b))
          + C ((k : ℝ) * ((k : ℝ) - 1) / 2) * ∑ a ∈ Ico 2 k, C ((k - 1 - a : ℕ) : ℝ) * W (qt a) O2 =
        ∑ a ∈ Ico 2 k, C (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 * ((k - a : ℕ) : ℝ)
            - ((k : ℝ) * ((k : ℝ) - 1) / 2) * ((k - 1 - a : ℕ) : ℝ)) * W O2 (qt a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [W_skew (qt a) O2]
      simp only [mul_neg, ← mul_assoc, ← map_mul, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
      congr 2; ring
    have hqtqt :
        ∑ b ∈ Ico 2 k, C ((k - b : ℕ) : ℝ) * ∑ a ∈ Ico 2 k, C ((k - 1 - a : ℕ) : ℝ) * W (qt a) (qt b) =
        ∑ p ∈ (Ico 2 k ×ˢ Ico 2 k).filter (fun p => p.1 < p.2),
          C (((k - 1 - p.1 : ℕ) : ℝ) * ((k - p.2 : ℕ) : ℝ)
            - ((k - 1 - p.2 : ℕ) : ℝ) * ((k - p.1 : ℕ) : ℝ)) * W (qt p.1) (qt p.2) := by
      rw [← double_sum_W_antisym (Ico 2 k) (fun a b => ((k - 1 - a : ℕ) : ℝ) * ((k - b : ℕ) : ℝ)) qt]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [← mul_assoc, ← map_mul]; congr 2; ring
    have hdist :
        ∑ b ∈ Ico 2 k, C ((k - b : ℕ) : ℝ) *
          (C ((k : ℝ) - 1) * W O1 (qt b)
            + C (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2) * W O2 (qt b)
            + ∑ a ∈ Ico 2 k, C ((k - 1 - a : ℕ) : ℝ) * W (qt a) (qt b)) =
        (∑ b ∈ Ico 2 k, C ((k - b : ℕ) : ℝ) * (C ((k : ℝ) - 1) * W O1 (qt b)))
          + (∑ b ∈ Ico 2 k, C ((k - b : ℕ) : ℝ) * (C (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2) * W O2 (qt b)))
          + ∑ b ∈ Ico 2 k, C ((k - b : ℕ) : ℝ) * ∑ a ∈ Ico 2 k, C ((k - 1 - a : ℕ) : ℝ) * W (qt a) (qt b) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hdist]
    linear_combination hO1O2 + hO1qt + hO2qt + hqtqt
  -- Now expand `∑_{i=3}^{k-2} W(q̃_{n, i}, q̃_{n, k})`
  have hS1 :
      ∑ i ∈ Ico 3 (k - 1), W (qtilde3 y n i) (qtilde3 y n k) =
        ∑ a ∈ Ico 2 k, C (((k : ℝ) - 1) * ((k : ℝ) - 4) / 2
            - ((k : ℝ) - 1) * ((k - 2 - a : ℕ) : ℝ)) * W O2 (qt a)
          + ∑ p ∈ (Ico 2 k ×ˢ Ico 2 k).filter (fun p => p.1 < p.2),
              C (((k - 2 - p.1 : ℕ) : ℝ) - ((k - 2 - p.2 : ℕ) : ℝ)) * W (qt p.1) (qt p.2) := by
    have hterm : ∀ i ∈ Ico 3 (k - 1),
        W (qtilde3 y n i) (qtilde3 y n k) =
          C ((i - 1 : ℕ) : ℝ) * (∑ b ∈ Ico 2 k, W O2 (qt b))
            + C ((k - 1 : ℕ) : ℝ) * (∑ a ∈ Ico 2 i, W (qt a) O2)
            + ∑ a ∈ Ico 2 i, ∑ b ∈ Ico 2 k, W (qt a) (qt b) := by
      intro i hi
      have hi3 : 3 ≤ i := (Finset.mem_Ico.mp hi).1
      have hik : i < k - 1 := (Finset.mem_Ico.mp hi).2
      have hqi := qtilde3_succ y (n - 1) i (by omega) (by omega) (by omega)
      have hqk_n := qtilde3_succ y (n - 1) k (by omega) (by omega) (by omega)
      rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hqi hqk_n
      rw [hqi, hqk_n]
      simp only [W_add_left, W_add_right, W_C_mul_left, W_C_mul_right, W_sum_left, W_sum_right,
        W_self, mul_zero, zero_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum_i : ∑ i ∈ Ico 3 (k - 1), ((i - 1 : ℕ) : ℝ) = ((k : ℝ) - 1) * ((k : ℝ) - 4) / 2 := by
      have h1 := sum_Ico_sub_one (k - 1) (by omega)
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k - 1)] at h1
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      rw [hkm1] at h1
      linarith
    have hdrop2 : ∀ (g : ℕ → Polynomial ℝ),
        ∑ i ∈ Ico 3 (k - 1), ∑ a ∈ Ico 2 i, g a =
          ∑ a ∈ Ico 2 k, C ((k - 2 - a : ℕ) : ℝ) * g a := by
      intro g
      have hadd : ∑ i ∈ Ico 2 (k - 1), ∑ a ∈ Ico 2 i, g a =
          ∑ i ∈ Ico 3 (k - 1), ∑ a ∈ Ico 2 i, g a := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k - 1)]; simp
      rw [← hadd, sum_Ico_sum_Ico_eq (k - 1) g, show k - 1 - 1 = k - 2 by omega]
      have hext : ∑ a ∈ Ico 2 k, C ((k - 2 - a : ℕ) : ℝ) * g a =
          ∑ a ∈ Ico 2 (k - 2), C ((k - 2 - a : ℕ) : ℝ) * g a := by
        rw [show k = (k - 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ k - 1),
          show k - 1 = (k - 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ k - 2)]
        simp [show k - 2 - (k - 2 + 1) = 0 by omega]
      rw [hext]
      apply Finset.sum_congr rfl; intro a _; rw [Polynomial.smul_eq_C_mul]
    have hAB :
        (∑ i ∈ Ico 3 (k - 1), C ((i - 1 : ℕ) : ℝ) * ∑ b ∈ Ico 2 k, W O2 (qt b))
          + (∑ i ∈ Ico 3 (k - 1), C ((k - 1 : ℕ) : ℝ) * ∑ a ∈ Ico 2 i, W (qt a) O2) =
        ∑ a ∈ Ico 2 k, C (((k : ℝ) - 1) * ((k : ℝ) - 4) / 2
            - ((k : ℝ) - 1) * ((k - 2 - a : ℕ) : ℝ)) * W O2 (qt a) := by
      have hA : ∑ i ∈ Ico 3 (k - 1), C ((i - 1 : ℕ) : ℝ) * ∑ b ∈ Ico 2 k, W O2 (qt b) =
          ∑ a ∈ Ico 2 k, C (((k : ℝ) - 1) * ((k : ℝ) - 4) / 2) * W O2 (qt a) := by
        rw [← Finset.sum_mul, ← map_sum, hsum_i, Finset.mul_sum]
      have hB : ∑ i ∈ Ico 3 (k - 1), C ((k - 1 : ℕ) : ℝ) * ∑ a ∈ Ico 2 i, W (qt a) O2 =
          ∑ a ∈ Ico 2 k, C ((k - 1 : ℕ) : ℝ) * (C ((k - 2 - a : ℕ) : ℝ) * W (qt a) O2) := by
        rw [← Finset.mul_sum, hdrop2 (fun a => W (qt a) O2), Finset.mul_sum]
      rw [hA, hB, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [W_skew (qt a) O2, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      simp only [mul_neg, ← mul_assoc, ← map_mul, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
    have hC :
        ∑ i ∈ Ico 3 (k - 1), ∑ a ∈ Ico 2 i, ∑ b ∈ Ico 2 k, W (qt a) (qt b) =
        ∑ p ∈ (Ico 2 k ×ˢ Ico 2 k).filter (fun p => p.1 < p.2),
          C (((k - 2 - p.1 : ℕ) : ℝ) - ((k - 2 - p.2 : ℕ) : ℝ)) * W (qt p.1) (qt p.2) := by
      rw [hdrop2 (fun a => ∑ b ∈ Ico 2 k, W (qt a) (qt b))]
      rw [← double_sum_W_antisym (Ico 2 k) (fun a _ => ((k - 2 - a : ℕ) : ℝ)) qt]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
    rw [hAB, hC]
  -- Compare LHS and RHS term-by-term!
  rw [hLHS, hS1]
  have hO2_match :
      ∑ a ∈ Ico 2 k, C (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 * ((k - a : ℕ) : ℝ)
          - ((k : ℝ) * ((k : ℝ) - 1) / 2) * ((k - 1 - a : ℕ) : ℝ)) * W O2 (qt a) =
      (∑ a ∈ Ico 2 k, C (((k : ℝ) - 1) * ((k : ℝ) - 4) / 2
          - ((k : ℝ) - 1) * ((k - 2 - a : ℕ) : ℝ)) * W O2 (qt a))
        + C ((k - 1 : ℕ) : ℝ) * W O2 (qt (k - 1)) := by
    have hsplit_top : ∀ g : ℕ → Polynomial ℝ,
        ∑ a ∈ Ico 2 k, g a = (∑ a ∈ Ico 2 (k - 1), g a) + g (k - 1) := by
      intro g
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact Finset.sum_Ico_succ_top (by omega : 2 ≤ k - 1) _
    rw [hsplit_top, hsplit_top, add_assoc]
    congr 1
    · apply Finset.sum_congr rfl; intro a ha
      have ha2 : a ≤ k - 2 := by have := (Finset.mem_Ico.mp ha).2; omega
      have h1 : ((k - a : ℕ) : ℝ) = (k : ℝ) - a := Nat.cast_sub (by omega)
      have h2 : ((k - 1 - a : ℕ) : ℝ) = (k : ℝ) - 1 - a := by
        rw [Nat.cast_sub (by omega : a ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have h3 : ((k - 2 - a : ℕ) : ℝ) = (k : ℝ) - 2 - a := by
        rw [Nat.cast_sub ha2, Nat.cast_sub (by omega : 2 ≤ k)]; simp
      rw [h1, h2, h3]; congr 2; ring
    · have h1 : ((k - (k - 1) : ℕ) : ℝ) = 1 := by
        rw [show k - (k - 1) = 1 by omega]; simp
      have h2 : ((k - 1 - (k - 1) : ℕ) : ℝ) = 0 := by simp
      have h3 : ((k - 2 - (k - 1) : ℕ) : ℝ) = 0 := by
        rw [show k - 2 - (k - 1) = 0 by omega]; simp
      have h4 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      rw [h1, h2, h3, h4, ← add_mul, ← map_add]
      congr 2; ring
  have hqt_match :
      ∑ p ∈ (Ico 2 k ×ˢ Ico 2 k).filter (fun p => p.1 < p.2),
        C (((k - 1 - p.1 : ℕ) : ℝ) * ((k - p.2 : ℕ) : ℝ)
          - ((k - 1 - p.2 : ℕ) : ℝ) * ((k - p.1 : ℕ) : ℝ)) * W (qt p.1) (qt p.2) =
      (∑ p ∈ (Ico 2 k ×ˢ Ico 2 k).filter (fun p => p.1 < p.2),
        C (((k - 2 - p.1 : ℕ) : ℝ) - ((k - 2 - p.2 : ℕ) : ℝ)) * W (qt p.1) (qt p.2))
        + ∑ a ∈ Ico 2 (k - 1), W (qt a) (qt (k - 1)) := by
    have hsplit :
        ∑ a ∈ Ico 2 (k - 1), W (qt a) (qt (k - 1)) =
        ∑ p ∈ (Ico 2 k ×ˢ Ico 2 k).filter (fun p => p.1 < p.2),
          C (if p.2 = k - 1 then (1 : ℝ) else 0) * W (qt p.1) (qt p.2) := by
      have hfilt :
          ∑ p ∈ (Ico 2 k ×ˢ Ico 2 k).filter (fun p => p.1 < p.2),
            C (if p.2 = k - 1 then (1 : ℝ) else 0) * W (qt p.1) (qt p.2) =
          ∑ p ∈ ((Ico 2 k ×ˢ Ico 2 k).filter (fun p => p.1 < p.2)).filter (fun p => p.2 = k - 1),
            W (qt p.1) (qt p.2) := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p.2 = k - 1)]
        have hzero : ∑ p ∈ ((Ico 2 k ×ˢ Ico 2 k).filter (fun p => p.1 < p.2)).filter (fun p => ¬ p.2 = k - 1),
            C (if p.2 = k - 1 then (1 : ℝ) else 0) * W (qt p.1) (qt p.2) = 0 := by
          apply Finset.sum_eq_zero; intro p hp
          simp only [mem_filter] at hp; simp [hp.2]
        rw [hzero, add_zero]
        apply Finset.sum_congr rfl; intro p hp
        simp only [mem_filter] at hp; simp [hp.2]
      rw [hfilt]
      apply Finset.sum_bij (fun a _ => (a, k - 1))
      · intro a ha; simp only [mem_filter, mem_product, mem_Ico] at ha ⊢; refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, trivial⟩
      · intro a _ b _ h; exact congrArg Prod.fst h
      · intro p hp; simp only [mem_filter, mem_product, mem_Ico] at hp
        refine ⟨p.1, ?_, Prod.ext rfl hp.2.symm⟩
        simp only [mem_Ico]; omega
      · intro a _; rfl
    rw [hsplit, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p hp
    simp only [mem_filter, mem_product, mem_Ico] at hp
    rw [← add_mul, ← map_add]
    congr 2
    have h1 : ((k - 1 - p.1 : ℕ) : ℝ) = (k : ℝ) - 1 - p.1 := by
      rw [Nat.cast_sub (by omega : p.1 ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]; simp
    have h2 : ((k - p.1 : ℕ) : ℝ) = (k : ℝ) - p.1 := Nat.cast_sub (by omega)
    have h3 : ((k - 1 - p.2 : ℕ) : ℝ) = (k : ℝ) - 1 - p.2 := by
      rw [Nat.cast_sub (by omega : p.2 ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]; simp
    have h4 : ((k - p.2 : ℕ) : ℝ) = (k : ℝ) - p.2 := Nat.cast_sub (by omega)
    have h5 : ((k - 2 - p.1 : ℕ) : ℝ) = (k : ℝ) - 2 - p.1 := by
      rw [Nat.cast_sub (by omega : p.1 ≤ k - 2), Nat.cast_sub (by omega : 2 ≤ k)]; simp
    by_cases htop : p.2 = k - 1
    · simp only [htop, ↓reduceIte]
      rw [h1, h2, h5, show k - (k - 1) = 1 by omega, show k - 1 - (k - 1) = 0 by omega,
        show k - 2 - (k - 1) = 0 by omega]
      simp; ring
    · simp only [htop, ↓reduceIte]; rw [h1, h2, h3, h4, h5]
      have h6 : ((k - 2 - p.2 : ℕ) : ℝ) = (k : ℝ) - 2 - p.2 := by
        rw [Nat.cast_sub (by omega : p.2 ≤ k - 2), Nat.cast_sub (by omega : 2 ≤ k)]; simp
      rw [h6]; ring
  linear_combination hO2_match + hqt_match

/-! ## Section 4: Lemma 2.2 — Exact Identity for Step B -/

/-- **Lemma 2.2 (Step B):**
    For all `n ≥ 1` and `y ∈ ℝ`,
    `W(O_{n+1}, O_{n-1}) = (n + 1) W(O_n, O_{n-1}) + ∑_{i=2}^n (n + 1 - i) W(q_{n, i}, O_{n-1})`. -/
theorem lemma_2_2_stepB (y : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    W (O3 y (n + 1)) (O3 y (n - 1)) =
      C ((n + 1 : ℕ) : ℝ) * W (O3 y n) (O3 y (n - 1))
        + ∑ i ∈ Ico 2 (n + 1), C ((n + 1 - i : ℕ) : ℝ) * W (q3 y n i) (O3 y (n - 1)) := by
  rw [O3_succ y n hn]
  simp only [W_add_left, W_C_mul_left, W_sum_left, W_self, mul_zero, add_zero]

/-! ## Section 5: Lemma 2.3 — Complete Closed-Form All-`n` Proof of Step C -/

/-- **Lemma 2.3 (Step C — Closed-Form All-`n` Identity):**
    For every `n ≥ 2` and every `y ∈ ℝ`, the difference
    `W(q_{n+1, n+1}, O_{n+1}) - ∑_{k=2}^n (k - 1) W(q_{n, k}, O_n)`
    has ZERO `W(q_{n-1, b}, q_{n-1, a})` cross-terms and equals an explicit 9-term sum
    in the ordered level-`(n-1)` basis whose coefficients are all manifestly `≥ 0` for `y ≥ 0`
    (with strictly positive `O_{n-1}^2` coefficient `n^2 (n + 1) (y + 2) / 2 > 0`). -/
theorem lemma_2_3_stepC (y : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    W (q3 y (n + 1) (n + 1)) (O3 y (n + 1))
      - ∑ k ∈ Ico 2 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (q3 y n k) (O3 y n)
    = C ((n : ℝ) ^ 2 * ((n : ℝ) + 1) * (y + 2) / 2) * (O3 y (n - 1)) ^ 2
      + C ((n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1) * y / 2) * W (X * O3 y (n - 1)) (O3 y (n - 2))
      + C ((n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1) / 6) * W (X * O3 y (n - 1)) (X * O3 y (n - 2))
      + ∑ a ∈ Ico 2 n,
          C ((n : ℝ) * ((n : ℝ) - a) * (3 * (n : ℝ) + 3 - a) / 2) * W (X * O3 y (n - 1)) (q3 y (n - 1) a)
      + C ((n : ℝ) ^ 2 * ((n : ℝ) - 1) * (3 * (n : ℝ) * y + 2 * (n : ℝ) + 3 * y + 8) / 12) *
          W (X * O3 y (n - 2)) (O3 y (n - 1))
      + C ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 4) * y / 12) * (O3 y (n - 2)) ^ 2
      + ∑ a ∈ Ico 2 n,
          C ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - a) * ((n : ℝ) + 3 - a) / 4) *
            W (X * O3 y (n - 2)) (q3 y (n - 1) a)
      + ∑ a ∈ Ico 2 n,
          C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) * y + y + (n : ℝ) - a + 3) / 2) *
            W (q3 y (n - 1) a) (O3 y (n - 1))
      + ∑ a ∈ Ico 2 n,
          C ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - a) * ((n : ℝ) + 3 - a) * y / 4) *
            W (q3 y (n - 1) a) (O3 y (n - 2)) := by
  set O1 := O3 y (n - 1)
  set O2 := O3 y (n - 2)
  set tO1 := X * O1
  set tO2 := X * O2
  set q : ℕ → Polynomial ℝ := q3 y (n - 1)
  -- Shorthand real coefficients
  set cO1 : ℝ := (n : ℝ) * ((n : ℝ) + 1) + y * (((n : ℝ) + 1) * (n : ℝ) / 2)
  set cO2 : ℝ := ((n : ℝ) + 1) * y * ((n : ℝ) * ((n : ℝ) - 1) / 2)
  set ctO2 : ℝ := ((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) / 6
  set cq1 : ℕ → ℝ := fun a => ((n : ℝ) + 1) * ((n : ℝ) - a) + ((n : ℝ) + 1 - a) * ((n : ℝ) - a) / 2
  set S_sq : ℝ := ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6
  set S_lin : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) + a - 1) / 2
  -- First, rewrite `∑_{k=2}^n (k - 1) * q_{n, k}` in terms of level `n - 1`
  have hQsum :
      ∑ k ∈ Ico 2 (n + 1), C ((k - 1 : ℕ) : ℝ) * q3 y n k =
        C S_sq * tO2 + ∑ a ∈ Ico 2 n, C (S_lin a) * q a := by
    have hterm : ∀ k ∈ Ico 2 (n + 1),
        C ((k - 1 : ℕ) : ℝ) * q3 y n k =
          C (((k - 1 : ℕ) : ℝ) ^ 2) * tO2
            + ((k - 1 : ℕ) : ℝ) • ∑ a ∈ Ico 2 k, q a := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; omega
      have hqk := q3_succ y (n - 1) k (by omega) hk2 (by omega)
      rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hqk
      rw [hqk, mul_add, ← mul_assoc, ← map_mul, ← sq, Polynomial.smul_eq_C_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
      sum_Ico_sq_sub_one n (by omega),
      sum_Ico_weighted_sum_Ico (n + 1) (fun k => ((k - 1 : ℕ) : ℝ)) q]
    simp only [Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl; intro a ha
    have han : a ≤ n := (Finset.mem_Ico.mp ha).2.le
    rw [sum_Ico_linear_shift n a han, Polynomial.smul_eq_C_mul]
  -- Rewrite `O_n` in terms of level `n - 1`
  have hOn :
      O3 y n = C (n : ℝ) * O1 + C (y * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * O2
        + ∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * q a := by
    have h := O3_succ y (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega, choose_two_cast n] at h
    rw [h]
    congr 1
    apply Finset.sum_congr rfl; intro a ha
    have han : a ≤ n := (Finset.mem_Ico.mp ha).2.le
    rw [Nat.cast_sub han]
  -- Rewrite `q_{n+1, n+1}` with `((n : ℝ) - a)` casts
  have hqtop :
      q3 y (n + 1) (n + 1) =
        C (n : ℝ) * tO1 + C ((n : ℝ) * ((n : ℝ) - 1) / 2) * tO2
          + ∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * q a := by
    rw [q3_top_two_step y n hn]
    congr 1
    apply Finset.sum_congr rfl; intro a ha
    have han : a ≤ n := (Finset.mem_Ico.mp ha).2.le
    rw [Nat.cast_sub han]
  -- Combine `∑_{k=2}^n (k - 1) W(q_{n, k}, O_n) = W(∑ (k - 1) q_{n, k}, O_n)`
  have hsub_W :
      ∑ k ∈ Ico 2 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (q3 y n k) (O3 y n) =
        W (C S_sq * tO2 + ∑ a ∈ Ico 2 n, C (S_lin a) * q a)
          (C (n : ℝ) * O1 + C (y * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * O2
            + ∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * q a) := by
    rw [← hQsum, ← hOn, W_sum_left]
    apply Finset.sum_congr rfl; intro k _; rw [W_C_mul_left]
  -- Expand both Wronskians into the ordered basis
  rw [hsub_W, hqtop, O3_two_step y n hn]
  simp only [W_add_left, W_add_right, W_C_mul_left, W_C_mul_right, W_sum_left, W_sum_right]
  -- First prove the `W(q a, q b)` cross-terms cancel identically!
  have hqq_cancel :
      (∑ b ∈ Ico 2 n, C (cq1 b) * ∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * W (q a) (q b))
        - (∑ b ∈ Ico 2 n, C ((n : ℝ) - b) * ∑ a ∈ Ico 2 n, C (S_lin a) * W (q a) (q b)) = 0 := by
    have h1 :
        ∑ b ∈ Ico 2 n, C (cq1 b) * ∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * W (q a) (q b) =
        ∑ p ∈ (Ico 2 n ×ˢ Ico 2 n).filter (fun p => p.1 < p.2),
          C (((n : ℝ) - p.1) * cq1 p.2 - ((n : ℝ) - p.2) * cq1 p.1) * W (q p.1) (q p.2) := by
      rw [← double_sum_W_antisym (Ico 2 n) (fun a b => ((n : ℝ) - a) * cq1 b) q, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [← mul_assoc, ← map_mul]; congr 2; ring
    have h2 :
        ∑ b ∈ Ico 2 n, C ((n : ℝ) - b) * ∑ a ∈ Ico 2 n, C (S_lin a) * W (q a) (q b) =
        ∑ p ∈ (Ico 2 n ×ˢ Ico 2 n).filter (fun p => p.1 < p.2),
          C (S_lin p.1 * ((n : ℝ) - p.2) - S_lin p.2 * ((n : ℝ) - p.1)) * W (q p.1) (q p.2) := by
      rw [← double_sum_W_antisym (Ico 2 n) (fun a b => S_lin a * ((n : ℝ) - b)) q, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [← mul_assoc, ← map_mul]; congr 2; ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro p _
    rw [← sub_mul, ← map_sub]
    have hcoeff :
        (((n : ℝ) - p.1) * cq1 p.2 - ((n : ℝ) - p.2) * cq1 p.1)
          - (S_lin p.1 * ((n : ℝ) - p.2) - S_lin p.2 * ((n : ℝ) - p.1)) = 0 := by
      dsimp only [cq1, S_lin]; ring
    rw [hcoeff, map_zero, zero_mul]
  -- Distribute the `∑ b ∈ Ico 2 n, C (cq1 b) * (...)` and `∑ b ∈ Ico 2 n, C (n - b) * (...)` sums
  have hd1 :
      ∑ b ∈ Ico 2 n, C (cq1 b) *
        (C (n : ℝ) * W tO1 (q b)
          + C ((n : ℝ) * ((n : ℝ) - 1) / 2) * W tO2 (q b)
          + ∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * W (q a) (q b)) =
      (∑ b ∈ Ico 2 n, C (cq1 b) * (C (n : ℝ) * W tO1 (q b)))
        + (∑ b ∈ Ico 2 n, C (cq1 b) * (C ((n : ℝ) * ((n : ℝ) - 1) / 2) * W tO2 (q b)))
        + ∑ b ∈ Ico 2 n, C (cq1 b) * ∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * W (q a) (q b) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hd2 :
      ∑ b ∈ Ico 2 n, C ((n : ℝ) - b) *
        (C S_sq * W tO2 (q b) + ∑ a ∈ Ico 2 n, C (S_lin a) * W (q a) (q b)) =
      (∑ b ∈ Ico 2 n, C ((n : ℝ) - b) * (C S_sq * W tO2 (q b)))
        + ∑ b ∈ Ico 2 n, C ((n : ℝ) - b) * ∑ a ∈ Ico 2 n, C (S_lin a) * W (q a) (q b) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hd1, hd2]
  -- Now match each of the 9 basis terms!
  have ht1 : C cO1 * (C (n : ℝ) * W tO1 O1) =
      C ((n : ℝ) ^ 2 * ((n : ℝ) + 1) * (y + 2) / 2) * O1 ^ 2 := by
    rw [W_X_mul_self O1, ← mul_assoc, ← map_mul]; dsimp only [cO1]; congr 2; ring
  have ht2 : C cO2 * (C (n : ℝ) * W tO1 O2) =
      C ((n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1) * y / 2) * W tO1 O2 := by
    rw [← mul_assoc, ← map_mul]; dsimp only [cO2]; congr 2; ring
  have ht3 : C ctO2 * (C (n : ℝ) * W tO1 tO2) =
      C ((n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1) / 6) * W tO1 tO2 := by
    rw [← mul_assoc, ← map_mul]; dsimp only [ctO2]; congr 2; ring
  have ht4 :
      ∑ b ∈ Ico 2 n, C (cq1 b) * (C (n : ℝ) * W tO1 (q b)) =
      ∑ a ∈ Ico 2 n, C ((n : ℝ) * ((n : ℝ) - a) * (3 * (n : ℝ) + 3 - a) / 2) * W tO1 (q a) := by
    apply Finset.sum_congr rfl; intro a _
    rw [← mul_assoc, ← map_mul]; dsimp only [cq1]; congr 2; ring
  have ht5 :
      C cO1 * (C ((n : ℝ) * ((n : ℝ) - 1) / 2) * W tO2 O1) - C (n : ℝ) * (C S_sq * W tO2 O1) =
      C ((n : ℝ) ^ 2 * ((n : ℝ) - 1) * (3 * (n : ℝ) * y + 2 * (n : ℝ) + 3 * y + 8) / 12) * W tO2 O1 := by
    simp only [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
    dsimp only [cO1, S_sq]; congr 2; ring
  have ht6 :
      C cO2 * (C ((n : ℝ) * ((n : ℝ) - 1) / 2) * W tO2 O2)
        - C (y * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * (C S_sq * W tO2 O2) =
      C ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 4) * y / 12) * O2 ^ 2 := by
    rw [W_X_mul_self O2]
    simp only [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
    dsimp only [cO2, S_sq]; congr 2; ring
  have ht7 :
      (∑ b ∈ Ico 2 n, C (cq1 b) * (C ((n : ℝ) * ((n : ℝ) - 1) / 2) * W tO2 (q b)))
        + C ctO2 * (∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * W (q a) tO2)
        - (∑ b ∈ Ico 2 n, C ((n : ℝ) - b) * (C S_sq * W tO2 (q b))) =
      ∑ a ∈ Ico 2 n, C ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - a) * ((n : ℝ) + 3 - a) / 4) * W tO2 (q a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [W_skew (q a) tO2]
    simp only [mul_neg, ← mul_assoc, ← map_mul, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
    dsimp only [cq1, ctO2, S_sq]; congr 2; ring
  have ht8 :
      C cO1 * (∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * W (q a) O1)
        - C (n : ℝ) * (∑ a ∈ Ico 2 n, C (S_lin a) * W (q a) O1) =
      ∑ a ∈ Ico 2 n, C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) * y + y + (n : ℝ) - a + 3) / 2) * W (q a) O1 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    simp only [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
    dsimp only [cO1, S_lin]; congr 2; ring
  have ht9 :
      C cO2 * (∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * W (q a) O2)
        - C (y * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * (∑ a ∈ Ico 2 n, C (S_lin a) * W (q a) O2) =
      ∑ a ∈ Ico 2 n, C ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - a) * ((n : ℝ) + 3 - a) * y / 4) * W (q a) O2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    simp only [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
    dsimp only [cO2, S_lin]; congr 2; ring
  have htO2_self : W tO2 (X * O3 y (n - 2)) = 0 := W_self tO2
  rw [htO2_self, mul_zero, add_zero]
  linear_combination hqq_cancel + ht1 + ht2 + ht3 + ht4 + ht5 + ht6 + ht7 + ht8 + ht9

/-! ## Section 6: Theorem 1 (`y = 0`), Theorem 2.1 (`y`-Obstruction), and Theorem 2.2 (Step D Reduction) -/

/-- **Theorem 1 (Step D at `y = 0`):**
    When there are no 2-blocks (`y = 0`), `W(O_{n+1}, O_n) = ∑_{i=2}^n (n + 1 - i) W(q_{n, i}, O_n)`
    holds in one line for every `n ≥ 1`. -/
theorem theorem_1_stepD_y0 (n : ℕ) (hn : 1 ≤ n) :
    W (O3 0 (n + 1)) (O3 0 n) =
      ∑ i ∈ Ico 2 (n + 1), C ((n + 1 - i : ℕ) : ℝ) * W (q3 0 n i) (O3 0 n) := by
  rw [O3_succ 0 n hn]
  simp only [zero_mul, map_zero, zero_mul, add_zero, W_add_left, W_C_mul_left, W_sum_left,
    W_self, mul_zero, zero_add]

/-- **Theorem 2.1 (`y`-Obstruction at `n = 3`):**
    `W(O_4(y), O_3(y)) = 30 + 18 y - 6 y²`, which is strictly negative for `y > (3 + √29)/2`. -/
theorem theorem_2_1_W_O4_O3 (y : ℝ) :
    W (O3 y 4) (O3 y 3) = C (30 + 18 * y - 6 * y ^ 2) := by
  have hO2 : O3 y 2 = C (2 + y) := by
    rw [O3_succ y 1 (by omega)]
    simp [O3_one, O3_zero, Nat.choose, map_add]
  have hqt22 : qtilde3 y 2 2 = 1 := by
    rw [qtilde3_succ y 1 2 (by omega) (by omega) (by omega)]
    simp [O3_zero]
  have hO3 : O3 y 3 = C (6 + 6 * y) + X := by
    rw [O3_succ y 2 (by omega)]
    rw [hO2, O3_one, Nat.Ico_succ_singleton, Finset.sum_singleton]
    unfold q3; rw [hqt22]
    norm_num [Nat.choose]
    simp only [← map_mul, ← map_add]
    congr 1; ring
  have hqt32 : qtilde3 y 3 2 = 1 := by
    rw [qtilde3_succ y 2 2 (by omega) (by omega) (by omega)]
    simp [O3_one]
  have hqt33 : qtilde3 y 3 3 = C 3 := by
    rw [qtilde3_succ y 2 3 (by omega) (by omega) (by omega)]
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, hqt22, O3_one]
    norm_num
    rw [← map_one C, ← map_add]; norm_num
  have hO4 : O3 y 4 = C (24 + 36 * y + 6 * y ^ 2) + C 9 * X := by
    rw [O3_succ y 3 (by omega)]
    rw [hO3, hO2, Finset.sum_Ico_succ_top (by omega : 2 ≤ 3),
      Nat.Ico_succ_singleton, Finset.sum_singleton]
    unfold q3; rw [hqt32, hqt33]
    norm_num [Nat.choose]
    simp only [map_ofNat]
    ring
  rw [hO4, hO3]
  unfold W
  have hd4 : (C (24 + 36 * y + 6 * y ^ 2) + C (9 : ℝ) * X).derivative = C 9 := by
    rw [derivative_add, derivative_C, derivative_C_mul, derivative_X, zero_add, mul_one]
  have hd3 : (C (6 + 6 * y) + X).derivative = 1 := by
    rw [derivative_add, derivative_C, derivative_X, zero_add]
  rw [hd4, hd3]
  have hconst : C (9 : ℝ) * C (6 + 6 * y) - C (24 + 36 * y + 6 * y ^ 2) =
      C (30 + 18 * y - 6 * y ^ 2) := by
    rw [← map_mul, ← map_sub]; congr 1; ring
  linear_combination hconst

/-- Auxiliary polynomial `Q̃_n(t) = C(n+1, 3) O_{n-2}(t) - ∑_{a=2}^{n-1} (a(n-a)/2) q̃_{n-1,a}(t)`
    from Theorem 2.2 (at `y = 1`). -/
noncomputable def Qtilde3 (n : ℕ) : Polynomial ℝ :=
  C (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) / 6) * O3 1 (n - 2)
    - ∑ a ∈ Ico 2 n, C ((a : ℝ) * ((n : ℝ) - a) / 2) * qtilde3 1 (n - 1) a

/-- **Theorem 2.2 (Exact Step D Reduction at `y = 1`):**
    For every `n ≥ 2`, `W(O_{n+1}, O_n)` splits into five manifestly nonnegative terms
    (under `P_3(n - 1)`) plus `n * W(t * Q̃_n, O_{n-1})`. -/
theorem theorem_2_2_stepD_reduction (n : ℕ) (hn : 2 ≤ n) :
    W (O3 1 (n + 1)) (O3 1 n) =
      C ((((n : ℝ) + 1) * (n : ℝ) / 2) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * W (O3 1 (n - 1)) (O3 1 (n - 2))
      + C ((((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) / 6) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * (O3 1 (n - 2)) ^ 2
      + C (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) / 6) *
          ∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * W (X * O3 1 (n - 2)) (q3 1 (n - 1) a)
      + C ((n : ℝ) * ((n : ℝ) - 1) / 2) *
          ∑ a ∈ Ico 2 n, C (((n : ℝ) + 1 - a) * ((n : ℝ) - a) / 2) * W (q3 1 (n - 1) a) (O3 1 (n - 2))
      + ∑ p ∈ (Ico 2 n ×ˢ Ico 2 n).filter (fun p => p.1 < p.2),
          C (((n : ℝ) + 1 - p.1) * ((n : ℝ) - p.1) / 2 * ((n : ℝ) - p.2)
            - ((n : ℝ) + 1 - p.2) * ((n : ℝ) - p.2) / 2 * ((n : ℝ) - p.1)) *
            W (q3 1 (n - 1) p.1) (q3 1 (n - 1) p.2)
      + C (n : ℝ) * W (X * Qtilde3 n) (O3 1 (n - 1)) := by
  set O1 := O3 1 (n - 1)
  set O2 := O3 1 (n - 2)
  set tO2 := X * O2
  set q : ℕ → Polynomial ℝ := q3 1 (n - 1)
  set C_n_2 : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2
  set C_n1_2 : ℝ := ((n : ℝ) + 1) * (n : ℝ) / 2
  set C_n1_3 : ℝ := ((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) / 6
  set d2 : ℕ → ℝ := fun a => ((n : ℝ) + 1 - a) * ((n : ℝ) - a) / 2
  -- First express `O_n` and `O_{n+1}` in terms of level `n - 1`
  have hOn : O3 1 n = C (n : ℝ) * O1 + C C_n_2 * O2 + ∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * q a := by
    have h := O3_succ 1 (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega, choose_two_cast n, one_mul] at h
    rw [h]
    congr 1
    apply Finset.sum_congr rfl; intro a ha
    rw [Nat.cast_sub (Finset.mem_Ico.mp ha).2.le]
  -- Use `O_{n+1} = (n+1) O_n + C(n+1,2) O_{n-1} + ∑_{i=2}^n (n+1-i) q_{n, i}`
  -- so `W(O_{n+1}, O_n) = C(n+1, 2) W(O_{n-1}, O_n) + W(∑ (n+1-i) q_{n, i}, O_n)`
  have hqsum :
      ∑ i ∈ Ico 2 (n + 1), C ((n + 1 - i : ℕ) : ℝ) * q3 1 n i =
        C C_n1_3 * tO2 + ∑ a ∈ Ico 2 n, C (d2 a) * q a := by
    have hterm : ∀ i ∈ Ico 2 (n + 1),
        C ((n + 1 - i : ℕ) : ℝ) * q3 1 n i =
          C (((n + 1 - i : ℕ) : ℝ) * ((i - 1 : ℕ) : ℝ)) * tO2
            + ((n + 1 - i : ℕ) : ℝ) • ∑ a ∈ Ico 2 i, q a := by
      intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hin : i ≤ n := by have := (Finset.mem_Ico.mp hi).2; omega
      have hqi := q3_succ 1 (n - 1) i (by omega) hi2 (by omega)
      rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hqi
      rw [hqi, mul_add, ← mul_assoc, ← map_mul, Polynomial.smul_eq_C_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
      sum_Ico_mul_rev n (by omega),
      sum_Ico_weighted_sum_Ico (n + 1) (fun i => ((n + 1 - i : ℕ) : ℝ)) q]
    simp only [Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl; intro a ha
    rw [sum_Ico_rev_linear n a (Finset.mem_Ico.mp ha).2.le, Polynomial.smul_eq_C_mul]
  have hW_step1 :
      W (O3 1 (n + 1)) (O3 1 n) =
        C C_n1_2 * W O1 (O3 1 n) + W (C C_n1_3 * tO2 + ∑ a ∈ Ico 2 n, C (d2 a) * q a) (O3 1 n) := by
    rw [O3_succ 1 n (by omega), choose_two_cast (n + 1), one_mul, hqsum]
    have hc : (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) = C_n1_2 := by
      dsimp only [C_n1_2]; push_cast; ring
    rw [hc]
    simp only [W_add_left, W_C_mul_left, W_self, mul_zero, zero_add]; rfl
  -- Expand `X * Qtilde3 n`
  have hQ : X * Qtilde3 n = C C_n1_3 * tO2 - ∑ a ∈ Ico 2 n, C ((a : ℝ) * ((n : ℝ) - a) / 2) * q a := by
    unfold Qtilde3
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · dsimp only [C_n1_3, tO2]; ring
    · apply Finset.sum_congr rfl; intro a _; unfold q q3; ring
  rw [hW_step1, hOn, hQ]
  simp only [W_add_left, W_add_right, W_sub_left, W_C_mul_left, W_C_mul_right,
    W_sum_left, W_sum_right, W_self, mul_zero, zero_add]
  rw [W_X_mul_self O2]
  have hd_q :
      ∑ b ∈ Ico 2 n, C ((n : ℝ) - b) * (C C_n1_3 * W tO2 (q b) + ∑ a ∈ Ico 2 n, C (d2 a) * W (q a) (q b)) =
      (C C_n1_3 * ∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * W tO2 (q a))
        + ∑ p ∈ (Ico 2 n ×ˢ Ico 2 n).filter (fun p => p.1 < p.2),
            C (d2 p.1 * ((n : ℝ) - p.2) - d2 p.2 * ((n : ℝ) - p.1)) * W (q p.1) (q p.2) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _; ring
    · rw [← double_sum_W_antisym (Ico 2 n) (fun a b => d2 a * ((n : ℝ) - b)) q, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [← mul_assoc, ← map_mul]; congr 2; ring
  rw [hd_q]
  -- Match the `W (q a) O1` terms!
  have hqO1 :
      C C_n1_2 * (∑ a ∈ Ico 2 n, C ((n : ℝ) - a) * W O1 (q a))
        + C (n : ℝ) * (∑ a ∈ Ico 2 n, C (d2 a) * W (q a) O1) =
      -(C (n : ℝ) * ∑ a ∈ Ico 2 n, C ((a : ℝ) * ((n : ℝ) - a) / 2) * W (q a) O1) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [W_skew O1 (q a)]
    simp only [mul_neg, ← mul_assoc, ← map_mul, ← neg_mul, ← add_mul, ← map_neg, ← map_add]
    dsimp only [C_n1_2, d2]; congr 2; ring
  have ht1 : C C_n1_2 * (C C_n_2 * W O1 O2) = C (C_n1_2 * C_n_2) * W O1 O2 := by
    rw [← mul_assoc, ← map_mul]
  have ht2 : C C_n_2 * (C C_n1_3 * O2 ^ 2) = C (C_n1_3 * C_n_2) * O2 ^ 2 := by
    rw [← mul_assoc, ← map_mul]; congr 2; ring
  have ht4 :
      C C_n_2 * (∑ a ∈ Ico 2 n, C (d2 a) * W (q a) O2) =
      C C_n_2 * (∑ a ∈ Ico 2 n, C (d2 a) * W (q a) O2) := rfl
  linear_combination hqO1 + ht1 + ht2

end OrderedBigBlockJ3
