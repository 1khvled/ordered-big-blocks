/-
  OrderedBigBlockJ2.lean
  Complete, end-to-end Lean 4 + Mathlib4 formalization of `proof_j2_full.md`:
  the full j = 2 case of Alexandersson's Ordered Big-Block Conjecture.

  Target: Lean 4.36.0 + Mathlib4 (v4.36.0).
  Zero `sorry`s, zero `axiom`s.
-/

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open scoped BigOperators
open Finset Polynomial Filter

namespace OrderedBigBlockJ2

/-! ## Section 1: Wronskian Algebra and Interlacing Preliminaries -/

/-- Polynomial Wronskian `W(g, f) = g' * f - g * f'`. -/
noncomputable def W (g f : Polynomial ℝ) : Polynomial ℝ :=
  g.derivative * f - g * f.derivative

@[simp] lemma W_self (f : Polynomial ℝ) : W f f = 0 := by unfold W; ring
lemma W_skew (f g : Polynomial ℝ) : W f g = -W g f := by unfold W; ring
@[simp] lemma W_zero_left (g : Polynomial ℝ) : W 0 g = 0 := by unfold W; simp
@[simp] lemma W_zero_right (f : Polynomial ℝ) : W f 0 = 0 := by unfold W; simp
lemma W_add_left (f₁ f₂ g : Polynomial ℝ) : W (f₁ + f₂) g = W f₁ g + W f₂ g := by
  unfold W; simp [derivative_add]; ring
lemma W_add_right (f g₁ g₂ : Polynomial ℝ) : W f (g₁ + g₂) = W f g₁ + W f g₂ := by
  unfold W; simp [derivative_add]; ring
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
lemma W_mul_left_self (q f : Polynomial ℝ) : W (q * f) f = q.derivative * f ^ 2 := by
  unfold W; simp [derivative_mul]; ring
lemma W_X_mul_self (f : Polynomial ℝ) : W (X * f) f = f ^ 2 := by
  rw [W_mul_left_self, derivative_X, one_mul]
lemma W_X_sub_C_mul_self (a : ℝ) (p : Polynomial ℝ) : W p ((X - C a) * p) = -p ^ 2 := by
  rw [W_skew, W_mul_left_self, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
lemma W_X_mul_X_mul (g f : Polynomial ℝ) : W (X * g) (X * f) = X ^ 2 * W g f := by
  unfold W; simp [derivative_mul, derivative_X]; ring

lemma eval_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

lemma natDegree_sum_lt {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) {d : ℕ} (hd : 0 < d)
    (hf : ∀ i ∈ s, (f i).natDegree < d) :
    (∑ i ∈ s, f i).natDegree < d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (hf a (Finset.mem_insert_self a s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

/-- A polynomial `f` is real-rooted with simple roots `α : Fin d → ℝ` and positive leading coeff. -/
structure RealRooted (f : Polynomial ℝ) (d : ℕ) (α : Fin d → ℝ) : Prop where
  lc_pos : 0 < f.leadingCoeff
  strictMono : StrictMono α
  factor : f = C f.leadingCoeff * ∏ i : Fin d, (X - C (α i))

lemma RealRooted.ne_zero {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RealRooted f d α) : f ≠ 0 := by
  intro h; have := hf.lc_pos; rw [h] at this; simp at this

lemma RealRooted.natDegree_eq {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RealRooted f d α) : f.natDegree = d := by
  conv_lhs => rw [hf.factor]
  rw [natDegree_C_mul (ne_of_gt hf.lc_pos)]
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (α i))]
  simp

lemma RealRooted.eval_eq {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RealRooted f d α) (t : ℝ) :
    f.eval t = f.leadingCoeff * ∏ i : Fin d, (t - α i) := by
  conv_lhs => rw [hf.factor]
  simp [eval_prod]

lemma RealRooted.eval_root {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RealRooted f d α) (k : Fin d) : f.eval (α k) = 0 := by
  rw [hf.eval_eq, Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (α k)), mul_zero]

lemma RealRooted.unique_roots {f : Polynomial ℝ} {d : ℕ} {α β : Fin d → ℝ}
    (hf1 : RealRooted f d α) (hf2 : RealRooted f d β) : α = β := by
  -- Both `α` and `β` are strictly increasing enumerations of the exact same root set!
  have hmem : ∀ i : Fin d, ∃ j : Fin d, α i = β j := by
    intro i
    have h0 := hf1.eval_root i
    rw [hf2.eval_eq] at h0
    have hprod : ∏ j : Fin d, (α i - β j) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (ne_of_gt hf2.lc_pos)
    rcases Finset.prod_eq_zero_iff.mp hprod with ⟨j, _, hj⟩
    exact ⟨j, sub_eq_zero.mp hj⟩
  have hmem' : ∀ j : Fin d, ∃ i : Fin d, β j = α i := by
    intro j
    have h0 := hf2.eval_root j
    rw [hf1.eval_eq] at h0
    have hprod : ∏ i : Fin d, (β j - α i) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (ne_of_gt hf1.lc_pos)
    rcases Finset.prod_eq_zero_iff.mp hprod with ⟨i, _, hi⟩
    exact ⟨i, sub_eq_zero.mp hi⟩
  -- Two strictly monotone functions `Fin d → ℝ` with identical images are equal
  have himg : univ.image α = univ.image β := by
    ext x; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; rcases hmem i with ⟨j, hj⟩; exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩; rcases hmem' j with ⟨i, hi⟩; exact ⟨i, hi.symm⟩
  funext k
  have hcard_eq : ∀ x : ℝ, (univ.filter (fun i : Fin d => α i < x)).card =
      (univ.filter (fun j : Fin d => β j < x)).card := by
    intro x
    have h1 : (univ.filter (fun i : Fin d => α i < x)).card =
        ((univ.image α).filter (fun y => y < x)).card := by
      apply Finset.card_bij (fun i _ => α i)
      · intro i hi; simp only [mem_filter, mem_image, mem_univ, true_and] at hi ⊢
        exact ⟨⟨i, rfl⟩, hi⟩
      · intro a _ b _ h; exact hf1.strictMono.injective h
      · intro y hy; simp only [mem_filter, mem_image, mem_univ, true_and] at hy
        rcases hy.1 with ⟨i, rfl⟩; exact ⟨i, by simp [hy.2], rfl⟩
    have h2 : (univ.filter (fun j : Fin d => β j < x)).card =
        ((univ.image β).filter (fun y => y < x)).card := by
      apply Finset.card_bij (fun j _ => β j)
      · intro j hj; simp only [mem_filter, mem_image, mem_univ, true_and] at hj ⊢
        exact ⟨⟨j, rfl⟩, hj⟩
      · intro a _ b _ h; exact hf2.strictMono.injective h
      · intro y hy; simp only [mem_filter, mem_image, mem_univ, true_and] at hy
        rcases hy.1 with ⟨j, rfl⟩; exact ⟨j, by simp [hy.2], rfl⟩
    rw [h1, himg, ← h2]
  rcases hmem k with ⟨j, hj⟩
  have hk_card : (univ.filter (fun i : Fin d => α i < α k)).card = k.val := by
    have hbij : (univ.filter (fun i : Fin d => α i < α k)).card = (range k.val).card := by
      apply Finset.card_bij (fun i _ => i.val)
      · intro i hi; simp only [mem_filter, mem_univ, true_and, mem_range] at hi ⊢
        exact hf1.strictMono.lt_iff_lt.mp hi
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; simp only [mem_range] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1.strictMono hm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hj_card : (univ.filter (fun i : Fin d => β i < β j)).card = j.val := by
    have hbij : (univ.filter (fun i : Fin d => β i < β j)).card = (range j.val).card := by
      apply Finset.card_bij (fun i _ => i.val)
      · intro i hi; simp only [mem_filter, mem_univ, true_and, mem_range] at hi ⊢
        exact hf2.strictMono.lt_iff_lt.mp hi
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; simp only [mem_range] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2.strictMono hm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have heq_kj : k = j := Fin.ext (by rw [← hk_card, ← hj_card, ← hj]; exact hcard_eq (α k))
  rw [hj, heq_kj]

/-- Derivative of `∏ i ∈ s, (X - C (α i))` is `∑ k ∈ s, ∏ j ∈ s.erase k, (X - C (α j))`. -/
lemma derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → ℝ) :
    (∏ i ∈ s, (X - C (α i))).derivative =
      ∑ k ∈ s, ∏ j ∈ s.erase k, (X - C (α j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k hk
    have hak : a ≠ k := fun h => ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hak, Finset.prod_insert (by simp [ha])]

lemma RealRooted.eval_deriv_root {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RealRooted f d α) (k : Fin d) :
    f.derivative.eval (α k) = f.leadingCoeff * ∏ j ∈ univ.erase k, (α k - α j) := by
  conv_lhs => rw [hf.factor]
  rw [derivative_C_mul, eval_mul, eval_C, derivative_prod_X_sub_C, eval_sum_eq]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [eval_prod]
  · intro b _ hbk
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hbk.symm, Finset.mem_univ k⟩) (by simp)
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Sign of `∏ j ≠ k, (α k - α j)` is `(-1)^(d - 1 - k.val)`. -/
lemma sign_prod_sub_of_strictMono {d : ℕ} {α : Fin d → ℝ} (hα : StrictMono α) (k : Fin d) :
    0 < (-1 : ℝ) ^ (d - 1 - k.val) * ∏ j ∈ univ.erase k, (α k - α j) := by
  have hsplit : univ.erase k =
      (univ.filter (fun j : Fin d => j < k)) ∪ (univ.filter (fun j : Fin d => k < j)) := by
    ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (univ.filter (fun j : Fin d => j < k))
      (univ.filter (fun j : Fin d => k < j)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
  rw [hsplit, Finset.prod_union hdisj]
  have hcard : (univ.filter (fun j : Fin d => k < j)).card = d - 1 - k.val := by
    have hbij : (univ.filter (fun j : Fin d => k < j)).card = (Ico (k.val + 1) d).card := by
      apply Finset.card_bij (fun j _ => j.val)
      · intro j hj; simp only [mem_filter, mem_Ico] at hj ⊢; exact ⟨hj.2, j.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; simp only [mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hpos1 : 0 < ∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - α j) :=
    Finset.prod_pos fun j hj => sub_pos.mpr (hα (Finset.mem_filter.mp hj).2)
  have hpos2 : 0 < (-1 : ℝ) ^ (d - 1 - k.val) *
      ∏ j ∈ univ.filter (fun j : Fin d => k < j), (α k - α j) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_pos
    intro j hj
    have hlt : α k < α j := hα (Finset.mem_filter.mp hj).2
    linarith
  have hrearr :
      (-1 : ℝ) ^ (d - 1 - k.val) *
        ((∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - α j)) *
          ∏ j ∈ univ.filter (fun j : Fin d => k < j), (α k - α j)) =
      (∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - α j)) *
        ((-1 : ℝ) ^ (d - 1 - k.val) *
          ∏ j ∈ univ.filter (fun j : Fin d => k < j), (α k - α j)) := by ring
  rw [hrearr]
  exact mul_pos hpos1 hpos2

lemma RealRooted.sign_deriv_root {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RealRooted f d α) (k : Fin d) :
    0 < (-1 : ℝ) ^ (d - 1 - k.val) * f.derivative.eval (α k) := by
  rw [hf.eval_deriv_root]
  have h := sign_prod_sub_of_strictMono hf.strictMono k
  have hre : (-1 : ℝ) ^ (d - 1 - k.val) * (f.leadingCoeff * ∏ j ∈ univ.erase k, (α k - α j)) =
      f.leadingCoeff * ((-1 : ℝ) ^ (d - 1 - k.val) * ∏ j ∈ univ.erase k, (α k - α j)) := by ring
  rw [hre]
  exact mul_pos hf.lc_pos h

lemma RealRooted.deriv_root_ne_zero {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RealRooted f d α) (k : Fin d) : f.derivative.eval (α k) ≠ 0 := by
  intro h; have := hf.sign_deriv_root k; rw [h, mul_zero] at this; exact lt_irrefl 0 this

/-- Strict interlacing of root tuples `α : Fin d → ℝ` and `β : Fin e → ℝ`. -/
def RootsStrictInterlace {d e : ℕ} (α : Fin d → ℝ) (β : Fin e → ℝ) : Prop :=
  (∃ h : e = d, 0 < d ∧
    (∀ k : Fin d, α k < β (k.cast h.symm)) ∧
    (∀ (k : Fin d) (hk : k.val + 1 < d), β (k.cast h.symm) < α ⟨k.val + 1, hk⟩)) ∨
  (∃ h : e = d + 1,
    (∀ k : Fin d, β ⟨k.val, by omega⟩ < α k) ∧
    (∀ k : Fin d, α k < β ⟨k.val + 1, by omega⟩))

/-- Weak interlacing of root tuples `α : Fin d → ℝ` and `β : Fin e → ℝ`. -/
def RootsWeakInterlace {d e : ℕ} (α : Fin d → ℝ) (β : Fin e → ℝ) : Prop :=
  (∃ h : e = d,
    (∀ k : Fin d, α k ≤ β (k.cast h.symm)) ∧
    (∀ (k : Fin d) (hk : k.val + 1 < d), β (k.cast h.symm) ≤ α ⟨k.val + 1, hk⟩)) ∨
  (∃ h : e = d + 1,
    (∀ k : Fin d, β ⟨k.val, by omega⟩ ≤ α k) ∧
    (∀ k : Fin d, α k ≤ β ⟨k.val + 1, by omega⟩))

lemma RootsStrictInterlace.toWeak {d e : ℕ} {α : Fin d → ℝ} {β : Fin e → ℝ}
    (h : RootsStrictInterlace α β) : RootsWeakInterlace α β := by
  rcases h with ⟨heq, _, h1, h2⟩ | ⟨heq, h1, h2⟩
  · exact Or.inl ⟨heq, fun k => le_of_lt (h1 k), fun k hk => le_of_lt (h2 k hk)⟩
  · exact Or.inr ⟨heq, fun k => le_of_lt (h1 k), fun k => le_of_lt (h2 k)⟩

/-- Sign of `g(α k)` when `α` strictly interlaces `β`: `(-1)^(d - k.val) * g(α k) > 0`. -/
lemma sign_eval_of_interlace {g : Polynomial ℝ} {d e : ℕ} {α : Fin d → ℝ} {β : Fin e → ℝ}
    (hg : RealRooted g e β) (hint : RootsStrictInterlace α β) (k : Fin d) :
    0 < (-1 : ℝ) ^ (d - k.val) * g.eval (α k) := by
  rw [hg.eval_eq]
  have hre : (-1 : ℝ) ^ (d - k.val) * (g.leadingCoeff * ∏ j : Fin e, (α k - β j)) =
      g.leadingCoeff * ((-1 : ℝ) ^ (d - k.val) * ∏ j : Fin e, (α k - β j)) := by ring
  rw [hre]
  refine mul_pos hg.lc_pos ?_
  rcases hint with ⟨heq, _, hlt1, hlt2⟩ | ⟨heq, hlt1, hlt2⟩
  · cases heq
    have hsplit : (univ : Finset (Fin d)) =
        (univ.filter (fun j : Fin d => j < k)) ∪ (univ.filter (fun j : Fin d => k ≤ j)) := by
      ext j; simp only [mem_univ, mem_union, mem_filter, true_and]; exact (iff_true_intro (lt_or_ge j k)).symm
    have hdisj : Disjoint (univ.filter (fun j : Fin d => j < k))
        (univ.filter (fun j : Fin d => k ≤ j)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [mem_filter] at h1 h2; exact not_lt_of_ge h2.2 h1.2
    rw [hsplit, Finset.prod_union hdisj]
    have hcard : (univ.filter (fun j : Fin d => k ≤ j)).card = d - k.val := by
      have hbij : (univ.filter (fun j : Fin d => k ≤ j)).card = (Ico k.val d).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj; simp only [mem_filter, mem_Ico] at hj ⊢; exact ⟨hj.2, j.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm; simp only [mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have hpos1 : 0 < ∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - β j) := by
      apply Finset.prod_pos; intro j hj
      have hjk : j.val < k.val := (Finset.mem_filter.mp hj).2
      have h1 : β ⟨k.val - 1, by omega⟩ < α k := by
        have := hlt2 ⟨k.val - 1, by omega⟩ (by dsimp; omega)
        simpa [show k.val - 1 + 1 = k.val by omega] using this
      have h2 : β j ≤ β ⟨k.val - 1, by omega⟩ := hg.strictMono.monotone (show j.val ≤ k.val - 1 by omega)
      linarith
    have hpos2 : 0 < (-1 : ℝ) ^ (d - k.val) *
        ∏ j ∈ univ.filter (fun j : Fin d => k ≤ j), (α k - β j) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_pos; intro j hj
      have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
      have h1 : α k < β k := hlt1 k
      have h2 : β k ≤ β j := hg.strictMono.monotone hkj
      linarith
    have hre2 : (-1 : ℝ) ^ (d - k.val) *
        ((∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - β j)) *
          ∏ j ∈ univ.filter (fun j : Fin d => k ≤ j), (α k - β j)) =
      (∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - β j)) *
        ((-1 : ℝ) ^ (d - k.val) *
          ∏ j ∈ univ.filter (fun j : Fin d => k ≤ j), (α k - β j)) := by ring
    rw [hre2]; exact mul_pos hpos1 hpos2
  · cases heq
    have hsplit : (univ : Finset (Fin (d + 1))) =
        (univ.filter (fun j : Fin (d + 1) => j.val ≤ k.val)) ∪
        (univ.filter (fun j : Fin (d + 1) => k.val < j.val)) := by
      ext j; simp only [mem_univ, mem_union, mem_filter, true_and]
      exact (iff_true_intro (le_or_gt j.val k.val)).symm
    have hdisj : Disjoint (univ.filter (fun j : Fin (d + 1) => j.val ≤ k.val))
        (univ.filter (fun j : Fin (d + 1) => k.val < j.val)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [mem_filter] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hcard : (univ.filter (fun j : Fin (d + 1) => k.val < j.val)).card = d - k.val := by
      have hbij : (univ.filter (fun j : Fin (d + 1) => k.val < j.val)).card = (Ico (k.val + 1) (d + 1)).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj; simp only [mem_filter, mem_Ico] at hj ⊢; exact ⟨hj.2, j.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm; simp only [mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    have hpos1 : 0 < ∏ j ∈ univ.filter (fun j : Fin (d + 1) => j.val ≤ k.val), (α k - β j) := by
      apply Finset.prod_pos; intro j hj
      have hjk : j.val ≤ k.val := (Finset.mem_filter.mp hj).2
      have h1 : β ⟨k.val, by omega⟩ < α k := hlt1 k
      have h2 : β j ≤ β ⟨k.val, by omega⟩ := hg.strictMono.monotone hjk
      linarith
    have hpos2 : 0 < (-1 : ℝ) ^ (d - k.val) *
        ∏ j ∈ univ.filter (fun j : Fin (d + 1) => k.val < j.val), (α k - β j) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_pos; intro j hj
      have hkj : k.val < j.val := (Finset.mem_filter.mp hj).2
      have h1 : α k < β ⟨k.val + 1, by omega⟩ := hlt2 k
      have h2 : β ⟨k.val + 1, by omega⟩ ≤ β j := hg.strictMono.monotone (show k.val + 1 ≤ j.val by omega)
      linarith
    have hre2 : (-1 : ℝ) ^ (d - k.val) *
        ((∏ j ∈ univ.filter (fun j : Fin (d + 1) => j.val ≤ k.val), (α k - β j)) *
          ∏ j ∈ univ.filter (fun j : Fin (d + 1) => k.val < j.val), (α k - β j)) =
      (∏ j ∈ univ.filter (fun j : Fin (d + 1) => j.val ≤ k.val), (α k - β j)) *
        ((-1 : ℝ) ^ (d - k.val) *
          ∏ j ∈ univ.filter (fun j : Fin (d + 1) => k.val < j.val), (α k - β j)) := by ring
    rw [hre2]; exact mul_pos hpos1 hpos2

/-- A polynomial of degree `< d` vanishing at `d` distinct points is `0`. -/
lemma eq_zero_of_natDegree_lt_of_eval_eq_zero {p : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hα : StrictMono α) (hdeg : p = 0 ∨ p.natDegree < d) (hroot : ∀ k : Fin d, p.eval (α k) = 0) :
    p = 0 := by
  rcases hdeg with rfl | hlt
  · rfl
  · by_contra hne
    have hcard : d ≤ p.roots.card := by
      have hinj : Function.Injective α := hα.injective
      have hsub : (univ.image α).val ⊆ p.roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        rcases hx with ⟨k, _, rfl⟩
        exact (mem_roots hne).mpr (hroot k)
      calc d = (univ.image α).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        _ = (univ.image α).val.card := rfl
        _ ≤ p.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    have hle := Polynomial.card_roots' p
    omega

/-- **Lemma 1.1(1) (Wronskian Necessity):**
    If `f ≺_str g`, then `W(g, f)(t) > 0` for all `t ∈ ℝ`. -/
theorem lemma_1_1_necessity {f g : Polynomial ℝ} {d e : ℕ} {α : Fin d → ℝ} {β : Fin e → ℝ}
    (hf : RealRooted f d α) (hg : RealRooted g e β) (hint : RootsStrictInterlace α β) :
    ∀ t : ℝ, 0 < (W g f).eval t := by
  by_cases hd0 : d = 0
  · subst hd0
    rcases hint with ⟨_, h0, _, _⟩ | ⟨heq, _, _⟩
    · omega
    · cases heq
      have hf0 : f = C f.leadingCoeff := by
        have := hf.factor; simp at this; exact this
      have hg1 : g = C g.leadingCoeff * (X - C (β 0)) := by
        have := hg.factor; simp at this; exact this
      intro t
      rw [hf0, hg1]
      unfold W
      simp [derivative_C, derivative_sub, derivative_X]
      exact mul_pos hg.lc_pos hf.lc_pos
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  set p : Fin d → Polynomial ℝ := fun k => C f.leadingCoeff * ∏ j ∈ univ.erase k, (X - C (α j))
  have hp_mul : ∀ k : Fin d, (X - C (α k)) * p k = f := by
    intro k
    dsimp only [p]
    conv_rhs => rw [hf.factor]
    have : (X - C (α k)) * (C f.leadingCoeff * ∏ j ∈ univ.erase k, (X - C (α j))) =
        C f.leadingCoeff * ((X - C (α k)) * ∏ j ∈ univ.erase k, (X - C (α j))) := by ring
    rw [this, Finset.mul_prod_erase univ (fun j => X - C (α j)) (Finset.mem_univ k)]
  have hp_eval_self : ∀ k : Fin d, (p k).eval (α k) = f.derivative.eval (α k) := by
    intro k; rw [hf.eval_deriv_root]; dsimp only [p]; simp [eval_prod]
  have hp_eval_ne : ∀ k m : Fin d, m ≠ k → (p k).eval (α m) = 0 := by
    intro k m hmk; dsimp only [p]; simp only [eval_mul, eval_C, eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩) (by simp), mul_zero]
  have hp_deg : ∀ k : Fin d, (p k).natDegree < d := by
    intro k; dsimp only [p]
    rw [natDegree_C_mul (ne_of_gt hf.lc_pos),
      natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (α j))]
    simp; omega
  set q := g / f
  set r := g % f
  have hdiv : q * f + r = g := by
    have := EuclideanDomain.div_add_mod g f
    rw [mul_comm] at this; exact this
  have hr_deg : r = 0 ∨ r.natDegree < d := by
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      have hlt := Polynomial.degree_mod_lt g hf.ne_zero
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf.ne_zero,
        hf.natDegree_eq] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  set R : Polynomial ℝ := ∑ k : Fin d, C (g.eval (α k) / f.derivative.eval (α k)) * p k
  have hR_deg : R.natDegree < d := by
    apply natDegree_sum_lt univ _ hdpos
    intro k _
    by_cases hc : g.eval (α k) / f.derivative.eval (α k) = 0
    · simp [hc, hdpos]
    · rw [natDegree_C_mul hc]; exact hp_deg k
  have hr_eq_R : r = R := by
    have hdiff_deg : r - R = 0 ∨ (r - R).natDegree < d := by
      by_cases h0 : r - R = 0
      · exact Or.inl h0
      · right
        refine lt_of_le_of_lt (natDegree_sub_le r R) (max_lt ?_ hR_deg)
        rcases hr_deg with h | h
        · simp [h, hdpos]
        · exact h
    have hdiff_zero : r - R = 0 := by
      refine eq_zero_of_natDegree_lt_of_eval_eq_zero hf.strictMono hdiff_deg ?_
      intro m
      rw [eval_sub]
      have hrm : r.eval (α m) = g.eval (α m) := by
        have := congrArg (eval (α m)) hdiv
        simp [hf.eval_root] at this; exact this
      have hRm : R.eval (α m) = g.eval (α m) := by
        dsimp only [R]; rw [eval_sum_eq, Finset.sum_eq_single m]
        · rw [eval_mul, eval_C, hp_eval_self, div_mul_cancel₀ _ (hf.deriv_root_ne_zero m)]
        · intro k _ hkm; rw [eval_mul, hp_eval_ne k m hkm.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ m) h
      linarith
    exact sub_eq_zero.mp hdiff_zero
  have hW_eq : W g f = q.derivative * f ^ 2 +
      ∑ k : Fin d, C (-(g.eval (α k) / f.derivative.eval (α k))) * (p k) ^ 2 := by
    conv_lhs => rw [← hdiv, hr_eq_R]
    rw [W_add_left, W_mul_left_self]
    congr 1
    dsimp only [R]
    rw [W_sum_left]
    apply Finset.sum_congr rfl; intro k _
    rw [W_C_mul_left]
    have hWpk : W (p k) f = -(p k) ^ 2 := by
      conv_lhs => rw [← hp_mul k]
      exact W_X_sub_C_mul_self (α k) (p k)
    rw [hWpk, map_neg]; ring
  have hq_deriv_nonneg : ∀ t : ℝ, 0 ≤ q.derivative.eval t := by
    have hq_deg : q.natDegree ≤ 1 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hqf_deg : (q * f).natDegree ≤ e := by
          have : q * f = g - r := by linear_combination hdiv
          rw [this]
          refine le_trans (natDegree_sub_le g r) (max_le hg.natDegree_eq.le ?_)
          rcases hr_deg with h | h
          · simp [h]
          · rcases hint with ⟨heq, _, _, _⟩ | ⟨heq, _, _⟩ <;> omega
        rw [natDegree_mul hq0 hf.ne_zero, hf.natDegree_eq] at hqf_deg
        rcases hint with ⟨heq, _, _, _⟩ | ⟨heq, _, _⟩ <;> omega
    by_cases hq1 : q.natDegree = 1
    · have hq_form : q = C q.leadingCoeff * X + C (q.coeff 0) := by
        ext i; rcases i with _ | _ | i
        · simp
        · simp [leadingCoeff, hq1]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i + 2)]
      have hq_lc : 0 < q.leadingCoeff := by
        have hqf0 : q ≠ 0 := by intro h; rw [h] at hq1; simp at hq1
        have hqf_eq : (q * f).leadingCoeff = g.leadingCoeff := by
          by_cases hr0 : r = 0
          · rw [← hdiv, hr0, add_zero]
          · have hlt : r.degree < (q * f).degree := by
              rw [degree_eq_natDegree hr0, degree_eq_natDegree (mul_ne_zero hqf0 hf.ne_zero),
                natDegree_mul hqf0 hf.ne_zero, hq1, hf.natDegree_eq]
              rcases hr_deg with h | h
              · exact absurd h hr0
              · exact WithBot.coe_lt_coe.mpr (show r.natDegree < 1 + d by omega)
            rw [← hdiv, add_comm, leadingCoeff_add_of_degree_lt hlt]
        rw [leadingCoeff_mul] at hqf_eq
        have : 0 < q.leadingCoeff * f.leadingCoeff := hqf_eq.symm ▸ hg.lc_pos
        exact pos_of_mul_pos_left this hf.lc_pos.le
      intro t
      conv_rhs => rw [hq_form]
      simp [derivative_add, derivative_X, derivative_C, hq_lc.le]
    · have hq0 : q.natDegree = 0 := by omega
      have hq_form : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq0
      intro t; rw [hq_form]; simp
  have hres_pos : ∀ k : Fin d, 0 < -(g.eval (α k) / f.derivative.eval (α k)) := by
    intro k
    have h1 := hf.sign_deriv_root k
    have h2 := sign_eval_of_interlace hg hint k
    have hprod : 0 < (-1 : ℝ) ^ (d - 1 - k.val) * (-1 : ℝ) ^ (d - k.val) *
        (f.derivative.eval (α k) * g.eval (α k)) := by
      have : (-1 : ℝ) ^ (d - 1 - k.val) * (-1 : ℝ) ^ (d - k.val) *
          (f.derivative.eval (α k) * g.eval (α k)) =
          ((-1 : ℝ) ^ (d - 1 - k.val) * f.derivative.eval (α k)) *
          ((-1 : ℝ) ^ (d - k.val) * g.eval (α k)) := by ring
      rw [this]; exact mul_pos h1 h2
    have hsign : (-1 : ℝ) ^ (d - 1 - k.val) * (-1 : ℝ) ^ (d - k.val) = -1 := by
      rw [← pow_add, show d - 1 - k.val + (d - k.val) = 2 * (d - 1 - k.val) + 1 by omega,
        pow_add, pow_mul]; norm_num
    rw [hsign] at hprod
    have hdiv_neg : g.eval (α k) / f.derivative.eval (α k) < 0 := by
      exact div_neg_iff.mpr (by
        rcases lt_or_gt_of_ne (hf.deriv_root_ne_zero k) with hlt | hgt
        · exact Or.inl ⟨by nlinarith, hlt⟩
        · exact Or.inr ⟨by nlinarith, hgt⟩)
    linarith
  intro t
  rw [hW_eq, eval_add, eval_mul, eval_sum_eq]
  have h1 : 0 ≤ q.derivative.eval t * (f ^ 2).eval t := by
    rw [eval_pow]; exact mul_nonneg (hq_deriv_nonneg t) (sq_nonneg _)
  have h2 : 0 < ∑ k : Fin d, (C (-(g.eval (α k) / f.derivative.eval (α k))) * (p k) ^ 2).eval t := by
    have hex : ∃ k : Fin d, (p k).eval t ≠ 0 := by
      by_cases hmem : ∃ k : Fin d, α k = t
      · rcases hmem with ⟨k, rfl⟩
        exact ⟨k, by rw [hp_eval_self]; exact hf.deriv_root_ne_zero k⟩
      · refine ⟨⟨0, hdpos⟩, ?_⟩
        dsimp only [p]; simp only [eval_mul, eval_C, eval_prod]
        apply mul_ne_zero (ne_of_gt hf.lc_pos)
        rw [Finset.prod_ne_zero_iff]
        intro j _
        simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr (fun h => hmem ⟨j, h.symm⟩)
    rcases hex with ⟨k₀, hk₀⟩
    apply Finset.sum_pos'
    · intro k _; simp only [eval_mul, eval_C, eval_pow]
      exact mul_nonneg (hres_pos k).le (sq_nonneg _)
    · refine ⟨k₀, Finset.mem_univ k₀, ?_⟩
      simp only [eval_mul, eval_C, eval_pow]
      exact mul_pos (hres_pos k₀) (sq_pos_of_ne_zero hk₀)
  linarith

/-- Constructing `RealRooted g e β` from `e` strictly increasing roots of a degree-`e` polynomial. -/
lemma realRooted_of_roots {g : Polynomial ℝ} {e : ℕ} {β : Fin e → ℝ}
    (hlc : 0 < g.leadingCoeff) (hdeg : g.natDegree = e)
    (hmono : StrictMono β) (hroot : ∀ i : Fin e, g.eval (β i) = 0) :
    RealRooted g e β := by
  refine ⟨hlc, hmono, ?_⟩
  set P : Polynomial ℝ := ∏ i : Fin e, (X - C (β i))
  have hP_monic : P.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (β i))
  have hP_deg : P.natDegree = e := by
    dsimp only [P]
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (β i))]; simp
  have hdiff_deg : g - C g.leadingCoeff * P = 0 ∨ (g - C g.leadingCoeff * P).natDegree < e := by
    by_cases h0 : g - C g.leadingCoeff * P = 0
    · exact Or.inl h0
    · right
      have hCP_deg : (C g.leadingCoeff * P).natDegree = e := by
        rw [natDegree_C_mul (ne_of_gt hlc), hP_deg]
      have hCP_lc : (C g.leadingCoeff * P).leadingCoeff = g.leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_C, hP_monic.leadingCoeff, mul_one]
      have hle : (g - C g.leadingCoeff * P).natDegree ≤ e :=
        le_trans (natDegree_sub_le _ _) (max_le hdeg.le hCP_deg.le)
      have hne_deg : (g - C g.leadingCoeff * P).natDegree ≠ e := by
        intro heq
        have hcoeff : (g - C g.leadingCoeff * P).coeff e = 0 := by
          rw [coeff_sub]
          have h1 : g.coeff e = g.leadingCoeff := by rw [← hdeg]; rfl
          have h2 : (C g.leadingCoeff * P).coeff e = g.leadingCoeff := by
            rw [← hCP_deg]; exact hCP_lc
          rw [h1, h2, sub_self]
        have hlc0 : (g - C g.leadingCoeff * P).leadingCoeff = 0 := by
          rw [leadingCoeff, heq, hcoeff]
        exact h0 (leadingCoeff_eq_zero.mp hlc0)
      omega
  have hdiff_zero : g - C g.leadingCoeff * P = 0 := by
    refine eq_zero_of_natDegree_lt_of_eval_eq_zero hmono hdiff_deg ?_
    intro k
    rw [eval_sub, hroot k, eval_mul, eval_C]
    dsimp only [P]; rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ k) (by simp)]
    ring
  exact sub_eq_zero.mp hdiff_zero

/-- Intermediate Value Theorem helper: opposite signs on `a < b` yield a root in `(a, b)`. -/
lemma exists_root_Ioo_of_mul_neg {g : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hsign : g.eval a * g.eval b < 0) : ∃ x, a < x ∧ x < b ∧ g.eval x = 0 := by
  have hcont : ContinuousOn (fun x => g.eval x) (Set.Icc a b) := g.continuous.continuousOn
  rcases lt_or_gt_of_ne (show g.eval a ≠ 0 by intro h; rw [h, zero_mul] at hsign; exact lt_irrefl 0 hsign) with ha | ha
  · have hb : 0 < g.eval b := by nlinarith
    have hmem : (0 : ℝ) ∈ Set.Ioo (g.eval a) (g.eval b) := ⟨ha, hb⟩
    rcases intermediate_value_Ioo hab.le hcont hmem with ⟨x, ⟨hax, hxb⟩, hx⟩
    exact ⟨x, hax, hxb, hx⟩
  · have hb : g.eval b < 0 := by nlinarith
    have hmem : (0 : ℝ) ∈ Set.Ioo (g.eval b) (g.eval a) := ⟨hb, ha⟩
    rcases intermediate_value_Ioo' hab.le hcont hmem with ⟨x, ⟨hax, hxb⟩, hx⟩
    exact ⟨x, hax, hxb, hx⟩

/-- A polynomial with positive leading coefficient and degree `≥ 1` is eventually positive at `+∞`. -/
lemma exists_pos_gt {g : Polynomial ℝ} (hlc : 0 < g.leadingCoeff) (hdeg : 1 ≤ g.natDegree) (M : ℝ) :
    ∃ x, M < x ∧ 0 < g.eval x := by
  have hne : g ≠ 0 := by intro h; rw [h] at hlc; simp at hlc
  have hdeg_pos : 0 < g.degree := by
    rw [degree_eq_natDegree hne]; exact WithBot.coe_pos.mpr (show (0 : ℕ) < g.natDegree by omega)
  have htend : Tendsto (fun x => g.eval x) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos hlc.le
  rw [Filter.tendsto_atTop_atTop] at htend
  rcases htend 1 with ⟨B, hB⟩
  exact ⟨max M B + 1, by linarith [le_max_left M B], by linarith [hB (max M B + 1) (by linarith [le_max_right M B])]⟩

/-- At `-∞`, `(-1)^(g.natDegree) * g(x) → +∞` when `g.leadingCoeff > 0` and `g.natDegree ≥ 1`. -/
lemma exists_sign_lt {g : Polynomial ℝ} (hlc : 0 < g.leadingCoeff) (hdeg : 1 ≤ g.natDegree) (M : ℝ) :
    ∃ x, x < M ∧ 0 < (-1 : ℝ) ^ g.natDegree * g.eval x := by
  set h : Polynomial ℝ := C ((-1 : ℝ) ^ g.natDegree) * g.comp (-X)
  have hdeg_comp : (g.comp (-X)).natDegree = g.natDegree := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have hlc_comp : (g.comp (-X)).leadingCoeff = (-1 : ℝ) ^ g.natDegree * g.leadingCoeff := by
    have h1 : (-X : Polynomial ℝ) = C (-1 : ℝ) * X := by simp
    rw [h1, leadingCoeff_comp (by simp : (C (-1 : ℝ) * X).natDegree ≠ 0)]
    simp [mul_comm]
  have h_lc : 0 < h.leadingCoeff := by
    dsimp only [h]
    rw [leadingCoeff_mul, leadingCoeff_C, hlc_comp]
    have hsq : (-1 : ℝ) ^ g.natDegree * (-1 : ℝ) ^ g.natDegree = 1 := by
      rw [← mul_pow]; norm_num
    have : (-1 : ℝ) ^ g.natDegree * ((-1 : ℝ) ^ g.natDegree * g.leadingCoeff) =
        ((-1 : ℝ) ^ g.natDegree * (-1 : ℝ) ^ g.natDegree) * g.leadingCoeff := by ring
    rw [this, hsq, one_mul]; exact hlc
  have h_deg : 1 ≤ h.natDegree := by
    dsimp only [h]
    rw [natDegree_C_mul (pow_ne_zero _ (by norm_num)), hdeg_comp]
    exact hdeg
  rcases exists_pos_gt h_lc h_deg (-M) with ⟨y, hyM, hypos⟩
  refine ⟨-y, by linarith, ?_⟩
  dsimp only [h] at hypos
  simpa [eval_comp] using hypos

/-- **Lemma 1.1(2) (Wronskian Sufficiency):**
    If `f` is real-rooted with simple roots `α`, `g.leadingCoeff > 0`,
    `deg g ∈ {d, d + 1}` (with `0 < d` if `deg g = d`), and `W(g, f)(α k) > 0` for all `k`,
    then `g` is real-rooted with simple roots `β` and `α ≺_str β`. -/
theorem lemma_1_1_sufficiency {f g : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RealRooted f d α) (hg_lc : 0 < g.leadingCoeff)
    (hdeg : (g.natDegree = d ∧ 0 < d) ∨ g.natDegree = d + 1)
    (hW : ∀ k : Fin d, 0 < (W g f).eval (α k)) :
    ∃ β : Fin g.natDegree → ℝ, RealRooted g g.natDegree β ∧ RootsStrictInterlace α β := by
  by_cases hd0 : d = 0
  · subst hd0
    rcases hdeg with ⟨_, h0⟩ | hdeg1
    · omega
    · set r0 : ℝ := -(g.coeff 0) / g.leadingCoeff
      set β : Fin g.natDegree → ℝ := fun _ => r0
      have hroot : ∀ i : Fin g.natDegree, g.eval (β i) = 0 := by
        intro i
        have hg_form : g = C g.leadingCoeff * X + C (g.coeff 0) := by
          ext m; rcases m with _ | _ | m
          · simp
          · simp [leadingCoeff, hdeg1]
          · simp [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < m + 2)]
        conv_lhs => rw [hg_form]
        simp only [eval_add, eval_mul, eval_C, eval_X, β, r0]
        field_simp [ne_of_gt hg_lc]; ring
      have hmono : StrictMono β := fun a b hab => absurd hab (by omega)
      refine ⟨β, realRooted_of_roots hg_lc rfl hmono hroot, Or.inr ⟨hdeg1, ?_, ?_⟩⟩
      · intro k; exact Fin.elim0 k
      · intro k; exact Fin.elim0 k
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hgsign : ∀ k : Fin d, 0 < (-1 : ℝ) ^ (d - k.val) * g.eval (α k) := by
    intro k
    have h1 := hf.sign_deriv_root k
    have hWk : 0 < -g.eval (α k) * f.derivative.eval (α k) := by
      have := hW k
      unfold W at this
      rw [eval_sub, eval_mul, eval_mul, hf.eval_root k, mul_zero, zero_sub] at this
      linarith
    have hsign : (-1 : ℝ) ^ (d - 1 - k.val) * (-1 : ℝ) ^ (d - k.val) = -1 := by
      rw [← pow_add, show d - 1 - k.val + (d - k.val) = 2 * (d - 1 - k.val) + 1 by omega,
        pow_add, pow_mul]; norm_num
    have hprod : 0 < ((-1 : ℝ) ^ (d - 1 - k.val) * f.derivative.eval (α k)) *
        ((-1 : ℝ) ^ (d - k.val) * g.eval (α k)) := by
      have : ((-1 : ℝ) ^ (d - 1 - k.val) * f.derivative.eval (α k)) *
          ((-1 : ℝ) ^ (d - k.val) * g.eval (α k)) =
          ((-1 : ℝ) ^ (d - 1 - k.val) * (-1 : ℝ) ^ (d - k.val)) *
          (g.eval (α k) * f.derivative.eval (α k)) := by ring
      rw [this, hsign]; linarith
    exact pos_of_mul_pos_right hprod h1.le
  have hinterior : ∀ (k : Fin d) (hk : k.val + 1 < d),
      ∃ x, α k < x ∧ x < α ⟨k.val + 1, hk⟩ ∧ g.eval x = 0 := by
    intro k hk
    apply exists_root_Ioo_of_mul_neg (hf.strictMono (show k < ⟨k.val + 1, hk⟩ by simp [Fin.lt_def]))
    have h1 := hgsign k
    have h2 := hgsign ⟨k.val + 1, hk⟩
    have hprod := mul_pos h1 h2
    have hsign : (-1 : ℝ) ^ (d - k.val) * (-1 : ℝ) ^ (d - (k.val + 1)) = -1 := by
      rw [← pow_add, show d - k.val + (d - (k.val + 1)) = 2 * (d - (k.val + 1)) + 1 by omega,
        pow_add, pow_mul]; norm_num
    have hre : ((-1 : ℝ) ^ (d - k.val) * g.eval (α k)) *
        ((-1 : ℝ) ^ (d - (k.val + 1)) * g.eval (α ⟨k.val + 1, hk⟩)) =
        ((-1 : ℝ) ^ (d - k.val) * (-1 : ℝ) ^ (d - (k.val + 1))) *
        (g.eval (α k) * g.eval (α ⟨k.val + 1, hk⟩)) := by ring
    rw [hre, hsign] at hprod; linarith
  have hright : ∃ x, α ⟨d - 1, by omega⟩ < x ∧ g.eval x = 0 := by
    have hlast : g.eval (α ⟨d - 1, by omega⟩) < 0 := by
      have := hgsign ⟨d - 1, by omega⟩
      rw [show d - (d - 1) = 1 by omega] at this
      norm_num at this; linarith
    have hg1 : 1 ≤ g.natDegree := by rcases hdeg with ⟨h, _⟩ | h <;> omega
    rcases exists_pos_gt hg_lc hg1 (α ⟨d - 1, by omega⟩) with ⟨M, hM, hMpos⟩
    rcases exists_root_Ioo_of_mul_neg hM (mul_neg_of_neg_of_pos hlast hMpos) with ⟨x, hx1, _, hx0⟩
    exact ⟨x, hx1, hx0⟩
  rcases hdeg with ⟨hdeg_d, _⟩ | hdeg_d1
  · choose f_int hf_int_lt1 hf_int_lt2 hf_int_root using hinterior
    rcases hright with ⟨xR, hxR_gt, hxR_root⟩
    let β0 : Fin d → ℝ := fun k =>
      if hk : k.val + 1 < d then f_int k hk else xR
    let β : Fin g.natDegree → ℝ := fun i => β0 (i.cast hdeg_d)
    have hβ0_gt : ∀ k : Fin d, α k < β0 k := by
      intro k; dsimp only [β0]
      split_ifs with hk
      · exact hf_int_lt1 k hk
      · have hkeq : k = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; have := k.isLt; omega)
        rw [hkeq]; exact hxR_gt
    have hβ0_lt : ∀ (k : Fin d) (hk : k.val + 1 < d), β0 k < α ⟨k.val + 1, hk⟩ := by
      intro k hk; dsimp only [β0]; simp only [hk, ↓reduceDIte]; exact hf_int_lt2 k hk
    have hβ0_root : ∀ k : Fin d, g.eval (β0 k) = 0 := by
      intro k; dsimp only [β0]
      split_ifs with hk
      · exact hf_int_root k hk
      · exact hxR_root
    have hβ0_mono : StrictMono β0 := by
      intro a b hab
      have h1 : β0 a < α ⟨a.val + 1, by omega⟩ := hβ0_lt a (by omega)
      have h2 : α ⟨a.val + 1, by omega⟩ ≤ α b := hf.strictMono.monotone (by show a.val + 1 ≤ b.val; omega)
      have h3 : α b < β0 b := hβ0_gt b
      linarith
    have hβ_mono : StrictMono β := fun a b hab => hβ0_mono hab
    have hβ_root : ∀ i : Fin g.natDegree, g.eval (β i) = 0 := fun i => hβ0_root _
    refine ⟨β, realRooted_of_roots hg_lc rfl hβ_mono hβ_root, Or.inl ⟨hdeg_d, hdpos, ?_, ?_⟩⟩
    · intro k; simpa [β] using hβ0_gt k
    · intro k hk; simpa [β] using hβ0_lt k hk
  · have hleft : ∃ x, x < α ⟨0, hdpos⟩ ∧ g.eval x = 0 := by
      have hfirst := hgsign ⟨0, hdpos⟩
      simp only [Nat.sub_zero] at hfirst
      rcases exists_sign_lt hg_lc (by omega : 1 ≤ g.natDegree) (α ⟨0, hdpos⟩) with ⟨L, hL, hLsign⟩
      rw [hdeg_d1] at hLsign
      have hprod := mul_pos hLsign hfirst
      have hsign : (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ d = -1 := by
        rw [← pow_add, show d + 1 + d = 2 * d + 1 by omega, pow_add, pow_mul]; norm_num
      have hre : ((-1 : ℝ) ^ (d + 1) * g.eval L) * ((-1 : ℝ) ^ d * g.eval (α ⟨0, hdpos⟩)) =
          ((-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ d) * (g.eval L * g.eval (α ⟨0, hdpos⟩)) := by ring
      rw [hre, hsign] at hprod
      rcases exists_root_Ioo_of_mul_neg hL (by linarith) with ⟨x, _, hx2, hx0⟩
      exact ⟨x, hx2, hx0⟩
    choose f_int hf_int_lt1 hf_int_lt2 hf_int_root using hinterior
    rcases hleft with ⟨xL, hxL_lt, hxL_root⟩
    rcases hright with ⟨xR, hxR_gt, hxR_root⟩
    let β0 : Fin (d + 1) → ℝ := fun i =>
      if hi0 : i.val = 0 then xL
      else if hi : i.val < d then f_int ⟨i.val - 1, by omega⟩ (by dsimp; omega)
      else xR
    let β : Fin g.natDegree → ℝ := fun i => β0 (i.cast hdeg_d1)
    have hβ0_lt : ∀ k : Fin d, β0 ⟨k.val, by omega⟩ < α k := by
      intro k; dsimp only [β0]
      by_cases h0 : k.val = 0
      · simp only [h0, ↓reduceDIte]
        have hkeq : k = ⟨0, hdpos⟩ := Fin.ext h0; rw [hkeq]; exact hxL_lt
      · have hklt : k.val < d := k.isLt
        simp only [h0, ↓reduceDIte, hklt]
        have := hf_int_lt2 ⟨k.val - 1, by omega⟩ (by dsimp; omega)
        simpa [show k.val - 1 + 1 = k.val by omega] using this
    have hβ0_gt : ∀ k : Fin d, α k < β0 ⟨k.val + 1, by omega⟩ := by
      intro k; dsimp only [β0]
      have hne0 : k.val + 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      by_cases hklt : k.val + 1 < d
      · simp only [hklt, ↓reduceDIte]
        have := hf_int_lt1 k hklt
        simpa [Nat.add_sub_cancel] using this
      · simp only [hklt, ↓reduceDIte]
        have hkeq : k = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; have := k.isLt; omega)
        rw [hkeq]; exact hxR_gt
    have hβ0_root : ∀ i : Fin (d + 1), g.eval (β0 i) = 0 := by
      intro i; dsimp only [β0]
      split_ifs with h0 hi
      · exact hxL_root
      · exact hf_int_root _ _
      · exact hxR_root
    have hβ0_mono : StrictMono β0 := by
      intro a b hab
      have ha : a.val < d := by have := b.isLt; omega
      have hb : 1 ≤ b.val := by omega
      have h1 : β0 a < α ⟨a.val, ha⟩ := hβ0_lt ⟨a.val, ha⟩
      have h2 : α ⟨a.val, ha⟩ ≤ α ⟨b.val - 1, by omega⟩ :=
        hf.strictMono.monotone (show a.val ≤ b.val - 1 by omega)
      have h3 : α ⟨b.val - 1, by omega⟩ < β0 b := by
        have := hβ0_gt ⟨b.val - 1, by omega⟩
        simpa [show b.val - 1 + 1 = b.val by omega] using this
      linarith
    have hβ_mono : StrictMono β := fun a b hab => hβ0_mono hab
    have hβ_root : ∀ i : Fin g.natDegree, g.eval (β i) = 0 := fun i => hβ0_root _
    refine ⟨β, realRooted_of_roots hg_lc rfl hβ_mono hβ_root, Or.inr ⟨hdeg_d1, ?_, ?_⟩⟩
    · intro k; simpa [β] using hβ0_lt k
    · intro k; simpa [β] using hβ0_gt k

/-- **Lemma 1.2(2) (Left Cone — Dual Sufficiency):**
    If `g` has simple roots `β`, `f.leadingCoeff > 0`, `deg g ∈ {deg f, deg f + 1}`
    (with `0 < deg f` if `deg g = deg f`), and `W(g, f)(β k) > 0` for all `k`,
    then `f` is real-rooted with simple roots `α` and `α ≺_str β`. -/
theorem lemma_1_2_left_sufficiency {f g : Polynomial ℝ} {e : ℕ} {β : Fin e → ℝ}
    (hg : RealRooted g e β) (hf_lc : 0 < f.leadingCoeff)
    (hdeg : (e = f.natDegree ∧ 0 < f.natDegree) ∨ e = f.natDegree + 1)
    (hW : ∀ k : Fin e, 0 < (W g f).eval (β k)) :
    ∃ α : Fin f.natDegree → ℝ, RealRooted f f.natDegree α ∧ RootsStrictInterlace α β := by
  by_cases hf0 : f.natDegree = 0
  · rcases hdeg with ⟨_, h0⟩ | he1
    · omega
    · set α : Fin f.natDegree → ℝ := fun i => Fin.elim0 (hf0 ▸ i)
      have hf_eq : f = C f.leadingCoeff := by
        rw [leadingCoeff, hf0]; exact eq_C_of_natDegree_eq_zero hf0
      have hf_rr : RealRooted f f.natDegree α := by
        refine ⟨hf_lc, fun a => Fin.elim0 (hf0 ▸ a), ?_⟩
        have hprod : ∏ i : Fin f.natDegree, (X - C (α i)) = 1 :=
          Finset.prod_eq_one (fun i _ => Fin.elim0 (hf0 ▸ i))
        rw [hprod, mul_one]
        exact hf_eq
      refine ⟨α, hf_rr, Or.inr ⟨he1, ?_, ?_⟩⟩
      · intro k; exact Fin.elim0 (hf0 ▸ k)
      · intro k; exact Fin.elim0 (hf0 ▸ k)
  have hfpos : 0 < f.natDegree := Nat.pos_of_ne_zero hf0
  have hepos : 0 < e := by rcases hdeg with ⟨h, _⟩ | h <;> omega
  -- `W(g, f)(β k) = g'(β k) * f(β k) > 0`, so `(-1)^(e - 1 - k) * f(β k) > 0`!
  have hfsign : ∀ k : Fin e, 0 < (-1 : ℝ) ^ (e - 1 - k.val) * f.eval (β k) := by
    intro k
    have h1 := hg.sign_deriv_root k
    have hWk : 0 < g.derivative.eval (β k) * f.eval (β k) := by
      have := hW k
      unfold W at this
      rw [eval_sub, eval_mul, eval_mul, hg.eval_root k, zero_mul, sub_zero] at this
      exact this
    have hprod : 0 < ((-1 : ℝ) ^ (e - 1 - k.val) * g.derivative.eval (β k)) *
        ((-1 : ℝ) ^ (e - 1 - k.val) * f.eval (β k)) := by
      have hsq : (-1 : ℝ) ^ (e - 1 - k.val) * (-1 : ℝ) ^ (e - 1 - k.val) = 1 := by
        rw [← mul_pow]; norm_num
      have : ((-1 : ℝ) ^ (e - 1 - k.val) * g.derivative.eval (β k)) *
          ((-1 : ℝ) ^ (e - 1 - k.val) * f.eval (β k)) =
          ((-1 : ℝ) ^ (e - 1 - k.val) * (-1 : ℝ) ^ (e - 1 - k.val)) *
          (g.derivative.eval (β k) * f.eval (β k)) := by ring
      rw [this, hsq, one_mul]; exact hWk
    exact pos_of_mul_pos_right hprod h1.le
  -- Interior roots in `(β k, β (k + 1))` for `k + 1 < e`
  have hinterior : ∀ (k : Fin e) (hk : k.val + 1 < e),
      ∃ x, β k < x ∧ x < β ⟨k.val + 1, hk⟩ ∧ f.eval x = 0 := by
    intro k hk
    apply exists_root_Ioo_of_mul_neg (hg.strictMono (show k < ⟨k.val + 1, hk⟩ by simp [Fin.lt_def]))
    have h1 := hfsign k
    have h2 := hfsign ⟨k.val + 1, hk⟩
    have hprod := mul_pos h1 h2
    have hsign : (-1 : ℝ) ^ (e - 1 - k.val) * (-1 : ℝ) ^ (e - 1 - (k.val + 1)) = -1 := by
      rw [← pow_add, show e - 1 - k.val + (e - 1 - (k.val + 1)) = 2 * (e - 1 - (k.val + 1)) + 1 by omega,
        pow_add, pow_mul]; norm_num
    have hre : ((-1 : ℝ) ^ (e - 1 - k.val) * f.eval (β k)) *
        ((-1 : ℝ) ^ (e - 1 - (k.val + 1)) * f.eval (β ⟨k.val + 1, hk⟩)) =
        ((-1 : ℝ) ^ (e - 1 - k.val) * (-1 : ℝ) ^ (e - 1 - (k.val + 1))) *
        (f.eval (β k) * f.eval (β ⟨k.val + 1, hk⟩)) := by ring
    rw [hre, hsign] at hprod; linarith
  choose f_int hf_int_lt1 hf_int_lt2 hf_int_root using hinterior
  rcases hdeg with ⟨he_eq, _⟩ | he_eq
  · -- Case `e = f.natDegree`: need an additional root in `(-∞, β 0)`
    have hleft : ∃ x, x < β ⟨0, hepos⟩ ∧ f.eval x = 0 := by
      have hfirst := hfsign ⟨0, hepos⟩
      simp only [Nat.sub_zero] at hfirst
      rcases exists_sign_lt hf_lc hfpos (β ⟨0, hepos⟩) with ⟨L, hL, hLsign⟩
      rw [← he_eq] at hLsign
      have hprod := mul_pos hLsign hfirst
      have hsign : (-1 : ℝ) ^ e * (-1 : ℝ) ^ (e - 1) = -1 := by
        rw [← pow_add, show e + (e - 1) = 2 * (e - 1) + 1 by omega, pow_add, pow_mul]; norm_num
      have hre : ((-1 : ℝ) ^ e * f.eval L) * ((-1 : ℝ) ^ (e - 1) * f.eval (β ⟨0, hepos⟩)) =
          ((-1 : ℝ) ^ e * (-1 : ℝ) ^ (e - 1)) * (f.eval L * f.eval (β ⟨0, hepos⟩)) := by ring
      rw [hre, hsign] at hprod
      rcases exists_root_Ioo_of_mul_neg hL (by linarith) with ⟨x, _, hx2, hx0⟩
      exact ⟨x, hx2, hx0⟩
    rcases hleft with ⟨xL, hxL_lt, hxL_root⟩
    let α0 : Fin e → ℝ := fun i =>
      if hi0 : i.val = 0 then xL else f_int ⟨i.val - 1, by omega⟩ (by dsimp; omega)
    let α : Fin f.natDegree → ℝ := fun i => α0 (i.cast he_eq.symm)
    have hα0_lt : ∀ k : Fin e, α0 k < β k := by
      intro k; dsimp only [α0]
      by_cases h0 : k.val = 0
      · simp only [h0, ↓reduceDIte]
        have : k = ⟨0, hepos⟩ := Fin.ext h0; rw [this]; exact hxL_lt
      · simp only [h0, ↓reduceDIte]
        have := hf_int_lt2 ⟨k.val - 1, by omega⟩ (by dsimp; omega)
        simpa [show k.val - 1 + 1 = k.val by omega] using this
    have hα0_gt : ∀ (k : Fin e) (hk : k.val + 1 < e), β k < α0 ⟨k.val + 1, hk⟩ := by
      intro k hk; dsimp only [α0]
      have hne0 : k.val + 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      simpa [Nat.add_sub_cancel] using hf_int_lt1 k hk
    have hα0_root : ∀ k : Fin e, f.eval (α0 k) = 0 := by
      intro k; dsimp only [α0]; split_ifs with h0
      · exact hxL_root
      · exact hf_int_root _ _
    have hα0_mono : StrictMono α0 := by
      intro a b hab
      have h1 : α0 a < β a := hα0_lt a
      have h2 : β a ≤ β ⟨b.val - 1, by omega⟩ := hg.strictMono.monotone (by show a.val ≤ b.val - 1; omega)
      have h3 : β ⟨b.val - 1, by omega⟩ < α0 b := by
        have := hα0_gt ⟨b.val - 1, by omega⟩ (by dsimp; omega)
        simpa [show b.val - 1 + 1 = b.val by omega] using this
      linarith
    have hα_mono : StrictMono α := fun a b hab => hα0_mono hab
    have hα_root : ∀ i : Fin f.natDegree, f.eval (α i) = 0 := fun i => hα0_root _
    refine ⟨α, realRooted_of_roots hf_lc rfl hα_mono hα_root, Or.inl ⟨he_eq, hfpos, ?_, ?_⟩⟩
    · intro k; simpa [α] using hα0_lt (k.cast he_eq.symm)
    · intro k hk; simpa [α] using hα0_gt (k.cast he_eq.symm) (by simp; omega)
  · -- Case `e = f.natDegree + 1`: all `f.natDegree` roots are interior!
    let α : Fin f.natDegree → ℝ := fun k => f_int ⟨k.val, by omega⟩ (by dsimp; omega)
    have hα_gt : ∀ k : Fin f.natDegree, β ⟨k.val, by omega⟩ < α k := fun k => hf_int_lt1 _ _
    have hα_lt : ∀ k : Fin f.natDegree, α k < β ⟨k.val + 1, by omega⟩ := fun k => hf_int_lt2 _ _
    have hα_root : ∀ k : Fin f.natDegree, f.eval (α k) = 0 := fun k => hf_int_root _ _
    have hα_mono : StrictMono α := by
      intro a b hab
      have h1 : α a < β ⟨a.val + 1, by omega⟩ := hα_lt a
      have h2 : β ⟨a.val + 1, by omega⟩ ≤ β ⟨b.val, by omega⟩ :=
        hg.strictMono.monotone (show a.val + 1 ≤ b.val by omega)
      have h3 : β ⟨b.val, by omega⟩ < α b := hα_gt b
      linarith
    exact ⟨α, realRooted_of_roots hf_lc rfl hα_mono hα_root, Or.inr ⟨he_eq, hα_gt, hα_lt⟩⟩

/-- **Lemma 1.3 (Shift / Multiplication by `X`):**
    For real-rooted `f, g` with all roots strictly negative and `deg g ∈ {deg f, deg f + 1}`,
    `f ≺_str g ↔ g ≺_str X * f`. -/
lemma realRooted_X_mul {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RealRooted f d α) (hneg : ∀ k : Fin d, α k < 0) :
    RealRooted (X * f) (d + 1) (fun i => if hi : i.val < d then α ⟨i.val, hi⟩ else 0) := by
  set α' : Fin (d + 1) → ℝ := fun i => if hi : i.val < d then α ⟨i.val, hi⟩ else 0
  have hlc : (X * f).leadingCoeff = f.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_X, one_mul]
  have hmono : StrictMono α' := by
    intro a b hab
    dsimp only [α']
    split_ifs with ha hb
    · exact hf.strictMono hab
    · exact hneg ⟨a.val, ha⟩
    · omega
    · omega
  refine ⟨hlc.symm ▸ hf.lc_pos, hmono, ?_⟩
  rw [hlc]
  conv_lhs => rw [hf.factor]
  have hprod : ∏ i : Fin (d + 1), (X - C (α' i)) = X * ∏ i : Fin d, (X - C (α i)) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : X - C (α' (Fin.last d)) = X := by
      dsimp only [α']; simp
    rw [hlast, mul_comm]
    congr 1
    apply Finset.prod_congr rfl; intro i _
    dsimp only [α']; simp [i.isLt]
  rw [hprod]; ring

lemma lemma_1_3_shift_iff {d e : ℕ} {α : Fin d → ℝ} {β : Fin e → ℝ}
    (hneg_α : ∀ k : Fin d, α k < 0) (hneg_β : ∀ k : Fin e, β k < 0)
    (hdeg : (e = d ∧ 0 < d) ∨ e = d + 1) :
    RootsStrictInterlace α β ↔
      RootsStrictInterlace β (fun i : Fin (d + 1) => if hi : i.val < d then α ⟨i.val, hi⟩ else 0) := by
  set α' : Fin (d + 1) → ℝ := fun i => if hi : i.val < d then α ⟨i.val, hi⟩ else 0
  have hα'_lt : ∀ (k : Fin d), α' ⟨k.val, by omega⟩ = α k := by
    intro k; dsimp only [α']; simp [k.isLt]
  have hα'_last : α' ⟨d, by omega⟩ = 0 := by dsimp only [α']; simp
  rcases hdeg with ⟨rfl, hdpos⟩ | rfl
  · -- `e = d`, `0 < d`: `d + 1 = e + 1`
    constructor
    · intro h
      rcases h with ⟨_, _, h1, h2⟩ | ⟨heq, _, _⟩
      · refine Or.inr ⟨rfl, ?_, ?_⟩
        · intro k; rw [hα'_lt k]; exact h1 k
        · intro k
          by_cases hk : k.val + 1 < e
          · have : α' ⟨k.val + 1, by omega⟩ = α ⟨k.val + 1, hk⟩ := hα'_lt ⟨k.val + 1, hk⟩
            rw [this]; exact h2 k hk
          · have hkeq : k.val + 1 = e := by have := k.isLt; omega
            have : (⟨k.val + 1, by omega⟩ : Fin (e + 1)) = ⟨e, by omega⟩ := Fin.ext hkeq
            rw [this, hα'_last]; exact hneg_β k
      · omega
    · intro h
      rcases h with ⟨heq, _, _, _⟩ | ⟨_, h1, h2⟩
      · omega
      · refine Or.inl ⟨rfl, hdpos, ?_, ?_⟩
        · intro k; have := h1 k; rwa [hα'_lt k] at this
        · intro k hk; have := h2 k; rwa [hα'_lt ⟨k.val + 1, hk⟩] at this
  · -- `e = d + 1`: `d + 1 = e`
    constructor
    · intro h
      rcases h with ⟨heq, _, _, _⟩ | ⟨_, h1, h2⟩
      · omega
      · refine Or.inl ⟨rfl, by omega, ?_, ?_⟩
        · intro k
          simp only [Fin.cast_refl, id_eq]
          by_cases hk : k.val < d
          · have : α' k = α ⟨k.val, hk⟩ := hα'_lt ⟨k.val, hk⟩
            rw [this]; exact h1 ⟨k.val, hk⟩
          · have hkeq : k = ⟨d, by omega⟩ := Fin.ext (by dsimp; have := k.isLt; omega)
            rw [hkeq, hα'_last]; exact hneg_β ⟨d, by omega⟩
        · intro k hk
          simp only [Fin.cast_refl, id_eq]
          have hk' : k.val < d := by omega
          have : α' k = α ⟨k.val, hk'⟩ := hα'_lt ⟨k.val, hk'⟩
          rw [this]; exact h2 ⟨k.val, hk'⟩
    · intro h
      rcases h with ⟨_, _, h1, h2⟩ | ⟨heq, _, _⟩
      · refine Or.inr ⟨rfl, ?_, ?_⟩
        · intro k; have := h1 ⟨k.val, by omega⟩; simp only [Fin.cast_refl, id_eq] at this; rwa [hα'_lt k] at this
        · intro k; have := h2 ⟨k.val, by omega⟩ (by dsimp; omega); simp only [Fin.cast_refl, id_eq] at this; rwa [hα'_lt k] at this
      · omega

/-- **Lemma 1.4 (Sandwich Lemma):**
    If `f₁, f₂, f₃` have the same degree `d`, `f₁ ≺ f₂ ≺ f₃`, `f₁ ≺_str g`, and `f₃ ≺_str g`,
    then `f₂ ≺_str g`. -/
lemma lemma_1_4_sandwich {d e : ℕ} {α₁ α₂ α₃ : Fin d → ℝ} {β : Fin e → ℝ}
    (h12 : ∀ k : Fin d, α₁ k ≤ α₂ k) (h23 : ∀ k : Fin d, α₂ k ≤ α₃ k)
    (h1g : RootsStrictInterlace α₁ β) (h3g : RootsStrictInterlace α₃ β) :
    RootsStrictInterlace α₂ β := by
  rcases h1g with ⟨heq, hdpos, h1a, h1b⟩ | ⟨heq, h1a, h1b⟩
  · rcases h3g with ⟨_, _, h3a, _⟩ | ⟨heq', _, _⟩
    · refine Or.inl ⟨heq, hdpos, ?_, ?_⟩
      · intro k; exact lt_of_le_of_lt (h23 k) (h3a k)
      · intro k hk; exact lt_of_lt_of_le (h1b k hk) (h12 ⟨k.val + 1, hk⟩)
    · omega
  · rcases h3g with ⟨heq', _, _, _⟩ | ⟨_, _, h3b⟩
    · omega
    · refine Or.inr ⟨heq, ?_, ?_⟩
      · intro k; exact lt_of_lt_of_le (h1a k) (h12 k)
      · intro k; exact lt_of_le_of_lt (h23 k) (h3b k)

/-! ## Section 2: Combinatorial Recurrence (`O2`, `qtilde2`, `q2`) and Positive Coefficients -/

/-- Antisymmetrization of a bilinear Wronskian double sum over `s × s`. -/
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
    simp only [mem_filter] at hp; simp [g, hp.2]
  have hswap : ∑ p ∈ S.filter (fun p => p.2 < p.1), g p =
      ∑ p ∈ S.filter (fun p => p.1 < p.2), -(C (c p.2 p.1) * W (f p.1) (f p.2)) := by
    apply Finset.sum_bij (fun p _ => (p.2, p.1))
    · intro p hp; simp only [S, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [S, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro p _; dsimp only [g]; rw [W_skew (f p.1) (f p.2), mul_neg]
  rw [hsplit2, hdiag, add_zero, hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  dsimp only [g]; rw [map_sub, sub_mul]; ring

/-- Mutually defined `(O_n, fun k => q̃_{n, k})` for `j = 2` (Proposition 2.1). -/
noncomputable def state2 : ℕ → Polynomial ℝ × (ℕ → Polynomial ℝ)
  | 0 => (1, fun _ => 0)
  | 1 => (1, fun k => if k = 1 then 1 else 0)
  | n + 2 =>
      let prev := state2 (n + 1)
      let qt : ℕ → Polynomial ℝ := fun k =>
        if 1 ≤ k ∧ k ≤ n + 2 then prev.1 + ∑ j ∈ Ico 1 k, prev.2 j else 0
      let O_next : Polynomial ℝ :=
        C ((n + 2 : ℕ) : ℝ) * prev.1 + X * ∑ j ∈ Ico 1 (n + 2), C ((n + 2 - j : ℕ) : ℝ) * prev.2 j
      (O_next, qt)

/-- The `j = 2` ordered big-block polynomial `O_n(t) = O_{n,2}(1, t)`. -/
noncomputable def O2 (n : ℕ) : Polynomial ℝ := (state2 n).1

/-- The refined polynomial `q̃_{n, k}(t)` for `1 ≤ k ≤ n`. -/
noncomputable def qtilde2 (n k : ℕ) : Polynomial ℝ := (state2 n).2 k

/-- `q_{n, k}(t) = t * q̃_{n, k}(t)`. -/
noncomputable def q2 (n k : ℕ) : Polynomial ℝ := X * qtilde2 n k

lemma O2_one : O2 1 = 1 := rfl
lemma qtilde2_one_one : qtilde2 1 1 = 1 := by simp [qtilde2, state2]

lemma qtilde2_succ (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    qtilde2 (n + 1) k = O2 n + ∑ j ∈ Ico 1 k, qtilde2 n j := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [qtilde2, O2, state2]
    simp only [hk1, hkn, and_self, ↓reduceIte]

lemma q2_succ (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    q2 (n + 1) k = X * O2 n + ∑ j ∈ Ico 1 k, q2 n j := by
  unfold q2; rw [qtilde2_succ n k hn hk1 hkn, mul_add, Finset.mul_sum]

lemma O2_succ (n : ℕ) (hn : 1 ≤ n) :
    O2 (n + 1) = C ((n + 1 : ℕ) : ℝ) * O2 n +
      ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * q2 n j := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [O2, q2, qtilde2, state2]
    rw [Finset.mul_sum]; congr 1
    apply Finset.sum_congr rfl; intro j _; ring

lemma qtilde2_succ_one (n : ℕ) (hn : 1 ≤ n) : qtilde2 (n + 1) 1 = O2 n := by
  rw [qtilde2_succ n 1 hn le_rfl (by omega)]; simp

lemma qtilde2_step_k (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    qtilde2 (n + 1) (k + 1) = qtilde2 (n + 1) k + qtilde2 n k := by
  rw [qtilde2_succ n (k + 1) hn (by omega) (by omega), qtilde2_succ n k hn hk1 (by omega),
    Finset.sum_Ico_succ_top hk1, add_assoc]

/-- Positive-coefficient polynomial of exact degree `d`. -/
structure PosCoeffs (f : Polynomial ℝ) (d : ℕ) : Prop where
  deg : f.natDegree = d
  pos : ∀ i ≤ d, 0 < f.coeff i

lemma PosCoeffs.lc_pos {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d) : 0 < f.leadingCoeff := by
  rw [leadingCoeff, hf.deg]; exact hf.pos d le_rfl

lemma PosCoeffs.eval_pos_of_nonneg {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d)
    {x : ℝ} (hx : 0 ≤ x) : 0 < f.eval x := by
  rw [Polynomial.eval_eq_sum_range, hf.deg]
  apply Finset.sum_pos'
  · intro i hi
    have hid : i ≤ d := by have := Finset.mem_range.mp hi; omega
    exact mul_nonneg (hf.pos i hid).le (pow_nonneg hx i)
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d), by simp [hf.pos 0 (Nat.zero_le d)]⟩

lemma PosCoeffs.root_neg {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d)
    {x : ℝ} (hroot : f.eval x = 0) : x < 0 := by
  by_contra hge
  have hpos := hf.eval_pos_of_nonneg (not_lt.mp hge)
  linarith

lemma PosCoeffs.add {f g : Polynomial ℝ} {d₁ d₂ : ℕ}
    (hf : PosCoeffs f d₁) (hg : PosCoeffs g d₂) : PosCoeffs (f + g) (max d₁ d₂) := by
  have hpos : ∀ i ≤ max d₁ d₂, 0 < (f + g).coeff i := by
    intro i hi
    rw [coeff_add]
    by_cases h1 : i ≤ d₁
    · by_cases h2 : i ≤ d₂
      · linarith [hf.pos i h1, hg.pos i h2]
      · have : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hg.deg]; omega)
        linarith [hf.pos i h1]
    · have h2 : i ≤ d₂ := by omega
      have : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hf.deg]; omega)
      linarith [hg.pos i h2]
  have hle : (f + g).natDegree ≤ max d₁ d₂ :=
    le_trans (natDegree_add_le f g) (by rw [hf.deg, hg.deg])
  have hge : max d₁ d₂ ≤ (f + g).natDegree :=
    le_natDegree_of_ne_zero (ne_of_gt (hpos _ le_rfl))
  exact ⟨le_antisymm hle hge, hpos⟩

lemma PosCoeffs.C_mul {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d) {c : ℝ} (hc : 0 < c) :
    PosCoeffs (C c * f) d := by
  refine ⟨by rw [natDegree_C_mul (ne_of_gt hc), hf.deg], fun i hi => ?_⟩
  rw [coeff_C_mul]; exact mul_pos hc (hf.pos i hi)

lemma PosCoeffs.sum_Ico {a b d : ℕ} (hab : a < b) {f : ℕ → Polynomial ℝ}
    (hf : ∀ i ∈ Ico a b, PosCoeffs (f i) d) : PosCoeffs (∑ i ∈ Ico a b, f i) d := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases hm : a < m
    · rw [Finset.sum_Ico_succ_top hm.le]
      have h1 := ih hm (fun i hi => hf i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, by have := (Finset.mem_Ico.mp hi).2; omega⟩))
      have h2 := hf m (Finset.mem_Ico.mpr ⟨hm.le, Nat.lt_succ_self m⟩)
      simpa [max_self] using h1.add h2
    · have ha : m = a := by omega
      subst ha
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      exact hf m (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self m⟩)

/-- Step 1 (Degrees and positive coefficients for all `n ≥ 1` and `1 ≤ k ≤ n`). -/
theorem posCoeffs_O2_and_qtilde2 : ∀ n ≥ 1,
    PosCoeffs (O2 n) (n / 2) ∧ ∀ k, 1 ≤ k → k ≤ n → PosCoeffs (qtilde2 n k) ((n - 1) / 2) := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · refine ⟨⟨by simp [O2_one], fun i hi => by simp [show i = 0 by omega, O2_one]⟩, fun k hk1 hk2 => ?_⟩
      have hk : k = 1 := by omega
      subst hk
      exact ⟨by simp [qtilde2_one_one], fun i hi => by simp [show i = 0 by omega, qtilde2_one_one]⟩
    · have hprev := ih (m + 1) (by omega) (by omega)
      have hq : ∀ k, 1 ≤ k → k ≤ m + 2 → PosCoeffs (qtilde2 (m + 2) k) ((m + 1) / 2) := by
        intro k hk1 hkm
        rw [qtilde2_succ (m + 1) k (by omega) hk1 hkm]
        by_cases hk : 1 < k
        · have hsum := PosCoeffs.sum_Ico hk (fun j hj =>
            hprev.2 j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega))
          have hadd := hprev.1.add hsum
          have hmax : max ((m + 1) / 2) (m / 2) = (m + 1) / 2 := by omega
          simpa [hmax] using hadd
        · have hk1' : k = 1 := by omega
          subst hk1'; simpa using hprev.1
      have hO : PosCoeffs (O2 (m + 2)) ((m + 2) / 2) := by
        rw [O2_succ (m + 1) (by omega)]
        set S : Polynomial ℝ := ∑ j ∈ Ico 1 (m + 2), C ((m + 2 - j : ℕ) : ℝ) * qtilde2 (m + 1) j
        have hS : PosCoeffs S (m / 2) := by
          apply PosCoeffs.sum_Ico (by omega)
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjm : j ≤ m + 1 := by have := (Finset.mem_Ico.mp hj).2; omega
          exact (hprev.2 j hj1 hjm).C_mul (by exact_mod_cast (by omega : 0 < m + 2 - j))
        have h1 : PosCoeffs (C ((m + 2 : ℕ) : ℝ) * O2 (m + 1)) ((m + 1) / 2) :=
          hprev.1.C_mul (by positivity)
        have hsum_eq : ∑ j ∈ Ico 1 (m + 2), C ((m + 2 - j : ℕ) : ℝ) * q2 (m + 1) j = X * S := by
          dsimp only [S]; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; unfold q2; ring
        rw [hsum_eq]
        have hdeg_eq : (m + 2) / 2 = m / 2 + 1 := by omega
        have hpos : ∀ i ≤ (m + 2) / 2, 0 < (C ((m + 2 : ℕ) : ℝ) * O2 (m + 1) + X * S).coeff i := by
          intro i hi
          cases i with
          | zero =>
            have hX0 : (X * S).coeff 0 = 0 := by simp
            rw [coeff_add, hX0, add_zero]
            exact h1.pos 0 (Nat.zero_le _)
          | succ r =>
            rw [coeff_add, coeff_X_mul]
            have hS_pos : 0 < S.coeff r := hS.pos r (by omega)
            by_cases hr : r + 1 ≤ (m + 1) / 2
            · linarith [h1.pos (r + 1) hr]
            · have : (C ((m + 2 : ℕ) : ℝ) * O2 (m + 1)).coeff (r + 1) = 0 :=
                coeff_eq_zero_of_natDegree_lt (by rw [h1.deg]; omega)
              linarith
        have hle : (C ((m + 2 : ℕ) : ℝ) * O2 (m + 1) + X * S).natDegree ≤ (m + 2) / 2 := by
          refine le_trans (natDegree_add_le _ _) (max_le (by rw [h1.deg]; omega) ?_)
          have hSne : S ≠ 0 := by intro h; have := hS.lc_pos; rw [h] at this; simp at this
          rw [natDegree_X_mul hSne, hS.deg]; omega
        have hge : (m + 2) / 2 ≤ (C ((m + 2 : ℕ) : ℝ) * O2 (m + 1) + X * S).natDegree :=
          le_natDegree_of_ne_zero (ne_of_gt (hpos _ le_rfl))
        exact ⟨le_antisymm hle hge, hpos⟩
      exact ⟨hO, hq⟩

/-! ## Section 3: Lemma 3.1 — The Universal Wronskian Identity -/

lemma sum_Ico_one_rev (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Ico 1 (n + 1), ((n + 2 - k : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 3) / 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 1 ≤ m
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have hterm : ∀ k ∈ Ico 1 (m + 1),
          ((m + 1 + 2 - k : ℕ) : ℝ) = ((m + 2 - k : ℕ) : ℝ) + 1 := by
        intro k hk; have hkm : k ≤ m + 1 := (Finset.mem_Ico.mp hk).2.le
        rw [show m + 1 + 2 - k = (m + 2 - k) + 1 by omega]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih hm]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [show m + 1 + 2 - (m + 1) = 2 by omega, show m + 1 - 1 = m by omega]
      push_cast; ring
    · have hm0 : m = 0 := by omega
      subst hm0; norm_num

lemma sum_Ico_one_rev_tail (n a : ℕ) (ha : a ≤ n) :
    ∑ k ∈ Ico (a + 1) (n + 1), ((n + 2 - k : ℕ) : ℝ) =
      ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
  induction n with
  | zero => rw [show a = 0 by omega]; simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [Finset.sum_Ico_succ_top (by omega : a + 1 ≤ m + 1)]
      have hterm : ∀ k ∈ Ico (a + 1) (m + 1),
          ((m + 1 + 2 - k : ℕ) : ℝ) = ((m + 2 - k : ℕ) : ℝ) + 1 := by
        intro k hk; have hkm : k ≤ m + 1 := (Finset.mem_Ico.mp hk).2.le
        rw [show m + 1 + 2 - k = (m + 2 - k) + 1 by omega]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih ham]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [show m + 1 + 2 - (m + 1) = 2 by omega, show m + 1 - (a + 1) = m - a by omega,
        Nat.cast_sub ham]
      push_cast; ring
    · rw [show a = m + 1 by omega]; simp

/-- Weighted double-sum exchange over `Ico 1 k`:
    `∑_{i=1}^{k-1} c(i) • ∑_{a=1}^{i-1} f(a) = ∑_{a=1}^{k-2} (∑_{i=a+1}^{k-1} c(i)) • f(a)`. -/
lemma sum_Ico_one_weighted {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (k : ℕ) (c : ℕ → ℝ) (f : ℕ → M) :
    ∑ i ∈ Ico 1 k, c i • ∑ a ∈ Ico 1 i, f a =
      ∑ a ∈ Ico 1 (k - 1), (∑ i ∈ Ico (a + 1) k, c i) • f a := by
  induction k with
  | zero => simp
  | succ m ih =>
    by_cases hm : 1 ≤ m
    · rw [Finset.sum_Ico_succ_top hm, ih]
      simp only [Nat.add_sub_cancel]
      by_cases hm2 : 2 ≤ m
      · have hm1 : m = (m - 1) + 1 := by omega
        conv_rhs => rw [hm1, Finset.sum_Ico_succ_top (by omega : 1 ≤ m - 1)]
        conv_lhs => rhs; rw [Finset.smul_sum, hm1, Finset.sum_Ico_succ_top (by omega : 1 ≤ m - 1)]
        rw [← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro a ha
          have ham : a + 1 ≤ m := by have := (Finset.mem_Ico.mp ha).2; omega
          rw [show m - 1 + 1 = m by omega, Finset.sum_Ico_succ_top ham, add_smul]
        · rw [show m - 1 + 1 = m by omega, Nat.Ico_succ_singleton, Finset.sum_singleton]
      · rw [show m = 1 by omega]; simp
    · rw [show m = 0 by omega]; simp

lemma sum_Ico_one_id (n : ℕ) :
    ∑ j ∈ Ico 1 (n + 1), (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ih]
    push_cast; ring

lemma sum_Ico_one_id_tail (n a : ℕ) (ha : a ≤ n) :
    ∑ j ∈ Ico (a + 1) (n + 1), (j : ℝ) = ((n : ℝ) - a) * ((n : ℝ) + a + 1) / 2 := by
  induction n with
  | zero => rw [show a = 0 by omega]; simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [Finset.sum_Ico_succ_top (by omega : a + 1 ≤ m + 1), ih ham]; push_cast; ring
    · rw [show a = m + 1 by omega]; simp

/-- **Lemma 3.1 (The Universal Wronskian Identity for `j = 2`):**
    Exact polynomial identity for all `n ≥ 2`. -/
theorem lemma_3_1_universal_wronskian (n : ℕ) (hn : 2 ≤ n) :
    W (q2 (n + 1) (n + 1)) (O2 (n + 1)) =
      C ((n + 1 : ℕ) : ℝ) * (O2 n) ^ 2
      + ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * W (X * O2 n) (q2 n j)
      + ∑ k ∈ Ico 1 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (q2 n k) (O2 n)
      + C ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * (O2 (n - 1)) ^ 2
      + ∑ a ∈ Ico 1 n, C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2) *
          (W (q2 (n - 1) a) (O2 (n - 1)) + W (X * O2 (n - 1)) (q2 (n - 1) a)) := by
  set O1 := O2 (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := q2 (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  -- Step A: Expand `W(q_{n+1, n+1}, O_{n+1})` to level `n`
  have hstepA :
      W (q2 (n + 1) (n + 1)) (O2 (n + 1)) =
        C ((n + 1 : ℕ) : ℝ) * (O2 n) ^ 2
        + ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * W (X * O2 n) (q2 n j)
        + ∑ k ∈ Ico 1 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (q2 n k) (O2 n)
        + (∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (q2 n k) (O2 n)
          - ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
              C ((p.2 : ℝ) - p.1) * W (q2 n p.1) (q2 n p.2)) := by
    rw [q2_succ n (n + 1) (by omega) (by omega) le_rfl, O2_succ n (by omega)]
    simp only [W_add_left, W_add_right, W_C_mul_right, W_sum_left, W_sum_right, W_X_mul_self]
    have hsplit_n1 :
        C ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Ico 1 (n + 1), W (q2 n k) (O2 n) =
        (∑ k ∈ Ico 1 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (q2 n k) (O2 n))
          + ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (q2 n k) (O2 n) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; omega
      rw [← add_mul, ← map_add]
      congr 2
      rw [Nat.cast_sub hk1, Nat.cast_sub (by omega : k ≤ n + 2)]
      push_cast; ring
    have hqq :
        ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) *
            (W (X * O2 n) (q2 n j) + ∑ i ∈ Ico 1 (n + 1), W (q2 n i) (q2 n j)) =
        (∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * W (X * O2 n) (q2 n j))
          - ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
              C ((p.2 : ℝ) - p.1) * W (q2 n p.1) (q2 n p.2) := by
      simp only [mul_add, Finset.sum_add_distrib, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      have h1 :
          ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * ∑ i ∈ Ico 1 (n + 1), W (q2 n i) (q2 n j) =
          ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
            C (((n + 1 - p.2 : ℕ) : ℝ) - ((n + 1 - p.1 : ℕ) : ℝ)) * W (q2 n p.1) (q2 n p.2) := by
        rw [← double_sum_W_antisym (Ico 1 (n + 1)) (fun _ j => ((n + 1 - j : ℕ) : ℝ)) (q2 n),
          Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
      rw [h1]
      apply Finset.sum_congr rfl; intro p hp
      simp only [mem_filter, mem_product, mem_Ico] at hp
      rw [Nat.cast_sub (by omega : p.2 ≤ n + 1), Nat.cast_sub (by omega : p.1 ≤ n + 1)]
      rw [← neg_mul, ← map_neg]; congr 2; push_cast; ring
    linear_combination hsplit_n1 + hqq
  -- Step B: Expand the two sums in `Δ_n` to level `n - 1`
  have hQ1 :
      ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * q2 n k =
        C ((n : ℝ) * ((n : ℝ) + 3) / 2) * tO1 + ∑ a ∈ Ico 1 n, C (α a) * q a := by
    have hterm : ∀ k ∈ Ico 1 (n + 1),
        C ((n + 2 - k : ℕ) : ℝ) * q2 n k =
          C ((n + 2 - k : ℕ) : ℝ) * tO1 + ((n + 2 - k : ℕ) : ℝ) • ∑ a ∈ Ico 1 k, q a := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; omega
      have hqk := q2_succ (n - 1) k (by omega) hk1 (by omega)
      rw [show n - 1 + 1 = n by omega] at hqk
      rw [hqk, mul_add, Polynomial.smul_eq_C_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
      sum_Ico_one_rev n (by omega),
      sum_Ico_one_weighted (n + 1) (fun k => ((n + 2 - k : ℕ) : ℝ)) q]
    simp only [Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl; intro a ha
    rw [sum_Ico_one_rev_tail n a (Finset.mem_Ico.mp ha).2.le, Polynomial.smul_eq_C_mul]
  have hOn : O2 n = C (n : ℝ) * O1 + ∑ a ∈ Ico 1 n, C (β a) * q a := by
    have h := O2_succ (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at h
    rw [h]; congr 1
    apply Finset.sum_congr rfl; intro a ha
    rw [Nat.cast_sub (Finset.mem_Ico.mp ha).2.le]
  have hFirst :
      ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (q2 n k) (O2 n) =
        C ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * O1 ^ 2
        + ∑ a ∈ Ico 1 n, C ((n : ℝ) * α a) * W (q a) O1
        + ∑ a ∈ Ico 1 n, C (((n : ℝ) * ((n : ℝ) + 3) / 2) * β a) * W tO1 (q a)
        + ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
            C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
    have hcomb : ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (q2 n k) (O2 n) =
        W (∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * q2 n k) (O2 n) := by
      rw [W_sum_left]; apply Finset.sum_congr rfl; intro k _; rw [W_C_mul_left]
    rw [hcomb, hQ1, hOn]
    simp only [W_add_left, W_add_right, W_C_mul_left, W_C_mul_right, W_sum_left, W_sum_right]
    have htO1_self : W tO1 O1 = O1 ^ 2 := W_X_mul_self O1
    rw [htO1_self]
    have h1 : C (n : ℝ) * (C ((n : ℝ) * ((n : ℝ) + 3) / 2) * O1 ^ 2) =
        C ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * O1 ^ 2 := by
      rw [← mul_assoc, ← map_mul]; congr 2; ring
    have h2 : C (n : ℝ) * ∑ a ∈ Ico 1 n, C (α a) * W (q a) O1 =
        ∑ a ∈ Ico 1 n, C ((n : ℝ) * α a) * W (q a) O1 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [← mul_assoc, ← map_mul]
    have h3 : ∑ b ∈ Ico 1 n, C (β b) * (C ((n : ℝ) * ((n : ℝ) + 3) / 2) * W tO1 (q b) +
          ∑ a ∈ Ico 1 n, C (α a) * W (q a) (q b)) =
        (∑ a ∈ Ico 1 n, C (((n : ℝ) * ((n : ℝ) + 3) / 2) * β a) * W tO1 (q a))
          + ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
              C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro a _; rw [← mul_assoc, ← map_mul]; congr 2; ring
      · rw [← double_sum_W_antisym (Ico 1 n) (fun a b => α a * β b) q, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
        rw [← mul_assoc, ← map_mul]; congr 2; ring
    linear_combination h1 + h2 + h3
  -- Expand the second sum `∑_{1 ≤ i < j ≤ n} (j - i) W(q_{n, i}, q_{n, j})` to level `n - 1`
  have hSecond :
      ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
        C ((p.2 : ℝ) - p.1) * W (q2 n p.1) (q2 n p.2) =
      ∑ a ∈ Ico 1 n, C ((a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2) * W tO1 (q a)
      + ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
          C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
    -- Rewrite using `W(q_{n, i}, q_{n, j}) = W(tO1 + ∑_{a<i} q a, tO1 + ∑_{b<j} q b)`
    -- Easier: note `∑_{i<j} (j - i) W(q_{n, i}, q_{n, j}) = ∑_{i=1}^n ∑_{j=1}^n ((j - i)/2) W(q_{n, i}, q_{n, j})`!
    -- Even better: `∑_{i=1}^n ∑_{j=1}^n j * W(q_{n, i}, q_{n, j}) = W(∑ q_{n, i}, ∑ j * q_{n, j})`!
    have htrick :
        ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
          C ((p.2 : ℝ) - p.1) * W (q2 n p.1) (q2 n p.2) =
        W (∑ i ∈ Ico 1 (n + 1), q2 n i) (∑ j ∈ Ico 1 (n + 1), C (j : ℝ) * q2 n j) := by
      rw [W_sum_left]
      have h1 : ∑ i ∈ Ico 1 (n + 1), W (q2 n i) (∑ j ∈ Ico 1 (n + 1), C (j : ℝ) * q2 n j) =
          ∑ i ∈ Ico 1 (n + 1), ∑ j ∈ Ico 1 (n + 1), C (j : ℝ) * W (q2 n i) (q2 n j) := by
        apply Finset.sum_congr rfl; intro i _
        rw [W_sum_right]; apply Finset.sum_congr rfl; intro j _; rw [W_C_mul_right]
      rw [h1, double_sum_W_antisym (Ico 1 (n + 1)) (fun _ j => (j : ℝ)) (q2 n)]
    rw [htrick]
    -- Expand `∑_{i=1}^n q_{n, i}` and `∑_{j=1}^n j * q_{n, j}` to level `n - 1`!
    have hS0 : ∑ i ∈ Ico 1 (n + 1), q2 n i =
        C (n : ℝ) * tO1 + ∑ a ∈ Ico 1 n, C (β a) * q a := by
      have hterm : ∀ i ∈ Ico 1 (n + 1), q2 n i = tO1 + (1 : ℝ) • ∑ a ∈ Ico 1 i, q a := by
        intro i hi; have hqi := q2_succ (n - 1) i (by omega) (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)
        rw [show n - 1 + 1 = n by omega] at hqi; rw [hqi, one_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        show n + 1 - 1 = n by omega, nsmul_eq_mul,
        sum_Ico_one_weighted (n + 1) (fun _ => (1 : ℝ)) q]
      simp only [Nat.add_sub_cancel, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [Polynomial.C_eq_natCast]
      congr 1
      apply Finset.sum_congr rfl; intro a ha
      rw [show n + 1 - (a + 1) = n - a by omega, Polynomial.smul_eq_C_mul,
        Nat.cast_sub (Finset.mem_Ico.mp ha).2.le]
    have hS1 : ∑ j ∈ Ico 1 (n + 1), C (j : ℝ) * q2 n j =
        C ((n : ℝ) * ((n : ℝ) + 1) / 2) * tO1
          + ∑ a ∈ Ico 1 n, C (((n : ℝ) - a) * ((n : ℝ) + a + 1) / 2) * q a := by
      have hterm : ∀ j ∈ Ico 1 (n + 1),
          C (j : ℝ) * q2 n j = C (j : ℝ) * tO1 + (j : ℝ) • ∑ a ∈ Ico 1 j, q a := by
        intro j hj; have hqj := q2_succ (n - 1) j (by omega) (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega)
        rw [show n - 1 + 1 = n by omega] at hqj; rw [hqj, mul_add, Polynomial.smul_eq_C_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
        sum_Ico_one_id n, sum_Ico_one_weighted (n + 1) (fun j => (j : ℝ)) q]
      simp only [Nat.add_sub_cancel]
      congr 1
      apply Finset.sum_congr rfl; intro a ha
      rw [sum_Ico_one_id_tail n a (Finset.mem_Ico.mp ha).2.le, Polynomial.smul_eq_C_mul]
    rw [hS0, hS1]
    simp only [W_add_left, W_add_right, W_C_mul_left, W_C_mul_right, W_sum_left, W_sum_right,
      W_self, mul_zero, zero_add]
    have htO1_q :
        (∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) * (C (n : ℝ) * W tO1 (q b)))
          + C ((n : ℝ) * ((n : ℝ) + 1) / 2) * (∑ a ∈ Ico 1 n, C (β a) * W (q a) tO1) =
        ∑ a ∈ Ico 1 n, C ((a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2) * W tO1 (q a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [W_skew (q a) tO1]
      simp only [mul_neg, ← mul_assoc, ← map_mul, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
      dsimp only [β]; congr 2; ring
    have hqq2 :
        ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
          (∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b)) =
        ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
          C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
      have hcomm :
          ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
            ∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b) =
          ∑ b ∈ Ico 1 n, ∑ a ∈ Ico 1 n,
            C (β a * (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2)) * W (q a) (q b) := by
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
        rw [← mul_assoc, ← map_mul]; congr 2; ring
      rw [hcomm, Finset.sum_comm, double_sum_W_antisym]
      apply Finset.sum_congr rfl; intro p _
      dsimp only [α, β]; congr 2; ring
    have hdist :
        ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
          (C (n : ℝ) * W tO1 (q b) + ∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b)) =
        (∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) * (C (n : ℝ) * W tO1 (q b)))
          + ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
              ∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hdist]
    linear_combination htO1_q + hqq2
  -- Combine Step A, hFirst, and hSecond!
  rw [hstepA, hFirst, hSecond]
  have hcombine :
      (∑ a ∈ Ico 1 n, C ((n : ℝ) * α a) * W (q a) O1)
        + (∑ a ∈ Ico 1 n, C (((n : ℝ) * ((n : ℝ) + 3) / 2) * β a) * W tO1 (q a))
        - (∑ a ∈ Ico 1 n, C ((a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2) * W tO1 (q a)) =
      ∑ a ∈ Ico 1 n, C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2) *
        (W (q a) O1 + W tO1 (q a)) := by
    rw [add_sub_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← sub_mul, ← map_sub]
    have hc1 : (n : ℝ) * α a = (n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
      dsimp only [α]; ring
    have hc2 : ((n : ℝ) * ((n : ℝ) + 3) / 2) * β a - (a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2 =
        (n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
      dsimp only [β]; ring
    rw [hc1, hc2, ← mul_add]
  linear_combination hcombine

/-! ## Section 4: Main Inductive Proof (`P_ind n`) and Final Theorem -/

/-- The full inductive invariant `P(n)` from Section 4 of `proof_j2_full.md`. -/
structure P_ind (n : ℕ) : Prop where
  O_rr : ∃ rO : Fin (n / 2) → ℝ, RealRooted (O2 n) (n / 2) rO ∧ ∀ i, rO i < 0
  q_rr : ∀ k, 1 ≤ k → k ≤ n →
    ∃ rq : Fin ((n - 1) / 2) → ℝ, RealRooted (qtilde2 n k) ((n - 1) / 2) rq ∧ ∀ i, rq i < 0
  q_interlace : 3 ≤ n → ∀ i j, 1 ≤ i → i < j → j ≤ n →
    ∀ ri rj, RealRooted (qtilde2 n i) ((n - 1) / 2) ri →
      RealRooted (qtilde2 n j) ((n - 1) / 2) rj → RootsStrictInterlace rj ri
  qO_interlace : 2 ≤ n → ∀ k, 1 ≤ k → k ≤ n →
    ∀ rk rO, RealRooted (qtilde2 n k) ((n - 1) / 2) rk →
      RealRooted (O2 n) (n / 2) rO → RootsStrictInterlace rk rO

/-- Helper: `O2 2 = C 2 + X`. -/
lemma O2_two : O2 2 = C 2 + X := by
  rw [O2_succ 1 le_rfl, Nat.Ico_succ_singleton, Finset.sum_singleton, O2_one]
  unfold q2; rw [qtilde2_one_one]; norm_num

/-- Helper: `qtilde2 2 1 = 1` and `qtilde2 2 2 = C 2`. -/
lemma qtilde2_two_one : qtilde2 2 1 = 1 := by rw [qtilde2_succ_one 1 le_rfl, O2_one]
lemma qtilde2_two_two : qtilde2 2 2 = C 2 := by
  rw [qtilde2_step_k 1 1 le_rfl le_rfl le_rfl, qtilde2_two_one, qtilde2_one_one]
  rw [← map_one C, ← map_add]; norm_num

/-- Helper: explicit formulas for `n = 3`. -/
lemma qtilde2_three_one : qtilde2 3 1 = C 2 + X := by rw [qtilde2_succ_one 2 (by omega), O2_two]
lemma qtilde2_three_two : qtilde2 3 2 = C 3 + X := by
  rw [qtilde2_step_k 2 1 (by omega) le_rfl (by omega), qtilde2_three_one, qtilde2_two_one]
  have : C (2 : ℝ) + X + 1 = (C 2 + C 1) + X := by simp; ring
  rw [this, ← map_add]; norm_num
lemma qtilde2_three_three : qtilde2 3 3 = C 5 + X := by
  rw [qtilde2_step_k 2 2 (by omega) (by omega) le_rfl, qtilde2_three_two, qtilde2_two_two]
  have : C (3 : ℝ) + X + C 2 = (C 3 + C 2) + X := by ring
  rw [this, ← map_add]; norm_num
lemma O2_three : O2 3 = C 6 + C 7 * X := by
  rw [O2_succ 2 (by omega), Finset.sum_Ico_succ_top (by omega : 1 ≤ 2),
    Nat.Ico_succ_singleton, Finset.sum_singleton, O2_two]
  unfold q2; rw [qtilde2_two_one, qtilde2_two_two]
  norm_num
  have h1 : C (3 : ℝ) * (C 2 + X) + (C 2 * X + C 2 * X) =
      (C 3 * C 2) + (C 3 + C 2 + C 2) * X := by ring
  rw [h1, ← map_mul, ← map_add, ← map_add]; norm_num

/-- Helper: any linear polynomial `C a + C b * X` with `b > 0` is `RealRooted` with root `-a / b`. -/
lemma realRooted_linear (a b : ℝ) (hb : 0 < b) :
    RealRooted (C a + C b * X) 1 (fun _ => -a / b) := by
  have hdeg : (C a + C b * X).natDegree = 1 := by
    have h1 : (C b * X).natDegree = 1 := by rw [natDegree_C_mul (ne_of_gt hb), natDegree_X]
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, h1]; omega), h1]
  have hlc : (C a + C b * X).leadingCoeff = b := by
    rw [leadingCoeff, hdeg, coeff_add, coeff_C, coeff_C_mul, coeff_X]; simp
  refine realRooted_of_roots (hlc.symm ▸ hb) hdeg (fun i j hij => absurd hij (by omega)) (fun _ => ?_)
  simp only [eval_add, eval_C, eval_mul, eval_X]
  field_simp [ne_of_gt hb]; ring

lemma realRooted_const_pos (c : ℝ) (hc : 0 < c) :
    RealRooted (C c) 0 (fun i => Fin.elim0 i) := by
  refine ⟨by simp [hc], fun i => Fin.elim0 i, by simp⟩

/-- Base case `n = 1`. -/
lemma P_ind_one : P_ind 1 := by
  refine ⟨⟨fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩, fun k hk1 hk2 => ?_,
    fun h => by omega, fun h => by omega⟩
  · simpa [O2_one] using realRooted_const_pos 1 zero_lt_one
  · rw [show k = 1 by omega]
    exact ⟨fun i => Fin.elim0 i, by simpa [qtilde2_one_one] using realRooted_const_pos 1 zero_lt_one,
      fun i => Fin.elim0 i⟩

/-- Base case `n = 2`. -/
lemma P_ind_two : P_ind 2 := by
  have hO2_rr : RealRooted (O2 2) 1 (fun _ => -2) := by
    have h := realRooted_linear 2 1 zero_lt_one
    simpa [O2_two] using h
  refine ⟨⟨fun _ => -2, hO2_rr, fun _ => by norm_num⟩, fun k hk1 hk2 => ?_,
    fun h => by omega, fun _ k hk1 hk2 rk rO hrk hrO => ?_⟩
  · have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨fun i => Fin.elim0 i, by simpa [qtilde2_two_one] using realRooted_const_pos 1 zero_lt_one,
        fun i => Fin.elim0 i⟩
    · exact ⟨fun i => Fin.elim0 i, by simpa [qtilde2_two_two] using realRooted_const_pos 2 (by norm_num),
        fun i => Fin.elim0 i⟩
  · exact Or.inr ⟨rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Base case `n = 3`. -/
lemma P_ind_three : P_ind 3 := by
  have hO3_rr : RealRooted (O2 3) 1 (fun _ => -(6 : ℝ) / 7) := by
    simpa [O2_three] using realRooted_linear 6 7 (by norm_num)
  have hq1_rr : RealRooted (qtilde2 3 1) 1 (fun _ => -2) := by
    simpa [qtilde2_three_one] using realRooted_linear 2 1 zero_lt_one
  have hq2_rr : RealRooted (qtilde2 3 2) 1 (fun _ => -3) := by
    simpa [qtilde2_three_two] using realRooted_linear 3 1 zero_lt_one
  have hq3_rr : RealRooted (qtilde2 3 3) 1 (fun _ => -5) := by
    simpa [qtilde2_three_three] using realRooted_linear 5 1 zero_lt_one
  have hlin_int : ∀ (a b : ℝ), a < b →
      RootsStrictInterlace (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) := fun a b hab =>
    Or.inl ⟨rfl, zero_lt_one, fun _ => hab, fun k hk => by omega⟩
  refine ⟨⟨fun _ => -(6 : ℝ) / 7, hO3_rr, fun _ => by norm_num⟩, fun k hk1 hk2 => ?_,
    fun _ i j hi1 hij hj3 ri rj hri hrj => ?_, fun _ k hk1 hk2 rk rO hrk hrO => ?_⟩
  · have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨_, hq1_rr, fun _ => by norm_num⟩
    · exact ⟨_, hq2_rr, fun _ => by norm_num⟩
    · exact ⟨_, hq3_rr, fun _ => by norm_num⟩
  · have : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hri.unique_roots hq1_rr, hrj.unique_roots hq2_rr]; exact hlin_int (-3) (-2) (by norm_num)
    · rw [hri.unique_roots hq1_rr, hrj.unique_roots hq3_rr]; exact hlin_int (-5) (-2) (by norm_num)
    · rw [hri.unique_roots hq2_rr, hrj.unique_roots hq3_rr]; exact hlin_int (-5) (-3) (by norm_num)
  · rw [hrO.unique_roots hO3_rr]
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [hrk.unique_roots hq1_rr]; exact hlin_int (-2) (-(6 : ℝ) / 7) (by norm_num)
    · rw [hrk.unique_roots hq2_rr]; exact hlin_int (-3) (-(6 : ℝ) / 7) (by norm_num)
    · rw [hrk.unique_roots hq3_rr]; exact hlin_int (-5) (-(6 : ℝ) / 7) (by norm_num)

/-- Main Inductive Step: assuming `P_ind (n - 1)` and `P_ind n` for `n ≥ 3`, prove `P_ind (n + 1)`. -/
lemma P_ind_step (n : ℕ) (hn : 3 ≤ n) (hprev : P_ind (n - 1)) (hcur : P_ind n) :
    P_ind (n + 1) := by
  have hpos_n := posCoeffs_O2_and_qtilde2 n (by omega)
  have hpos_n1 := posCoeffs_O2_and_qtilde2 (n + 1) (by omega)
  rcases hcur.O_rr with ⟨rO_n, hO_n_rr, hO_n_neg⟩
  -- Step 2a (Inner induction on `k ∈ [1, n + 1]`):
  -- `qtilde2 (n + 1) k` is real-rooted with negative roots and `qtilde2 n m ≺_str qtilde2 (n + 1) k` for `m ≥ k`.
  have hStep2a : ∀ k, 1 ≤ k → k ≤ n + 1 →
      ∃ rq : Fin (n / 2) → ℝ, RealRooted (qtilde2 (n + 1) k) (n / 2) rq ∧ (∀ i, rq i < 0) ∧
        (∀ m, k ≤ m → m ≤ n → ∀ rm, RealRooted (qtilde2 n m) ((n - 1) / 2) rm →
          RootsStrictInterlace rm rq) := by
    intro k hk1 hkn1
    induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk'0 : k' = 0
      · subst hk'0
        refine ⟨rO_n, by rwa [qtilde2_succ_one n (by omega)], hO_n_neg, fun m hm1 hmn rm hrm => ?_⟩
        exact hcur.qO_interlace (by omega) m hm1 hmn rm rO_n hrm hO_n_rr
      · rcases ih (by omega) (by omega) with ⟨rq_prev, hq_prev_rr, _, hprev_int⟩
        rcases hcur.q_rr k' (by omega) (by omega) with ⟨rm_k', hm_k'_rr, _⟩
        have hint_k' : RootsStrictInterlace rm_k' rq_prev :=
          hprev_int k' le_rfl (by omega) rm_k' hm_k'_rr
        have hpos_next := hpos_n1.2 (k' + 1) (by omega) hkn1
        simp only [Nat.add_sub_cancel] at hpos_next
        have hW_pos : ∀ t : ℝ, 0 < (W (qtilde2 (n + 1) (k' + 1)) (qtilde2 n k')).eval t := by
          intro t
          rw [qtilde2_step_k n k' (by omega) (by omega) (by omega), W_add_left, W_self, add_zero]
          exact lemma_1_1_necessity hm_k'_rr hq_prev_rr hint_k' t
        have hdeg_rel : ((qtilde2 (n + 1) (k' + 1)).natDegree = (n - 1) / 2 ∧ 0 < (n - 1) / 2) ∨
            (qtilde2 (n + 1) (k' + 1)).natDegree = (n - 1) / 2 + 1 := by
          rw [hpos_next.deg]; omega
        rcases lemma_1_1_sufficiency hm_k'_rr hpos_next.lc_pos hdeg_rel
            (fun i => hW_pos (rm_k' i)) with ⟨rq_raw, hrq_raw_rr, _⟩
        let rq : Fin (n / 2) → ℝ := fun i => rq_raw (i.cast hpos_next.deg.symm)
        have hrq_rr : RealRooted (qtilde2 (n + 1) (k' + 1)) (n / 2) rq := by
          refine ⟨hrq_raw_rr.lc_pos, fun a b hab => hrq_raw_rr.strictMono hab, ?_⟩
          conv_lhs => rw [hrq_raw_rr.factor]
          congr 1
          apply Finset.prod_bij (fun i _ => i.cast hpos_next.deg)
          · intro i _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨j.cast hpos_next.deg.symm, Finset.mem_univ _, by ext; simp⟩
          · intro i _; simp [rq]
        have hrq_neg : ∀ i, rq i < 0 := fun i => hpos_next.root_neg (hrq_rr.eval_root i)
        refine ⟨rq, hrq_rr, hrq_neg, fun m hm_ge hmn rm hrm => ?_⟩
        -- Right cone: `qtilde2 n m ≺_str qtilde2 (n + 1) k'` AND `qtilde2 n m ≺_str qtilde2 n k'`!
        have h1 := hprev_int m (by omega) hmn rm hrm
        have h2 := hcur.q_interlace hn k' m (by omega) (by omega) hmn rm_k' rm hm_k'_rr hrm
        have hW_m : ∀ t : ℝ, 0 < (W (qtilde2 (n + 1) (k' + 1)) (qtilde2 n m)).eval t := by
          intro t
          rw [qtilde2_step_k n k' (by omega) (by omega) (by omega), W_add_left, eval_add]
          exact add_pos (lemma_1_1_necessity hrm hq_prev_rr h1 t)
            (lemma_1_1_necessity hrm hm_k'_rr h2 t)
        rcases lemma_1_1_sufficiency hrm hpos_next.lc_pos hdeg_rel
            (fun i => hW_m (rm i)) with ⟨rq_m, hrq_m_rr, hint_m⟩
        -- Transfer `hint_m` from `rq_m` to `rq` via uniqueness of roots!
        have heq_roots : (fun i : Fin (n / 2) => rq_m (i.cast hpos_next.deg.symm)) = rq := by
          have hrq_m_rr' : RealRooted (qtilde2 (n + 1) (k' + 1)) (n / 2)
              (fun i => rq_m (i.cast hpos_next.deg.symm)) := by
            refine ⟨hrq_m_rr.lc_pos, fun a b hab => hrq_m_rr.strictMono hab, ?_⟩
            conv_lhs => rw [hrq_m_rr.factor]
            congr 1
            apply Finset.prod_bij (fun i _ => i.cast hpos_next.deg)
            · intro i _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j _; exact ⟨j.cast hpos_next.deg.symm, Finset.mem_univ _, by ext; simp⟩
            · intro i _; simp
          exact hrq_m_rr'.unique_roots hrq_rr
        rcases hint_m with ⟨heq, hpos, h1', h2'⟩ | ⟨heq, h1', h2'⟩
        · refine Or.inl ⟨by rw [hpos_next.deg] at heq; omega, hpos, fun i => ?_, fun i hi => ?_⟩
          · have := h1' i; rw [← heq_roots]; simpa using this
          · have := h2' i hi; rw [← heq_roots]; simpa using this
        · refine Or.inr ⟨by rw [hpos_next.deg] at heq; omega, fun i => ?_, fun i => ?_⟩
          · have := h1' i; rw [← heq_roots]; simpa using this
          · have := h2' i; rw [← heq_roots]; simpa using this
  -- Step 2b: Pairwise strict interlacing `qtilde2 (n + 1) b ≺_str qtilde2 (n + 1) a` for `1 ≤ a < b ≤ n + 1`
  have hStep2b : ∀ a b, 1 ≤ a → a < b → b ≤ n + 1 →
      ∀ ra rb, RealRooted (qtilde2 (n + 1) a) (n / 2) ra →
        RealRooted (qtilde2 (n + 1) b) (n / 2) rb → RootsStrictInterlace rb ra := by
    intro a b ha1 hab hbn1 ra rb hra hrb
    -- `qtilde2 (n + 1) b = qtilde2 (n + 1) a + S_{a, b}` where `S_{a, b} = ∑_{j=a}^{b-1} qtilde2 n j`
    set S : Polynomial ℝ := ∑ j ∈ Ico a b, qtilde2 n j
    have hqb_eq : qtilde2 (n + 1) b = qtilde2 (n + 1) a + S := by
      rw [qtilde2_succ n b (by omega) (by omega) hbn1,
        qtilde2_succ n a (by omega) ha1 (by omega), add_assoc]
      congr 1
      exact (Finset.sum_Ico_consecutive (qtilde2 n) ha1 hab.le).symm
    have hW_Sa : ∀ t : ℝ, 0 < (W (qtilde2 (n + 1) a) S).eval t := by
      intro t
      dsimp only [S]
      rw [W_sum_right, eval_sum_eq]
      apply Finset.sum_pos
      · intro j hj
        have hja : a ≤ j := (Finset.mem_Ico.mp hj).1
        have hjb : j < b := (Finset.mem_Ico.mp hj).2
        rcases hStep2a a ha1 (by omega) with ⟨ra', hra', _, hint_a⟩
        rcases hcur.q_rr j (by omega) (by omega) with ⟨rj, hrj, _⟩
        have hint_ja := hint_a j hja (by omega) rj hrj
        rw [hra'.unique_roots hra] at hint_ja
        exact lemma_1_1_necessity hrj hra hint_ja t
      · exact ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩
    have hW_ba : ∀ t : ℝ, 0 < (W (qtilde2 (n + 1) a) (qtilde2 (n + 1) b)).eval t := by
      intro t
      rw [hqb_eq, W_add_right, W_self, zero_add]
      exact hW_Sa t
    have hpos_b := hpos_n1.2 b (by omega) hbn1
    simp only [Nat.add_sub_cancel] at hpos_b
    rcases lemma_1_2_left_sufficiency hra hpos_b.lc_pos
        (Or.inl ⟨hpos_b.deg.symm, by rw [hpos_b.deg]; omega⟩) (fun i => hW_ba (ra i)) with ⟨rb_raw, hrb_raw, hint_ba⟩
    have heq_rb : (fun i : Fin (n / 2) => rb_raw (i.cast hpos_b.deg.symm)) = rb := by
      have hrb_raw' : RealRooted (qtilde2 (n + 1) b) (n / 2) (fun i => rb_raw (i.cast hpos_b.deg.symm)) := by
        refine ⟨hrb_raw.lc_pos, fun x y hxy => hrb_raw.strictMono hxy, ?_⟩
        conv_lhs => rw [hrb_raw.factor]
        congr 1
        apply Finset.prod_bij (fun i _ => i.cast hpos_b.deg)
        · intro i _; exact Finset.mem_univ _
        · intro x _ y _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨j.cast hpos_b.deg.symm, Finset.mem_univ _, by ext; simp⟩
        · intro i _; simp
      exact hrb_raw'.unique_roots hrb
    rcases hint_ba with ⟨heq, hpos, h1', h2'⟩ | ⟨heq, _, _⟩
    · refine Or.inl ⟨rfl, by omega, fun i => ?_, fun i hi => ?_⟩
      · have := h1' (i.cast hpos_b.deg.symm); rw [← heq_rb]; simpa using this
      · have := h2' (i.cast hpos_b.deg.symm) (by simp; omega); rw [← heq_rb]; simpa using this
    · rw [hpos_b.deg] at heq; omega
  -- Step 3: Real-rootedness of `O2 (n + 1)` and `O2 n ≺_str O2 (n + 1)`
  have hW_O : ∀ t : ℝ, 0 < (W (O2 (n + 1)) (O2 n)).eval t := by
    intro t
    rw [O2_succ n (by omega), W_add_left, W_C_mul_left, W_self, mul_zero, zero_add,
      W_sum_left, eval_sum_eq]
    apply Finset.sum_pos
    · intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjn : j ≤ n := by have := (Finset.mem_Ico.mp hj).2; omega
      rw [W_C_mul_left, eval_mul, eval_C]
      apply mul_pos (by exact_mod_cast (by omega : 0 < n + 1 - j))
      rcases hcur.q_rr j hj1 hjn with ⟨rj, hrj, hrj_neg⟩
      have hint_j := hcur.qO_interlace (by omega) j hj1 hjn rj rO_n hrj hO_n_rr
      have hshift := (lemma_1_3_shift_iff hrj_neg hO_n_neg (by omega)).mp hint_j
      have hqj_rr := realRooted_X_mul hrj hrj_neg
      exact lemma_1_1_necessity hO_n_rr hqj_rr hshift t
    · exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hpos_On1 := hpos_n1.1
  have hdeg_On1 : ((O2 (n + 1)).natDegree = n / 2 ∧ 0 < n / 2) ∨
      (O2 (n + 1)).natDegree = n / 2 + 1 := by
    rw [hpos_On1.deg]; omega
  rcases lemma_1_1_sufficiency hO_n_rr hpos_On1.lc_pos hdeg_On1
      (fun i => hW_O (rO_n i)) with ⟨rO_raw, hrO_raw, hint_On1_raw⟩
  let rO_n1 : Fin ((n + 1) / 2) → ℝ := fun i => rO_raw (i.cast hpos_On1.deg.symm)
  have hO_n1_rr : RealRooted (O2 (n + 1)) ((n + 1) / 2) rO_n1 := by
    refine ⟨hrO_raw.lc_pos, fun a b hab => hrO_raw.strictMono hab, ?_⟩
    conv_lhs => rw [hrO_raw.factor]
    congr 1
    apply Finset.prod_bij (fun i _ => i.cast hpos_On1.deg)
    · intro i _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _; exact ⟨j.cast hpos_On1.deg.symm, Finset.mem_univ _, by ext; simp⟩
    · intro i _; simp [rO_n1]
  have hO_n1_neg : ∀ i, rO_n1 i < 0 := fun i => hpos_On1.root_neg (hO_n1_rr.eval_root i)
  have hint_q1_O : RootsStrictInterlace rO_n rO_n1 := by
    rcases hint_On1_raw with ⟨heq, hpos, h1', h2'⟩ | ⟨heq, h1', h2'⟩
    · refine Or.inl ⟨by rw [hpos_On1.deg] at heq; omega, hpos, fun i => ?_, fun i hi => ?_⟩
      · simpa [rO_n1] using h1' i
      · simpa [rO_n1] using h2' i hi
    · refine Or.inr ⟨by rw [hpos_On1.deg] at heq; omega, fun i => ?_, fun i => ?_⟩
      · simpa [rO_n1] using h1' i
      · simpa [rO_n1] using h2' i
  -- Step 4: Strict interlacing `qtilde2 (n + 1) (n + 1) ≺_str O2 (n + 1)` via Lemma 3.1!
  have hW_top : ∀ t : ℝ, 0 < (W (q2 (n + 1) (n + 1)) (O2 (n + 1))).eval t := by
    intro t
    rw [lemma_3_1_universal_wronskian n (by omega)]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sum_eq]
    -- Term 1 + Term 4: `(n+1) O_n(t)^2 + (n^2(n+3)/2) O_{n-1}(t)^2 > 0` because `O_{n-1} ≺_str O_n`!
    have hsq_pos : 0 < ((n + 1 : ℕ) : ℝ) * (O2 n).eval t ^ 2 +
        ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * (O2 (n - 1)).eval t ^ 2 := by
      have hc1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hc2 : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2 := by positivity
      by_cases h0 : (O2 n).eval t = 0
      · -- Since `O_{n-1} = qtilde2 n 1 ≺_str O_n`, `O_{n-1}(t) ≠ 0` when `O_n(t) = 0`!
        rcases hprev.O_rr with ⟨rO_prev, hO_prev_rr, _⟩
        have hq1_eq : qtilde2 n 1 = O2 (n - 1) := by
          have := qtilde2_succ_one (n - 1) (by omega)
          rwa [show n - 1 + 1 = n by omega] at this
        have hint_prev := hcur.qO_interlace (by omega) 1 le_rfl (by omega) rO_prev rO_n
          (by rwa [hq1_eq]) hO_n_rr
        have hW_prev := lemma_1_1_necessity hO_prev_rr hO_n_rr hint_prev t
        have hne : (O2 (n - 1)).eval t ≠ 0 := by
          intro h0'
          unfold W at hW_prev
          rw [eval_sub, eval_mul, eval_mul, h0, h0', mul_zero, zero_mul, sub_self] at hW_prev
          exact lt_irrefl 0 hW_prev
        nlinarith [sq_pos_of_ne_zero hne, sq_nonneg ((O2 n).eval t)]
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg ((O2 (n - 1)).eval t)]
    -- Term 2: `∑ j, (n + 1 - j) W(X * O_n, q_{n, j}) ≥ 0`
    have hT2 : 0 ≤ ∑ j ∈ Ico 1 (n + 1),
        (C ((n + 1 - j : ℕ) : ℝ) * W (X * O2 n) (q2 n j)).eval t := by
      apply Finset.sum_nonneg; intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjn : j ≤ n := by have := (Finset.mem_Ico.mp hj).2; omega
      rw [eval_mul, eval_C]
      apply mul_nonneg (by positivity)
      unfold q2; rw [W_X_mul_X_mul, eval_mul, eval_pow, eval_X]
      rcases hcur.q_rr j hj1 hjn with ⟨rj, hrj, _⟩
      have hint_j := hcur.qO_interlace (by omega) j hj1 hjn rj rO_n hrj hO_n_rr
      exact mul_nonneg (sq_nonneg t) (lemma_1_1_necessity hrj hO_n_rr hint_j t).le
    -- Term 3: `∑ k, (k - 1) W(q_{n, k}, O_n) ≥ 0`
    have hT3 : 0 ≤ ∑ k ∈ Ico 1 (n + 1),
        (C ((k - 1 : ℕ) : ℝ) * W (q2 n k) (O2 n)).eval t := by
      apply Finset.sum_nonneg; intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; omega
      rw [eval_mul, eval_C]
      apply mul_nonneg (by positivity)
      rcases hcur.q_rr k hk1 hkn with ⟨rk, hrk, hrk_neg⟩
      have hint_k := hcur.qO_interlace (by omega) k hk1 hkn rk rO_n hrk hO_n_rr
      have hshift := (lemma_1_3_shift_iff hrk_neg hO_n_neg (by omega)).mp hint_k
      exact (lemma_1_1_necessity hO_n_rr (realRooted_X_mul hrk hrk_neg) hshift t).le
    -- Term 5: `∑ a, n(n-a)(n-a+3)/2 * (W(q_{n-1, a}, O_{n-1}) + W(X * O_{n-1}, q_{n-1, a})) ≥ 0`
    have hT5 : 0 ≤ ∑ a ∈ Ico 1 n,
        (C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2) *
          (W (q2 (n - 1) a) (O2 (n - 1)) + W (X * O2 (n - 1)) (q2 (n - 1) a))).eval t := by
      apply Finset.sum_nonneg; intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
      have han : a ≤ n - 1 := by have := (Finset.mem_Ico.mp ha).2; omega
      rw [eval_mul, eval_C, eval_add]
      have hcoeff_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
        have h1 : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a ≤ n)
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h2 : 0 ≤ ((n : ℝ) - a) * ((n : ℝ) - a + 3) := by nlinarith
        nlinarith
      apply mul_nonneg hcoeff_nn
      rcases hprev.O_rr with ⟨rO_prev, hO_prev_rr, hO_prev_neg⟩
      rcases hprev.q_rr a ha1 han with ⟨ra, hra, hra_neg⟩
      have hint_a := hprev.qO_interlace (by omega) a ha1 han ra rO_prev hra hO_prev_rr
      have hshift := (lemma_1_3_shift_iff hra_neg hO_prev_neg (by omega)).mp hint_a
      have h1 := (lemma_1_1_necessity hO_prev_rr (realRooted_X_mul hra hra_neg) hshift t).le
      have h2 : 0 ≤ (W (X * O2 (n - 1)) (q2 (n - 1) a)).eval t := by
        unfold q2; rw [W_X_mul_X_mul, eval_mul, eval_pow, eval_X]
        exact mul_nonneg (sq_nonneg t) (lemma_1_1_necessity hra hO_prev_rr hint_a t).le
      change 0 ≤ (W (X * qtilde2 (n - 1) a) (O2 (n - 1))).eval t +
        (W (X * O2 (n - 1)) (q2 (n - 1) a)).eval t
      linarith
    simp only [eval_mul, eval_C, eval_add] at hT2 hT3 hT5
    linarith
  -- Deduce `qtilde2 (n + 1) (n + 1) ≺_str O2 (n + 1)` from `hW_top`!
  rcases hStep2a (n + 1) (by omega) le_rfl with ⟨rq_top, hq_top_rr, hq_top_neg, _⟩
  have hint_top_O : RootsStrictInterlace rq_top rO_n1 := by
    have hq2_top_rr := realRooted_X_mul hq_top_rr hq_top_neg
    have hdeg_q2 : (X * qtilde2 (n + 1) (n + 1)).natDegree = n / 2 + 1 := hq2_top_rr.natDegree_eq
    have hdeg_rel : ((X * qtilde2 (n + 1) (n + 1)).natDegree = (n + 1) / 2 ∧ 0 < (n + 1) / 2) ∨
        (X * qtilde2 (n + 1) (n + 1)).natDegree = (n + 1) / 2 + 1 := by
      rw [hdeg_q2]; omega
    rcases lemma_1_1_sufficiency hO_n1_rr hq2_top_rr.lc_pos hdeg_rel
        (fun i => hW_top (rO_n1 i)) with ⟨rq2_raw, hrq2_raw, hint_O_q2⟩
    have heq_q2 : (fun i : Fin (n / 2 + 1) => rq2_raw (i.cast hdeg_q2.symm)) =
        (fun i : Fin (n / 2 + 1) => if hi : i.val < n / 2 then rq_top ⟨i.val, hi⟩ else 0) := by
      have hrq2_raw' : RealRooted (X * qtilde2 (n + 1) (n + 1)) (n / 2 + 1)
          (fun i => rq2_raw (i.cast hdeg_q2.symm)) := by
        refine ⟨hrq2_raw.lc_pos, fun a b hab => hrq2_raw.strictMono hab, ?_⟩
        conv_lhs => rw [hrq2_raw.factor]
        congr 1
        apply Finset.prod_bij (fun i _ => i.cast hdeg_q2)
        · intro i _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨j.cast hdeg_q2.symm, Finset.mem_univ _, by ext; simp⟩
        · intro i _; simp
      exact hrq2_raw'.unique_roots hq2_top_rr
    have hint_O_q2' : RootsStrictInterlace rO_n1
        (fun i : Fin (n / 2 + 1) => if hi : i.val < n / 2 then rq_top ⟨i.val, hi⟩ else 0) := by
      rcases hint_O_q2 with ⟨heq, hpos, h1', h2'⟩ | ⟨heq, h1', h2'⟩
      · refine Or.inl ⟨by rw [hdeg_q2] at heq; omega, hpos, fun i => ?_, fun i hi => ?_⟩
        · have := h1' i; rw [← heq_q2]; simpa using this
        · have := h2' i hi; rw [← heq_q2]; simpa using this
      · refine Or.inr ⟨by rw [hdeg_q2] at heq; omega, fun i => ?_, fun i => ?_⟩
        · have := h1' i; rw [← heq_q2]; simpa using this
        · have := h2' i; rw [← heq_q2]; simpa using this
    exact (lemma_1_3_shift_iff hq_top_neg hO_n1_neg (by omega)).mpr hint_O_q2'
  -- Step 5: Assemble `P_ind (n + 1)` using the Sandwich Lemma!
  refine ⟨⟨rO_n1, hO_n1_rr, hO_n1_neg⟩, fun k hk1 hkn1 => ?_,
    fun _ i j hi1 hij hjn1 ri rj hri hrj => by
      exact hStep2b i j hi1 hij hjn1 ri rj hri hrj,
    fun _ k hk1 hkn1 rk rO hrk hrO => ?_⟩
  · rcases hStep2a k hk1 hkn1 with ⟨rq, hrq, hrq_neg, _⟩
    exact ⟨rq, by simpa using hrq, hrq_neg⟩
  · rw [hrO.unique_roots hO_n1_rr]
    have h1 : ∀ i : Fin (n / 2), rq_top i ≤ rk i := by
      by_cases hkn : k = n + 1
      · subst hkn; rw [hrk.unique_roots hq_top_rr]; intro i; exact le_rfl
      · have hint := hStep2b k (n + 1) hk1 (by omega) le_rfl rk rq_top hrk hq_top_rr
        rcases hint with ⟨_, _, hle, _⟩ | ⟨heq, _, _⟩
        · intro i; exact le_of_lt (hle i)
        · omega
    have h2 : ∀ i : Fin (n / 2), rk i ≤ rO_n i := by
      by_cases hk1' : k = 1
      · subst hk1'
        have hq1_rr : RealRooted (qtilde2 (n + 1) 1) (n / 2) rO_n := by
          rwa [qtilde2_succ_one n (by omega)]
        rw [hrk.unique_roots hq1_rr]; intro i; exact le_rfl
      · have hq1_rr : RealRooted (qtilde2 (n + 1) 1) (n / 2) rO_n := by
          rwa [qtilde2_succ_one n (by omega)]
        have hint := hStep2b 1 k le_rfl (by omega) hkn1 rO_n rk hq1_rr hrk
        rcases hint with ⟨_, _, hle, _⟩ | ⟨heq, _, _⟩
        · intro i; exact le_of_lt (hle i)
        · omega
    exact lemma_1_4_sandwich h1 h2 hint_top_O hint_q1_O

/-- Full induction: `P_ind n` holds for all `n ≥ 1`. -/
theorem P_ind_all : ∀ n ≥ 1, P_ind n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · omega
    · exact P_ind_one
    · exact P_ind_two
    · exact P_ind_three
    · exact P_ind_step (m + 3) (by omega) (ih (m + 2) (by omega) (by omega))
        (ih (m + 3) (by omega) (by omega))

/-- **Main Theorem (Full `j = 2` Case of Alexandersson's Ordered Big-Block Conjecture):**
    1. For every `n ≥ 1`, `O_n(t)` has degree `⌊n / 2⌋`, positive coefficients, and all roots
       real, simple, and strictly negative.
    2. For every `n ≥ 2`, `O_n(t) ≺_str O_{n+1}(t)` (strict Obreschkoff interlacing). -/
theorem alexandersson_j2_full :
    (∀ n ≥ 1, PosCoeffs (O2 n) (n / 2) ∧
      ∃ rO : Fin (n / 2) → ℝ, RealRooted (O2 n) (n / 2) rO ∧ ∀ i, rO i < 0) ∧
    (∀ n ≥ 2, ∀ r1 r2, RealRooted (O2 n) (n / 2) r1 →
      RealRooted (O2 (n + 1)) ((n + 1) / 2) r2 → RootsStrictInterlace r1 r2) := by
  refine ⟨fun n hn => ⟨(posCoeffs_O2_and_qtilde2 n hn).1, (P_ind_all n hn).O_rr⟩,
    fun n hn r1 r2 hr1 hr2 => ?_⟩
  have hP := P_ind_all (n + 1) (by omega)
  have hq1 : qtilde2 (n + 1) 1 = O2 n := qtilde2_succ_one n (by omega)
  have hr1' : RealRooted (qtilde2 (n + 1) 1) ((n + 1 - 1) / 2) r1 := by
    simpa [hq1] using hr1
  exact hP.qO_interlace (by omega) 1 le_rfl (by omega) r1 r2 hr1' hr2

end OrderedBigBlockJ2
