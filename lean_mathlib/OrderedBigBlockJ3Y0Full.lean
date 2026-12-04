/-
  OrderedBigBlockJ3Y0Full.lean
  Complete, end-to-end Lean 4 + Mathlib4 formalization of Theorem 1 of `proof_j3_j4.md`:
  the full j = 3, y = 0 case (ordered set partitions with no 2-blocks) of Alexandersson's
  Ordered Big-Block Conjecture.

  Combines the Wronskian/Interlacing engine from `OrderedBigBlockJ2.lean` with the exact
  all-n closed-form Wronskian identities (including Lemma 2.3 Step C) from
  `OrderedBigBlockJ3.lean`.

  Target: Lean 4.36.0 + Mathlib4 (v4.36.0).
  Zero `sorry`s, zero `axiom`s.
-/

import MathlibProject.OrderedBigBlockJ2
import MathlibProject.OrderedBigBlockJ3

open scoped BigOperators
open Finset Polynomial
open OrderedBigBlockJ2 OrderedBigBlockJ3

namespace OrderedBigBlockJ3Y0Full

/-- The two Wronskian definitions (`OrderedBigBlockJ2.W` and `OrderedBigBlockJ3.W`) are identical. -/
lemma W_eq (g f : Polynomial ℝ) : OrderedBigBlockJ3.W g f = OrderedBigBlockJ2.W g f := rfl

/-! ## Section 1: Common-Interlacer Transitivity Lemmas -/

/-- If `r₁, r₂ : Fin d → ℝ` (`0 < d`) satisfy `r₁ i < r₂ i` and both strictly interlace
    a common tuple `rG : Fin e → ℝ`, then `r₁ ≺_str r₂`. -/
lemma common_interlacer_same_deg {d e : ℕ} (hd : 0 < d)
    {r₁ r₂ : Fin d → ℝ} {rG : Fin e → ℝ}
    (hlt : ∀ i : Fin d, r₁ i < r₂ i)
    (h1G : RootsStrictInterlace r₁ rG) (h2G : RootsStrictInterlace r₂ rG) :
    RootsStrictInterlace r₁ r₂ := by
  refine Or.inl ⟨rfl, hd, hlt, fun k hk => ?_⟩
  rcases h1G with ⟨heq, _, _, h1b⟩ | ⟨heq, h1a, _⟩
  · rcases h2G with ⟨_, _, h2a, _⟩ | ⟨heq', _, _⟩
    · exact lt_trans (h2a k) (h1b k hk)
    · omega
  · rcases h2G with ⟨heq', _, _, _⟩ | ⟨_, _, h2b⟩
    · omega
    · exact lt_trans (h2b k) (h1a ⟨k.val + 1, hk⟩)

/-- Common-interlacer lemma for `q̃_{n, k} ≺_str O_{n-1}`:
    Given `q̃ ≺_str O_n`, `O_{n-1} ≺_str O_n`, `O_{n-2} ≺_str O_{n-1}`, and `q̃ ≤ O_{n-2}`
    rootwise (all same degree `d0`), deduce `q̃ ≺_str O_{n-1}`. -/
lemma common_interlacer_mid {d0 d1 d2 : ℕ} (hd0 : 0 < d0)
    (hdeg01 : d1 = d0 ∨ d1 = d0 + 1) (hdeg12 : d2 = d1 ∨ d2 = d1 + 1)
    (hdeg02 : d2 = d0 ∨ d2 = d0 + 1)
    {rq rO0 : Fin d0 → ℝ} {rO1 : Fin d1 → ℝ} {rO2 : Fin d2 → ℝ}
    (h_le : ∀ i : Fin d0, rq i ≤ rO0 i)
    (hq2 : RootsStrictInterlace rq rO2)
    (h12 : RootsStrictInterlace rO1 rO2)
    (h01 : RootsStrictInterlace rO0 rO1) :
    RootsStrictInterlace rq rO1 := by
  rcases hdeg01 with rfl | rfl
  · -- `d1 = d0`: either `d2 = d0` or `d2 = d0 + 1`
    rcases h01 with ⟨_, _, h01a, _⟩ | ⟨heq, _, _⟩
    · refine Or.inl ⟨rfl, hd0, fun k => lt_of_le_of_lt (h_le k) (h01a k), fun k hk => ?_⟩
      rcases h12 with ⟨heq12, _, h12a, _⟩ | ⟨heq12, _, h12b⟩
      · rcases hq2 with ⟨_, _, _, hq2b⟩ | ⟨heq', _, _⟩
        · exact lt_trans (h12a k) (hq2b k hk)
        · omega
      · rcases hq2 with ⟨heq', _, _, _⟩ | ⟨_, hq2a, _⟩
        · omega
        · exact lt_trans (h12b k) (hq2a ⟨k.val + 1, hk⟩)
    · omega
  · -- `d1 = d0 + 1`: since `d2 ≤ d0 + 1`, we must have `d2 = d0 + 1`!
    have hd2 : d2 = d0 + 1 := by omega
    subst hd2
    rcases h01 with ⟨heq, _, _, _⟩ | ⟨_, _, h01b⟩
    · omega
    · rcases h12 with ⟨_, _, h12a, _⟩ | ⟨heq, _, _⟩
      · rcases hq2 with ⟨heq, _, _, _⟩ | ⟨_, hq2a, _⟩
        · omega
        · refine Or.inr ⟨rfl, fun k => ?_, fun k => lt_of_le_of_lt (h_le k) (h01b k)⟩
          exact lt_trans (h12a ⟨k.val, by omega⟩) (hq2a k)
      · omega

/-- Helper to cast `RealRooted f d' r_raw` along `hdeg : d' = d`. -/
lemma realRooted_cast_deg {f : Polynomial ℝ} {d d' : ℕ} {r : Fin d' → ℝ}
    (hf : RealRooted f d' r) (hdeg : d' = d) :
    RealRooted f d (fun i => r (i.cast hdeg.symm)) := by
  refine ⟨hf.lc_pos, fun a b hab => hf.strictMono hab, ?_⟩
  conv_lhs => rw [hf.factor]
  congr 1
  apply Finset.prod_bij (fun i _ => i.cast hdeg)
  · intro i _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _; exact ⟨j.cast hdeg.symm, Finset.mem_univ _, by ext; simp⟩
  · intro i _; simp

/-- Helper to cast `RootsStrictInterlace` in its second argument. -/
lemma rsi_cast_right {d e e' : ℕ} {α : Fin d → ℝ} {β : Fin e' → ℝ}
    (h : RootsStrictInterlace α β) (he : e' = e) :
    RootsStrictInterlace α (fun i : Fin e => β (i.cast he.symm)) := by
  cases he; exact h

/-- Helper to cast `RootsStrictInterlace` in its first argument. -/
lemma rsi_cast_left {d d' e : ℕ} {α : Fin d' → ℝ} {β : Fin e → ℝ}
    (h : RootsStrictInterlace α β) (hd : d' = d) :
    RootsStrictInterlace (fun i : Fin d => α (i.cast hd.symm)) β := by
  cases hd; exact h

/-! ## Section 2: Degrees and Positive Coefficients for `O3 0 n` and `qtilde3 0 n k` -/

lemma qtilde3_succ_two (n : ℕ) (hn : 1 ≤ n) : qtilde3 0 (n + 1) 2 = O3 0 (n - 1) := by
  rw [qtilde3_succ 0 n 2 hn le_rfl (by omega)]; simp

/-- Exact degrees and positive coefficients for `O3 0 n` (`⌊n / 3⌋`) and
    `qtilde3 0 n k` (`⌊(n - 2) / 3⌋`) for all `n ≥ 1` and `2 ≤ k ≤ n`. -/
theorem posCoeffs_O3_y0 : ∀ n ≥ 1,
    PosCoeffs (O3 0 n) (n / 3) ∧
      ∀ k, 2 ≤ k → k ≤ n → PosCoeffs (qtilde3 0 n k) ((n - 2) / 3) := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · exact ⟨⟨by simp [O3_one], fun i hi => by simp [show i = 0 by omega, O3_one]⟩,
        fun k hk1 hk2 => by omega⟩
    · have hprev := ih (m + 1) (by omega) (by omega)
      have hprev2 : PosCoeffs (O3 0 m) (m / 3) := by
        cases m with
        | zero => exact ⟨by simp [O3_zero], fun i hi => by simp [show i = 0 by omega, O3_zero]⟩
        | succ m' => exact (ih (m' + 1) (by omega) (by omega)).1
      have hq : ∀ k, 2 ≤ k → k ≤ m + 2 → PosCoeffs (qtilde3 0 (m + 2) k) (m / 3) := by
        intro k hk2 hkm
        rw [qtilde3_succ 0 (m + 1) k (by omega) hk2 hkm]
        simp only [Nat.add_sub_cancel]
        have hlead : PosCoeffs (C ((k - 1 : ℕ) : ℝ) * O3 0 m) (m / 3) :=
          hprev2.C_mul (by exact_mod_cast (by omega : 0 < k - 1))
        by_cases hk : 2 < k
        · have hsum := PosCoeffs.sum_Ico hk (fun i hi =>
            hprev.2 i (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega))
          have hadd := hlead.add hsum
          have hmax : max (m / 3) ((m - 1) / 3) = m / 3 := by omega
          rw [show m + 1 - 2 = m - 1 by omega] at hadd
          rwa [hmax] at hadd
        · have hk2' : k = 2 := by omega
          subst hk2'; simpa using hlead
      have hO : PosCoeffs (O3 0 (m + 2)) ((m + 2) / 3) := by
        rw [O3_succ 0 (m + 1) (by omega)]
        simp only [zero_mul, map_zero, add_zero]
        have h1 : PosCoeffs (C ((m + 2 : ℕ) : ℝ) * O3 0 (m + 1)) ((m + 1) / 3) :=
          hprev.1.C_mul (by positivity)
        by_cases hm0 : m = 0
        · subst hm0; simpa using h1
        · set S : Polynomial ℝ :=
            ∑ i ∈ Ico 2 (m + 2), C ((m + 2 - i : ℕ) : ℝ) * qtilde3 0 (m + 1) i
          have hS : PosCoeffs S ((m - 1) / 3) := by
            apply PosCoeffs.sum_Ico (by omega)
            intro i hi
            have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
            have him : i ≤ m + 1 := by have := (Finset.mem_Ico.mp hi).2; omega
            have hqi := hprev.2 i hi2 him
            rw [show m + 1 - 2 = m - 1 by omega] at hqi
            exact hqi.C_mul (by exact_mod_cast (by omega : 0 < m + 2 - i))
          have hsum_eq :
              ∑ i ∈ Ico 2 (m + 2), C ((m + 2 - i : ℕ) : ℝ) * q3 0 (m + 1) i = X * S := by
            dsimp only [S]; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; unfold q3; ring
          rw [hsum_eq]
          have hdeg_eq : (m + 2) / 3 = (m - 1) / 3 + 1 := by omega
          have hpos : ∀ i ≤ (m + 2) / 3,
              0 < (C ((m + 2 : ℕ) : ℝ) * O3 0 (m + 1) + X * S).coeff i := by
            intro i hi
            cases i with
            | zero =>
              have hX0 : (X * S).coeff 0 = 0 := by simp
              rw [coeff_add, hX0, add_zero]
              exact h1.pos 0 (Nat.zero_le _)
            | succ r =>
              rw [coeff_add, coeff_X_mul]
              have hS_pos : 0 < S.coeff r := hS.pos r (by omega)
              by_cases hr : r + 1 ≤ (m + 1) / 3
              · linarith [h1.pos (r + 1) hr]
              · have : (C ((m + 2 : ℕ) : ℝ) * O3 0 (m + 1)).coeff (r + 1) = 0 :=
                  coeff_eq_zero_of_natDegree_lt (by rw [h1.deg]; omega)
                linarith
          have hle : (C ((m + 2 : ℕ) : ℝ) * O3 0 (m + 1) + X * S).natDegree ≤ (m + 2) / 3 := by
            refine le_trans (natDegree_add_le _ _) (max_le (by rw [h1.deg]; omega) ?_)
            have hSne : S ≠ 0 := by intro h; have := hS.lc_pos; rw [h] at this; simp at this
            rw [natDegree_X_mul hSne, hS.deg]; omega
          have hge : (m + 2) / 3 ≤ (C ((m + 2 : ℕ) : ℝ) * O3 0 (m + 1) + X * S).natDegree :=
            le_natDegree_of_ne_zero (ne_of_gt (hpos _ le_rfl))
          exact ⟨le_antisymm hle hge, hpos⟩
      exact ⟨hO, fun k hk2 hkm => by simpa [Nat.add_sub_cancel] using hq k hk2 hkm⟩

/-! ## Section 3: Base Cases (`n = 1, 2, 3, 4, 5`) -/

/-- The inductive invariant `P_3(n)` for `j = 3, y = 0`. -/
structure P3_y0 (n : ℕ) : Prop where
  O_rr : ∃ rO : Fin (n / 3) → ℝ, RealRooted (O3 0 n) (n / 3) rO ∧ ∀ i, rO i < 0
  q_rr : ∀ k, 2 ≤ k → k ≤ n →
    ∃ rq : Fin ((n - 2) / 3) → ℝ, RealRooted (qtilde3 0 n k) ((n - 2) / 3) rq ∧ ∀ i, rq i < 0
  q_int : 5 ≤ n → ∀ i j, 2 ≤ i → i < j → j ≤ n →
    ∀ ri rj, RealRooted (qtilde3 0 n i) ((n - 2) / 3) ri →
      RealRooted (qtilde3 0 n j) ((n - 2) / 3) rj → RootsStrictInterlace rj ri
  qO_int : 3 ≤ n → ∀ k, 2 ≤ k → k ≤ n →
    ∀ rk rO, RealRooted (qtilde3 0 n k) ((n - 2) / 3) rk →
      RealRooted (O3 0 n) (n / 3) rO → RootsStrictInterlace rk rO
  OO_int : 4 ≤ n → ∀ r1 r2,
    RealRooted (O3 0 (n - 1)) ((n - 1) / 3) r1 →
      RealRooted (O3 0 n) (n / 3) r2 → RootsStrictInterlace r1 r2
  qOprev_int : 4 ≤ n → ∀ k, 2 ≤ k → k ≤ n →
    ∀ rk rO1, RealRooted (qtilde3 0 n k) ((n - 2) / 3) rk →
      RealRooted (O3 0 (n - 1)) ((n - 1) / 3) rO1 → RootsStrictInterlace rk rO1

-- Explicit polynomials for `n = 1..5` at `y = 0`
lemma O3_y0_2 : O3 0 2 = C 2 := by
  rw [O3_succ 0 1 le_rfl]; simp [O3_one]
lemma qt3_y0_2_2 : qtilde3 0 2 2 = 1 := by
  rw [qtilde3_succ_two 1 le_rfl]; simp [O3_zero]
lemma O3_y0_3 : O3 0 3 = C 6 + X := by
  rw [O3_succ 0 2 (by omega), Nat.Ico_succ_singleton, Finset.sum_singleton, O3_y0_2]
  unfold q3; rw [qt3_y0_2_2]; norm_num
  rw [← map_mul]; norm_num
lemma qt3_y0_3_2 : qtilde3 0 3 2 = 1 := by
  rw [qtilde3_succ_two 2 (by omega)]; simp [O3_one]
lemma qt3_y0_3_3 : qtilde3 0 3 3 = C 3 := by
  rw [qtilde3_succ 0 2 3 (by omega) (by omega) le_rfl, Nat.Ico_succ_singleton, Finset.sum_singleton,
    qt3_y0_2_2, O3_one]
  norm_num; rw [← map_one C, ← map_add]; norm_num
lemma O3_y0_4 : O3 0 4 = C 24 + C 9 * X := by
  rw [O3_succ 0 3 (by omega), Finset.sum_Ico_succ_top (by omega : 2 ≤ 3),
    Nat.Ico_succ_singleton, Finset.sum_singleton, O3_y0_3]
  unfold q3; rw [qt3_y0_3_2, qt3_y0_3_3]; norm_num
  have h1 : C (4 : ℝ) * (C 6 + X) + (C 2 * X + C 3 * X) =
      (C 4 * C 6) + (C 4 + C 2 + C 3) * X := by ring
  rw [h1, ← map_mul, ← map_add, ← map_add]; norm_num
lemma qt3_y0_4_2 : qtilde3 0 4 2 = C 2 := by
  rw [qtilde3_succ_two 3 (by omega)]; simp [O3_y0_2]
lemma qt3_y0_4_3 : qtilde3 0 4 3 = C 5 := by
  rw [qtilde3_succ 0 3 3 (by omega) (by omega) (by omega), Nat.Ico_succ_singleton,
    Finset.sum_singleton, qt3_y0_3_2, O3_y0_2]
  norm_num; rw [← map_mul, ← map_one C, ← map_add]; norm_num
lemma qt3_y0_4_4 : qtilde3 0 4 4 = C 10 := by
  rw [qtilde3_succ 0 3 4 (by omega) (by omega) le_rfl, Finset.sum_Ico_succ_top (by omega : 2 ≤ 3),
    Nat.Ico_succ_singleton, Finset.sum_singleton, qt3_y0_3_2, qt3_y0_3_3, O3_y0_2]
  norm_num; rw [← map_mul, ← map_one C, ← map_add, ← map_add]; norm_num
lemma O3_y0_5 : O3 0 5 = C 120 + C 71 * X := by
  rw [O3_succ 0 4 (by omega), Finset.sum_Ico_succ_top (by omega : 2 ≤ 4),
    Finset.sum_Ico_succ_top (by omega : 2 ≤ 3), Nat.Ico_succ_singleton, Finset.sum_singleton, O3_y0_4]
  unfold q3; rw [qt3_y0_4_2, qt3_y0_4_3, qt3_y0_4_4]; norm_num
  have h1 : C (5 : ℝ) * (C 24 + C 9 * X) + (C 3 * (C 2 * X) + C 2 * (C 5 * X) + C 10 * X) =
      (C 5 * C 24) + (C 5 * C 9 + C 3 * C 2 + C 2 * C 5 + C 10) * X := by ring
  rw [h1]; simp only [← map_mul, ← map_add]; norm_num
lemma qt3_y0_5_2 : qtilde3 0 5 2 = C 6 + X := by
  rw [qtilde3_succ_two 4 (by omega)]; simp [O3_y0_3]
lemma qt3_y0_5_3 : qtilde3 0 5 3 = C 14 + C 2 * X := by
  rw [qtilde3_succ 0 4 3 (by omega) (by omega) (by omega), Nat.Ico_succ_singleton,
    Finset.sum_singleton, qt3_y0_4_2, O3_y0_3]
  norm_num; have h1 : C (2 : ℝ) * (C 6 + X) + C 2 = (C 2 * C 6 + C 2) + C 2 * X := by ring
  rw [h1, ← map_mul, ← map_add]; norm_num
lemma qt3_y0_5_4 : qtilde3 0 5 4 = C 25 + C 3 * X := by
  rw [qtilde3_succ 0 4 4 (by omega) (by omega) (by omega), Finset.sum_Ico_succ_top (by omega : 2 ≤ 3),
    Nat.Ico_succ_singleton, Finset.sum_singleton, qt3_y0_4_2, qt3_y0_4_3, O3_y0_3]
  norm_num; have h1 : C (3 : ℝ) * (C 6 + X) + (C 2 + C 5) = (C 3 * C 6 + C 2 + C 5) + C 3 * X := by ring
  rw [h1]; simp only [← map_mul, ← map_add]; norm_num
lemma qt3_y0_5_5 : qtilde3 0 5 5 = C 41 + C 4 * X := by
  rw [qtilde3_succ 0 4 5 (by omega) (by omega) le_rfl, Finset.sum_Ico_succ_top (by omega : 2 ≤ 4),
    Finset.sum_Ico_succ_top (by omega : 2 ≤ 3), Nat.Ico_succ_singleton, Finset.sum_singleton,
    qt3_y0_4_2, qt3_y0_4_3, qt3_y0_4_4, O3_y0_3]
  norm_num
  have h1 : C (4 : ℝ) * (C 6 + X) + (C 2 + C 5 + C 10) =
      (C 4 * C 6 + C 2 + C 5 + C 10) + C 4 * X := by ring
  rw [h1]; simp only [← map_mul, ← map_add]; norm_num

lemma hlin_int (a b : ℝ) (hab : a < b) :
    RootsStrictInterlace (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) :=
  Or.inl ⟨rfl, zero_lt_one, fun _ => hab, fun k hk => by omega⟩

lemma P3_y0_1 : P3_y0 1 := by
  refine ⟨⟨fun i => Fin.elim0 i, by simpa [O3_one] using realRooted_const_pos 1 zero_lt_one,
    fun i => Fin.elim0 i⟩, fun _ hk1 hk2 => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

lemma P3_y0_2 : P3_y0 2 := by
  refine ⟨⟨fun i => Fin.elim0 i, by simpa [O3_y0_2] using realRooted_const_pos 2 (by norm_num),
    fun i => Fin.elim0 i⟩, fun k hk1 hk2 => ?_, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩
  rw [show k = 2 by omega]
  exact ⟨fun i => Fin.elim0 i, by simpa [qt3_y0_2_2] using realRooted_const_pos 1 zero_lt_one,
    fun i => Fin.elim0 i⟩

lemma P3_y0_3 : P3_y0 3 := by
  have hO3 : RealRooted (O3 0 3) 1 (fun _ => -6) := by
    simpa [O3_y0_3] using realRooted_linear 6 1 zero_lt_one
  refine ⟨⟨fun _ => -6, hO3, fun _ => by norm_num⟩, fun k hk1 hk2 => ?_, fun h => by omega,
    fun _ k hk1 hk2 rk rO _ _ => Or.inr ⟨rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
    fun h => by omega, fun h => by omega⟩
  have : k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl
  · exact ⟨fun i => Fin.elim0 i, by simpa [qt3_y0_3_2] using realRooted_const_pos 1 zero_lt_one,
      fun i => Fin.elim0 i⟩
  · exact ⟨fun i => Fin.elim0 i, by simpa [qt3_y0_3_3] using realRooted_const_pos 3 (by norm_num),
      fun i => Fin.elim0 i⟩

lemma P3_y0_4 : P3_y0 4 := by
  have hO3 : RealRooted (O3 0 3) 1 (fun _ => -6) := by
    simpa [O3_y0_3] using realRooted_linear 6 1 zero_lt_one
  have hO4 : RealRooted (O3 0 4) 1 (fun _ => -(24 : ℝ) / 9) := by
    simpa [O3_y0_4] using realRooted_linear 24 9 (by norm_num)
  refine ⟨⟨_, hO4, fun _ => by norm_num⟩, fun k hk1 hk2 => ?_, fun h => by omega,
    fun _ k hk1 hk2 rk rO _ _ => Or.inr ⟨rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
    fun _ r1 r2 hr1 hr2 => ?_,
    fun _ k hk1 hk2 rk rO1 _ _ => Or.inr ⟨rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  · have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨fun i => Fin.elim0 i, by simpa [qt3_y0_4_2] using realRooted_const_pos 2 (by norm_num),
        fun i => Fin.elim0 i⟩
    · exact ⟨fun i => Fin.elim0 i, by simpa [qt3_y0_4_3] using realRooted_const_pos 5 (by norm_num),
        fun i => Fin.elim0 i⟩
    · exact ⟨fun i => Fin.elim0 i, by simpa [qt3_y0_4_4] using realRooted_const_pos 10 (by norm_num),
        fun i => Fin.elim0 i⟩
  · rw [hr1.unique_roots hO3, hr2.unique_roots hO4]
    exact hlin_int (-6) (-(24 : ℝ) / 9) (by norm_num)

lemma P3_y0_5 : P3_y0 5 := by
  have hO4 : RealRooted (O3 0 4) 1 (fun _ => -(24 : ℝ) / 9) := by
    simpa [O3_y0_4] using realRooted_linear 24 9 (by norm_num)
  have hO5 : RealRooted (O3 0 5) 1 (fun _ => -(120 : ℝ) / 71) := by
    simpa [O3_y0_5] using realRooted_linear 120 71 (by norm_num)
  have hq2 : RealRooted (qtilde3 0 5 2) 1 (fun _ => -6) := by
    simpa [qt3_y0_5_2] using realRooted_linear 6 1 zero_lt_one
  have hq3 : RealRooted (qtilde3 0 5 3) 1 (fun _ => -(14 : ℝ) / 2) := by
    simpa [qt3_y0_5_3] using realRooted_linear 14 2 (by norm_num)
  have hq4 : RealRooted (qtilde3 0 5 4) 1 (fun _ => -(25 : ℝ) / 3) := by
    simpa [qt3_y0_5_4] using realRooted_linear 25 3 (by norm_num)
  have hq5 : RealRooted (qtilde3 0 5 5) 1 (fun _ => -(41 : ℝ) / 4) := by
    simpa [qt3_y0_5_5] using realRooted_linear 41 4 (by norm_num)
  refine ⟨⟨_, hO5, fun _ => by norm_num⟩, fun k hk1 hk2 => ?_,
    fun _ i j hi2 hij hj5 ri rj hri hrj => ?_,
    fun _ k hk1 hk2 rk rO hrk hrO => ?_,
    fun _ r1 r2 hr1 hr2 => ?_,
    fun _ k hk1 hk2 rk rO1 hrk hrO1 => ?_⟩
  · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨_, hq2, fun _ => by norm_num⟩
    · exact ⟨_, hq3, fun _ => by norm_num⟩
    · exact ⟨_, hq4, fun _ => by norm_num⟩
    · exact ⟨_, hq5, fun _ => by norm_num⟩
  · have : (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨
        (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 5) ∨ (i = 4 ∧ j = 5) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hri.unique_roots hq2, hrj.unique_roots hq3]; exact hlin_int _ _ (by norm_num)
    · rw [hri.unique_roots hq2, hrj.unique_roots hq4]; exact hlin_int _ _ (by norm_num)
    · rw [hri.unique_roots hq2, hrj.unique_roots hq5]; exact hlin_int _ _ (by norm_num)
    · rw [hri.unique_roots hq3, hrj.unique_roots hq4]; exact hlin_int _ _ (by norm_num)
    · rw [hri.unique_roots hq3, hrj.unique_roots hq5]; exact hlin_int _ _ (by norm_num)
    · rw [hri.unique_roots hq4, hrj.unique_roots hq5]; exact hlin_int _ _ (by norm_num)
  · rw [hrO.unique_roots hO5]
    have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [hrk.unique_roots hq2]; exact hlin_int _ _ (by norm_num)
    · rw [hrk.unique_roots hq3]; exact hlin_int _ _ (by norm_num)
    · rw [hrk.unique_roots hq4]; exact hlin_int _ _ (by norm_num)
    · rw [hrk.unique_roots hq5]; exact hlin_int _ _ (by norm_num)
  · rw [hr1.unique_roots hO4, hr2.unique_roots hO5]; exact hlin_int _ _ (by norm_num)
  · rw [hrO1.unique_roots hO4]
    have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [hrk.unique_roots hq2]; exact hlin_int _ _ (by norm_num)
    · rw [hrk.unique_roots hq3]; exact hlin_int _ _ (by norm_num)
    · rw [hrk.unique_roots hq4]; exact hlin_int _ _ (by norm_num)
    · rw [hrk.unique_roots hq5]; exact hlin_int _ _ (by norm_num)

/-! ## Section 4: Main Inductive Step (`n ≥ 5`) and Final Theorem 1 -/

/-- Helper: `W(f, g) = 0` whenever both `f` and `g` have `natDegree = 0`. -/
lemma W_eq_zero_of_natDegree_zero {f g : Polynomial ℝ} (hf : f.natDegree = 0) (hg : g.natDegree = 0) :
    OrderedBigBlockJ2.W f g = 0 := by
  rw [eq_C_of_natDegree_eq_zero hf, eq_C_of_natDegree_eq_zero hg]
  unfold OrderedBigBlockJ2.W; simp

/-- Main Inductive Step for `j = 3, y = 0`:
    assuming `P3_y0 (n - 2)`, `P3_y0 (n - 1)`, and `P3_y0 n` for `n ≥ 5`, prove `P3_y0 (n + 1)`. -/
lemma P3_y0_step (n : ℕ) (hn : 5 ≤ n)
    (hprev2 : P3_y0 (n - 2)) (hprev : P3_y0 (n - 1)) (hcur : P3_y0 n) :
    P3_y0 (n + 1) := by
  have hpos_n := posCoeffs_O3_y0 n (by omega)
  have hpos_n1 := posCoeffs_O3_y0 (n + 1) (by omega)
  rcases hcur.O_rr with ⟨rO_n, hO_n_rr, hO_n_neg⟩
  rcases hprev.O_rr with ⟨rO_prev, hO_prev_rr, hO_prev_neg⟩
  rcases hprev2.O_rr with ⟨rO_prev2, hO_prev2_rr, hO_prev2_neg⟩
  have hO_prev_rr' : RealRooted (O3 0 (n - 1)) ((n - 1) / 3) rO_prev := hO_prev_rr
  have hnm : n - 1 - 1 = n - 2 := by omega
  have hO_prev2_rr' : RealRooted (O3 0 (n - 1 - 1)) ((n - 1 - 1) / 3)
      (fun i => rO_prev2 (i.cast (by omega))) := by
    have hOeq : O3 0 (n - 1 - 1) = O3 0 (n - 2) := by rw [hnm]
    rw [hOeq]; exact realRooted_cast_deg hO_prev2_rr (by omega)
  have hint_O21 : RootsStrictInterlace rO_prev2 rO_prev := by
    have h := hprev.OO_int (by omega) _ rO_prev hO_prev2_rr' hO_prev_rr
    simpa using rsi_cast_left h (by omega : (n - 1 - 1) / 3 = (n - 2) / 3)
  have hint_O10 : RootsStrictInterlace rO_prev rO_n :=
    hcur.OO_int (by omega) rO_prev rO_n hO_prev_rr hO_n_rr
  -- Step A: `W(q̃_{n+1, k}, q̃_{n+1, k+1}) > 0` on `ℝ` for every `2 ≤ k ≤ n` (Lemma 2.1)
  have hW_stepA : ∀ k, 2 ≤ k → k ≤ n →
      ∀ t : ℝ, 0 < (OrderedBigBlockJ2.W (qtilde3 0 (n + 1) k) (qtilde3 0 (n + 1) (k + 1))).eval t := by
    intro k hk2 hkn t
    rw [← W_eq]
    have hW_O21 : 0 < (OrderedBigBlockJ2.W (O3 0 (n - 1)) (O3 0 (n - 2))).eval t :=
      lemma_1_1_necessity hO_prev2_rr hO_prev_rr hint_O21 t
    by_cases hk2' : k = 2
    · subst hk2'
      rw [lemma_2_1_k2 0 n (by omega), W_eq]; exact hW_O21
    · by_cases hk3' : k = 3
      · subst hk3'
        rw [lemma_2_1_k3 0 n (by omega)]
        simp only [eval_add, eval_mul, eval_C, W_eq]
        rcases hprev.q_rr 2 le_rfl (by omega) with ⟨rq2, hrq2, _⟩
        have h1 : 0 < (OrderedBigBlockJ2.W (O3 0 (n - 2)) (qtilde3 0 (n - 1) 2)).eval t := by
          have hint := hprev.qOprev_int (by omega) 2 le_rfl (by omega) rq2 _ hrq2 hO_prev2_rr'
          have h := lemma_1_1_necessity hrq2 hO_prev2_rr' hint t
          simpa [show n - 1 - 1 = n - 2 by omega] using h
        have h2 : 0 < (OrderedBigBlockJ2.W (O3 0 (n - 1)) (qtilde3 0 (n - 1) 2)).eval t :=
          lemma_1_1_necessity hrq2 hO_prev_rr
            (hprev.qO_int (by omega) 2 le_rfl (by omega) rq2 rO_prev hrq2 hO_prev_rr) t
        linarith
      · -- General `4 ≤ k ≤ n`
        rw [lemma_2_1_general 0 n k (by omega) (by omega) hkn]
        simp only [eval_add, eval_mul, eval_C, eval_sum_eq, W_eq]
        have hT1 : 0 ≤ ∑ i ∈ Ico 3 (k - 1),
            (OrderedBigBlockJ2.W (qtilde3 0 n i) (qtilde3 0 n k)).eval t := by
          apply Finset.sum_nonneg; intro i hi
          have hi3 : 3 ≤ i := (Finset.mem_Ico.mp hi).1
          have hik : i < k := by have := (Finset.mem_Ico.mp hi).2; omega
          rcases hcur.q_rr i (by omega) (by omega) with ⟨ri, hri, _⟩
          rcases hcur.q_rr k (by omega) hkn with ⟨rk, hrk, _⟩
          exact (lemma_1_1_necessity hrk hri (hcur.q_int hn i k (by omega) hik hkn ri rk hri hrk) t).le
        have hT2 : 0 ≤ ∑ a ∈ Ico 2 (k - 1),
            (OrderedBigBlockJ2.W (qtilde3 0 (n - 1) a) (qtilde3 0 (n - 1) (k - 1))).eval t := by
          apply Finset.sum_nonneg; intro a ha
          have ha2 : 2 ≤ a := (Finset.mem_Ico.mp ha).1
          have hak : a < k - 1 := (Finset.mem_Ico.mp ha).2
          by_cases hn5 : n = 5
          · subst hn5
            have hpa := (posCoeffs_O3_y0 4 (by omega)).2 a ha2 (by omega)
            have hpk := (posCoeffs_O3_y0 4 (by omega)).2 (k - 1) (by omega) (by omega)
            rw [W_eq_zero_of_natDegree_zero hpa.deg hpk.deg]; simp
          · rcases hprev.q_rr a ha2 (by omega) with ⟨ra, hra, _⟩
            rcases hprev.q_rr (k - 1) (by omega) (by omega) with ⟨rk1, hrk1, _⟩
            exact (lemma_1_1_necessity hrk1 hra
              (hprev.q_int (by omega) a (k - 1) ha2 hak (by omega) ra rk1 hra hrk1) t).le
        have hT3 : 0 ≤ ((k - 1 : ℕ) : ℝ) *
            (OrderedBigBlockJ2.W (O3 0 (n - 2)) (qtilde3 0 (n - 1) (k - 1))).eval t := by
          apply mul_nonneg (by positivity)
          rcases hprev.q_rr (k - 1) (by omega) (by omega) with ⟨rk1, hrk1, _⟩
          have hint := hprev.qOprev_int (by omega) (k - 1) (by omega) (by omega) rk1 _ hrk1 hO_prev2_rr'
          have h := lemma_1_1_necessity hrk1 hO_prev2_rr' hint t
          exact le_of_lt (by simpa [hnm] using h)
        have hT4 : 0 ≤ ∑ a ∈ Ico 2 k,
            (C (a : ℝ) * OrderedBigBlockJ2.W (O3 0 (n - 1)) (qtilde3 0 (n - 1) a)).eval t := by
          apply Finset.sum_nonneg; intro a ha
          have ha2 : 2 ≤ a := (Finset.mem_Ico.mp ha).1
          have han : a ≤ n - 1 := by have := (Finset.mem_Ico.mp ha).2; omega
          rw [eval_mul, eval_C]
          apply mul_nonneg (by positivity)
          rcases hprev.q_rr a ha2 han with ⟨ra, hra, _⟩
          exact (lemma_1_1_necessity hra hO_prev_rr
            (hprev.qO_int (by omega) a ha2 han ra rO_prev hra hO_prev_rr) t).le
        have hT5 : 0 < ((k : ℝ) * ((k : ℝ) - 1) / 2) *
            (OrderedBigBlockJ2.W (O3 0 (n - 1)) (O3 0 (n - 2))).eval t := by
          apply mul_pos _ hW_O21
          have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
          nlinarith
        simp only [eval_mul, eval_C] at hT4
        linarith
  -- Inner induction on `k ∈ [2, n + 1]`: every `qtilde3 0 (n + 1) k` is real-rooted with negative
  -- roots, and adjacent `qtilde3 0 (n + 1) (k + 1) ≺_str qtilde3 0 (n + 1) k`!
  have hStepA_rr : ∀ k, 2 ≤ k → k ≤ n + 1 →
      ∃ rq : Fin ((n - 1) / 3) → ℝ, RealRooted (qtilde3 0 (n + 1) k) ((n - 1) / 3) rq ∧
        (∀ i, rq i < 0) := by
    intro k hk2 hkn1
    induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk'1 : k' = 1
      · subst hk'1
        refine ⟨rO_prev, ?_, hO_prev_neg⟩
        rwa [qtilde3_succ_two n (by omega)]
      · rcases ih (by omega) (by omega) with ⟨rq_prev, hq_prev_rr, _⟩
        have hpos_next := hpos_n1.2 (k' + 1) (by omega) hkn1
        rw [show n + 1 - 2 = n - 1 by omega] at hpos_next
        have hW := hW_stepA k' (by omega) (by omega)
        rcases lemma_1_2_left_sufficiency hq_prev_rr hpos_next.lc_pos
            (Or.inl ⟨hpos_next.deg.symm, by rw [hpos_next.deg]; omega⟩)
            (fun i => hW (rq_prev i)) with ⟨rq_raw, hrq_raw, _⟩
        have hrq_rr := realRooted_cast_deg hrq_raw hpos_next.deg
        exact ⟨_, hrq_rr, fun i => hpos_next.root_neg (hrq_rr.eval_root i)⟩
  -- Adjacent strict interlacing `qtilde3 0 (n + 1) (k + 1) ≺_str qtilde3 0 (n + 1) k`
  have hStepA_adj : ∀ k, 2 ≤ k → k ≤ n →
      ∀ rk rk1, RealRooted (qtilde3 0 (n + 1) k) ((n - 1) / 3) rk →
        RealRooted (qtilde3 0 (n + 1) (k + 1)) ((n - 1) / 3) rk1 →
        RootsStrictInterlace rk1 rk := by
    intro k hk2 hkn rk rk1 hrk hrk1
    have hpos_next := hpos_n1.2 (k + 1) (by omega) (by omega)
    rw [show n + 1 - 2 = n - 1 by omega] at hpos_next
    rcases lemma_1_2_left_sufficiency hrk hpos_next.lc_pos
        (Or.inl ⟨hpos_next.deg.symm, by rw [hpos_next.deg]; omega⟩)
        (fun i => hW_stepA k hk2 hkn (rk i)) with ⟨rk1_raw, hrk1_raw, hint⟩
    have heq := (realRooted_cast_deg hrk1_raw hpos_next.deg).unique_roots hrk1
    rw [← heq]
    exact rsi_cast_left hint hpos_next.deg
  -- Rootwise monotonicity across all `2 ≤ a ≤ b ≤ n + 1`: `rb i ≤ ra i` (strict for `a < b`)
  have hStepA_le : ∀ a b, 2 ≤ a → a ≤ b → b ≤ n + 1 →
      ∀ ra rb, RealRooted (qtilde3 0 (n + 1) a) ((n - 1) / 3) ra →
        RealRooted (qtilde3 0 (n + 1) b) ((n - 1) / 3) rb →
        (∀ i, rb i ≤ ra i) ∧ (a < b → ∀ i, rb i < ra i) := by
    intro a b ha2 hab hbn1
    induction b with
    | zero => omega
    | succ b' ih =>
      intro ra rb hra hrb
      by_cases hab' : a = b' + 1
      · subst hab'
        rw [hrb.unique_roots hra]
        exact ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
      · rcases hStepA_rr b' (by omega) (by omega) with ⟨rb', hrb', _⟩
        have hprev_le := ih (by omega) (by omega) ra rb' hra hrb'
        have hadj := hStepA_adj b' (by omega) (by omega) rb' rb hrb' hrb
        have hlt_step : ∀ i, rb i < rb' i := by
          rcases hadj with ⟨_, _, h1, _⟩ | ⟨heq, _, _⟩
          · intro i; exact h1 i
          · omega
        exact ⟨fun i => le_of_lt (lt_of_lt_of_le (hlt_step i) (hprev_le.1 i)),
          fun _ i => lt_of_lt_of_le (hlt_step i) (hprev_le.1 i)⟩
  -- Step B: Real-rootedness of `O3 0 (n + 1)` and `O3 0 (n - 1) ≺_str O3 0 (n + 1)` (Lemma 2.2)
  have hW_stepB : ∀ t : ℝ, 0 < (OrderedBigBlockJ2.W (O3 0 (n + 1)) (O3 0 (n - 1))).eval t := by
    intro t
    rw [← W_eq, lemma_2_2_stepB 0 n (by omega)]
    simp only [eval_add, eval_mul, eval_C, eval_sum_eq, W_eq]
    have h1 : 0 < ((n + 1 : ℕ) : ℝ) * (OrderedBigBlockJ2.W (O3 0 n) (O3 0 (n - 1))).eval t :=
      mul_pos (by positivity) (lemma_1_1_necessity hO_prev_rr hO_n_rr hint_O10 t)
    have h2 : 0 ≤ ∑ i ∈ Ico 2 (n + 1),
        (C ((n + 1 - i : ℕ) : ℝ) * OrderedBigBlockJ2.W (q3 0 n i) (O3 0 (n - 1))).eval t := by
      apply Finset.sum_nonneg; intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hin : i ≤ n := by have := (Finset.mem_Ico.mp hi).2; omega
      rw [eval_mul, eval_C]
      apply mul_nonneg (by positivity)
      rcases hcur.q_rr i hi2 hin with ⟨ri, hri, hri_neg⟩
      have hint_i := hcur.qOprev_int (by omega) i hi2 hin ri rO_prev hri hO_prev_rr
      have hshift := (lemma_1_3_shift_iff hri_neg hO_prev_neg (by omega)).mp hint_i
      exact (lemma_1_1_necessity hO_prev_rr (realRooted_X_mul hri hri_neg) hshift t).le
    simp only [eval_mul, eval_C] at h2
    linarith
  have hpos_On1 := hpos_n1.1
  have hdeg_B : ((O3 0 (n + 1)).natDegree = (n - 1) / 3 ∧ 0 < (n - 1) / 3) ∨
      (O3 0 (n + 1)).natDegree = (n - 1) / 3 + 1 := by
    rw [hpos_On1.deg]; omega
  rcases lemma_1_1_sufficiency hO_prev_rr hpos_On1.lc_pos hdeg_B
      (fun i => hW_stepB (rO_prev i)) with ⟨rO_raw, hrO_raw, hint_q2_O_raw⟩
  have hO_n1_rr := realRooted_cast_deg hrO_raw hpos_On1.deg
  set rO_n1 : Fin ((n + 1) / 3) → ℝ := fun i => rO_raw (i.cast hpos_On1.deg.symm)
  have hO_n1_neg : ∀ i, rO_n1 i < 0 := fun i => hpos_On1.root_neg (hO_n1_rr.eval_root i)
  have hint_q2_O : RootsStrictInterlace rO_prev rO_n1 := rsi_cast_right hint_q2_O_raw hpos_On1.deg
  -- Step C: `W(q_{n+1, n+1}, O_{n+1}) > 0` on `ℝ` via our all-`n` closed-form Lemma 2.3!
  have hW_stepC : ∀ t : ℝ, 0 < (OrderedBigBlockJ2.W (q3 0 (n + 1) (n + 1)) (O3 0 (n + 1))).eval t := by
    intro t
    have hdiff := congrArg (eval t) (lemma_2_3_stepC 0 n (by omega))
    simp only [W_eq, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_sum_eq,
      mul_zero, zero_mul, zero_div, zero_add, add_zero, Finset.sum_const_zero] at hdiff
    -- First: `∑_{k=2}^n (k - 1) W(q_{n, k}, O_n) > 0` (strictly positive since `k = 2` is present!)
    have hsub_pos : 0 < ∑ k ∈ Ico 2 (n + 1),
        ((k - 1 : ℕ) : ℝ) * (OrderedBigBlockJ2.W (q3 0 n k) (O3 0 n)).eval t := by
      apply Finset.sum_pos
      · intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; omega
        apply mul_pos (by exact_mod_cast (by omega : 0 < k - 1))
        rcases hcur.q_rr k hk2 hkn with ⟨rk, hrk, hrk_neg⟩
        have hint_k := hcur.qO_int (by omega) k hk2 hkn rk rO_n hrk hO_n_rr
        have hshift := (lemma_1_3_shift_iff hrk_neg hO_n_neg (by omega)).mp hint_k
        exact lemma_1_1_necessity hO_n_rr (realRooted_X_mul hrk hrk_neg) hshift t
      · exact ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    -- All remaining 5 surviving terms of Lemma 2.3 (at `y = 0`) are `≥ 0`!
    have hC1 : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 1) * 2 / 2 * (O3 0 (n - 1)).eval t ^ 2 := by positivity
    have hC3 : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1) / 6 *
        (OrderedBigBlockJ2.W (X * O3 0 (n - 1)) (X * O3 0 (n - 2))).eval t := by
      apply mul_nonneg
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h2 : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) + 1) := by nlinarith
        nlinarith [sq_nonneg (n : ℝ)]
      · rw [W_X_mul_X_mul, eval_mul, eval_pow, eval_X]
        exact mul_nonneg (sq_nonneg t) (lemma_1_1_necessity hO_prev2_rr hO_prev_rr hint_O21 t).le
    have hC4 : 0 ≤ ∑ a ∈ Ico 2 n,
        (n : ℝ) * ((n : ℝ) - a) * (3 * (n : ℝ) + 3 - a) / 2 *
          (OrderedBigBlockJ2.W (X * O3 0 (n - 1)) (q3 0 (n - 1) a)).eval t := by
      apply Finset.sum_nonneg; intro a ha
      have ha2 : 2 ≤ a := (Finset.mem_Ico.mp ha).1
      have han : a ≤ n - 1 := by have := (Finset.mem_Ico.mp ha).2; omega
      apply mul_nonneg
      · have h1 : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a ≤ n)
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h2 : 0 ≤ ((n : ℝ) - a) * (3 * (n : ℝ) + 3 - a) := by nlinarith
        nlinarith
      · unfold q3; rw [W_X_mul_X_mul, eval_mul, eval_pow, eval_X]
        rcases hprev.q_rr a ha2 han with ⟨ra, hra, _⟩
        exact mul_nonneg (sq_nonneg t)
          (lemma_1_1_necessity hra hO_prev_rr (hprev.qO_int (by omega) a ha2 han ra rO_prev hra hO_prev_rr) t).le
    have hC5 : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) + 8) / 12 *
        (OrderedBigBlockJ2.W (X * O3 0 (n - 2)) (O3 0 (n - 1))).eval t := by
      apply mul_nonneg
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h2 : 0 ≤ ((n : ℝ) - 1) * (2 * (n : ℝ) + 8) := by nlinarith
        nlinarith
      · have hshift := (lemma_1_3_shift_iff hO_prev2_neg hO_prev_neg (by omega)).mp hint_O21
        exact (lemma_1_1_necessity hO_prev_rr (realRooted_X_mul hO_prev2_rr hO_prev2_neg) hshift t).le
    have hC7 : 0 ≤ ∑ a ∈ Ico 2 n,
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - a) * ((n : ℝ) + 3 - a) / 4 *
          (OrderedBigBlockJ2.W (X * O3 0 (n - 2)) (q3 0 (n - 1) a)).eval t := by
      apply Finset.sum_nonneg; intro a ha
      have ha2 : 2 ≤ a := (Finset.mem_Ico.mp ha).1
      have han : a ≤ n - 1 := by have := (Finset.mem_Ico.mp ha).2; omega
      apply mul_nonneg
      · have h1 : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a ≤ n)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h2 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
        have h3 : 0 ≤ ((n : ℝ) - a) * ((n : ℝ) + 3 - a) := by nlinarith
        nlinarith
      · unfold q3; rw [W_X_mul_X_mul, eval_mul, eval_pow, eval_X]
        rcases hprev.q_rr a ha2 han with ⟨ra, hra, _⟩
        have hint := hprev.qOprev_int (by omega) a ha2 han ra _ hra hO_prev2_rr'
        have h := lemma_1_1_necessity hra hO_prev2_rr' hint t
        exact mul_nonneg (sq_nonneg t) (le_of_lt (by simpa [hnm] using h))
    have hC8 : 0 ≤ ∑ a ∈ Ico 2 n,
        (n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 *
          (OrderedBigBlockJ2.W (q3 0 (n - 1) a) (O3 0 (n - 1))).eval t := by
      apply Finset.sum_nonneg; intro a ha
      have ha2 : 2 ≤ a := (Finset.mem_Ico.mp ha).1
      have han : a ≤ n - 1 := by have := (Finset.mem_Ico.mp ha).2; omega
      apply mul_nonneg
      · have h1 : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a ≤ n)
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h2 : 0 ≤ ((n : ℝ) - a) * ((n : ℝ) - a + 3) := by nlinarith
        nlinarith
      · rcases hprev.q_rr a ha2 han with ⟨ra, hra, hra_neg⟩
        have hint := hprev.qO_int (by omega) a ha2 han ra rO_prev hra hO_prev_rr
        have hshift := (lemma_1_3_shift_iff hra_neg hO_prev_neg (by omega)).mp hint
        exact (lemma_1_1_necessity hO_prev_rr (realRooted_X_mul hra hra_neg) hshift t).le
    linarith
  -- Deduce `qtilde3 0 (n + 1) (n + 1) ≺_str O3 0 (n + 1)` via Lemma 1.1(2) + Lemma 1.3!
  rcases hStepA_rr (n + 1) (by omega) le_rfl with ⟨rq_top, hq_top_rr, hq_top_neg⟩
  have hint_top_O : RootsStrictInterlace rq_top rO_n1 := by
    have hq3_top_rr := realRooted_X_mul hq_top_rr hq_top_neg
    have hdeg_q3 : (X * qtilde3 0 (n + 1) (n + 1)).natDegree = (n - 1) / 3 + 1 := hq3_top_rr.natDegree_eq
    have hdeg_rel : ((X * qtilde3 0 (n + 1) (n + 1)).natDegree = (n + 1) / 3 ∧ 0 < (n + 1) / 3) ∨
        (X * qtilde3 0 (n + 1) (n + 1)).natDegree = (n + 1) / 3 + 1 := by
      rw [hdeg_q3]; omega
    rcases lemma_1_1_sufficiency hO_n1_rr hq3_top_rr.lc_pos hdeg_rel
        (fun i => hW_stepC (rO_n1 i)) with ⟨rq3_raw, hrq3_raw, hint_O_q3⟩
    have heq_q3 := (realRooted_cast_deg hrq3_raw hdeg_q3).unique_roots hq3_top_rr
    have hint_O_q3' : RootsStrictInterlace rO_n1
        (fun i : Fin ((n - 1) / 3 + 1) => if hi : i.val < (n - 1) / 3 then rq_top ⟨i.val, hi⟩ else 0) := by
      rw [← heq_q3]
      exact rsi_cast_right hint_O_q3 hdeg_q3
    exact (lemma_1_3_shift_iff hq_top_neg hO_n1_neg (by omega)).mpr hint_O_q3'
  -- Sandwich: `qtilde3 0 (n + 1) k ≺_str O3 0 (n + 1)` for ALL `2 ≤ k ≤ n + 1`!
  have hqO_all : ∀ k, 2 ≤ k → k ≤ n + 1 →
      ∀ rk, RealRooted (qtilde3 0 (n + 1) k) ((n - 1) / 3) rk →
        RootsStrictInterlace rk rO_n1 := by
    intro k hk2 hkn1 rk hrk
    have h1 := (hStepA_le k (n + 1) hk2 hkn1 le_rfl rk rq_top hrk hq_top_rr).1
    have hq2_rr : RealRooted (qtilde3 0 (n + 1) 2) ((n - 1) / 3) rO_prev := by
      rwa [qtilde3_succ_two n (by omega)]
    have h2 := (hStepA_le 2 k le_rfl hk2 hkn1 rO_prev rk hq2_rr hrk).1
    exact lemma_1_4_sandwich h1 h2 hint_top_O hint_q2_O
  -- Step D (`y = 0`): `O3 0 n ≺_str O3 0 (n + 1)` in one line via `theorem_1_stepD_y0`!
  have hOO_next : RootsStrictInterlace rO_n rO_n1 := by
    have hW_D : ∀ t : ℝ, 0 < (OrderedBigBlockJ2.W (O3 0 (n + 1)) (O3 0 n)).eval t := by
      intro t
      rw [← W_eq, theorem_1_stepD_y0 n (by omega), eval_sum_eq]
      apply Finset.sum_pos
      · intro i hi
        have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
        have hin : i ≤ n := by have := (Finset.mem_Ico.mp hi).2; omega
        rw [eval_mul, eval_C, W_eq]
        apply mul_pos (by exact_mod_cast (by omega : 0 < n + 1 - i))
        rcases hcur.q_rr i hi2 hin with ⟨ri, hri, hri_neg⟩
        have hint_i := hcur.qO_int (by omega) i hi2 hin ri rO_n hri hO_n_rr
        have hshift := (lemma_1_3_shift_iff hri_neg hO_n_neg (by omega)).mp hint_i
        exact lemma_1_1_necessity hO_n_rr (realRooted_X_mul hri hri_neg) hshift t
      · exact ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hdeg_D : ((O3 0 (n + 1)).natDegree = n / 3 ∧ 0 < n / 3) ∨
        (O3 0 (n + 1)).natDegree = n / 3 + 1 := by
      rw [hpos_On1.deg]; omega
    rcases lemma_1_1_sufficiency hO_n_rr hpos_On1.lc_pos hdeg_D
        (fun i => hW_D (rO_n i)) with ⟨rO_D, hrO_D, hint_D⟩
    have heq := (realRooted_cast_deg hrO_D hpos_On1.deg).unique_roots hO_n1_rr
    rw [← heq]
    exact rsi_cast_right hint_D hpos_On1.deg
  -- Assemble `P3_y0 (n + 1)`!
  refine ⟨⟨rO_n1, hO_n1_rr, hO_n1_neg⟩, fun k hk2 hkn1 => ?_,
    fun _ i j hi2 hij hjn1 ri rj hri hrj => ?_,
    fun _ k hk2 hkn1 rk rO hrk hrO => ?_,
    fun _ r1 r2 hr1 hr2 => ?_,
    fun _ k hk2 hkn1 rk rO1 hrk hrO1 => ?_⟩
  · rcases hStepA_rr k hk2 hkn1 with ⟨rq, hrq, hrq_neg⟩
    rw [show n + 1 - 2 = n - 1 by omega]
    exact ⟨rq, hrq, hrq_neg⟩
  · -- Non-adjacent `qtilde3 0 (n + 1) j ≺_str qtilde3 0 (n + 1) i` via common interlacer `O3 0 (n + 1)`!
    have hri' : RealRooted (qtilde3 0 (n + 1) i) ((n - 1) / 3) (fun x => ri (x.cast (by omega))) :=
      realRooted_cast_deg hri (by omega)
    have hrj' : RealRooted (qtilde3 0 (n + 1) j) ((n - 1) / 3) (fun x => rj (x.cast (by omega))) :=
      realRooted_cast_deg hrj (by omega)
    have hlt := (hStepA_le i j hi2 hij.le hjn1 _ _ hri' hrj').2 hij
    have hint_ij := common_interlacer_same_deg (by omega : 0 < (n - 1) / 3) hlt
      (hqO_all j (by omega) hjn1 _ hrj') (hqO_all i hi2 (by omega) _ hri')
    exact rsi_cast_right (rsi_cast_left hint_ij (by omega)) (by omega)
  · rw [hrO.unique_roots hO_n1_rr]
    have hrk' := realRooted_cast_deg hrk (show (n + 1 - 2) / 3 = (n - 1) / 3 by omega)
    exact rsi_cast_left (hqO_all k hk2 hkn1 _ hrk') (by omega)
  · simp only [Nat.add_sub_cancel] at hr1
    rw [hr1.unique_roots hO_n_rr, hr2.unique_roots hO_n1_rr]
    exact hOO_next
  · -- `qtilde3 0 (n + 1) k ≺_str O3 0 n` via `common_interlacer_mid`!
    simp only [Nat.add_sub_cancel] at hrO1
    rw [hrO1.unique_roots hO_n_rr]
    have hrk' := realRooted_cast_deg hrk (show (n + 1 - 2) / 3 = (n - 1) / 3 by omega)
    have hq2_rr : RealRooted (qtilde3 0 (n + 1) 2) ((n - 1) / 3) rO_prev := by
      rwa [qtilde3_succ_two n (by omega)]
    have hle := (hStepA_le 2 k le_rfl hk2 hkn1 rO_prev _ hq2_rr hrk').1
    have hmid := common_interlacer_mid (by omega : 0 < (n - 1) / 3)
      (by omega : n / 3 = (n - 1) / 3 ∨ n / 3 = (n - 1) / 3 + 1)
      (by omega : (n + 1) / 3 = n / 3 ∨ (n + 1) / 3 = n / 3 + 1)
      (by omega : (n + 1) / 3 = (n - 1) / 3 ∨ (n + 1) / 3 = (n - 1) / 3 + 1)
      hle (hqO_all k hk2 hkn1 _ hrk') hOO_next hint_O10
    exact rsi_cast_left hmid (by omega)

/-- Full induction: `P3_y0 n` holds for all `n ≥ 1`. -/
theorem P3_y0_all : ∀ n ≥ 1, P3_y0 n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | m
    · omega
    · exact P3_y0_1
    · exact P3_y0_2
    · exact P3_y0_3
    · exact P3_y0_4
    · exact P3_y0_5
    · exact P3_y0_step (m + 5) (by omega)
        (ih (m + 3) (by omega) (by omega))
        (ih (m + 4) (by omega) (by omega))
        (ih (m + 5) (by omega) (by omega))

/-- **Theorem 1 (`j = 3, y = 0` — Ordered Set Partitions with No 2-Blocks):**
    1. For every `n ≥ 1`, `O^{(0)}_{n, 3}(t)` has degree `⌊n / 3⌋`, positive coefficients,
       and all roots real, simple, and strictly negative.
    2. For every `n ≥ 3`, `O^{(0)}_{n, 3}(t) ≺_str O^{(0)}_{n+1, 3}(t)`. -/
theorem alexandersson_j3_y0_full :
    (∀ n ≥ 1, PosCoeffs (O3 0 n) (n / 3) ∧
      ∃ rO : Fin (n / 3) → ℝ, RealRooted (O3 0 n) (n / 3) rO ∧ ∀ i, rO i < 0) ∧
    (∀ n ≥ 3, ∀ r1 r2, RealRooted (O3 0 n) (n / 3) r1 →
      RealRooted (O3 0 (n + 1)) ((n + 1) / 3) r2 → RootsStrictInterlace r1 r2) := by
  refine ⟨fun n hn => ⟨(posCoeffs_O3_y0 n hn).1, (P3_y0_all n hn).O_rr⟩,
    fun n hn r1 r2 hr1 hr2 => ?_⟩
  have hP := P3_y0_all (n + 1) (by omega)
  exact hP.OO_int (by omega) r1 r2 (by simpa using hr1) hr2

end OrderedBigBlockJ3Y0Full
