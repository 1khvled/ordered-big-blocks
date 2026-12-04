/-
  OrderedBigBlocks/MainJ2.lean

  Complete formalization of Section 4 of `docs/proof_j2_full.md`:
  Strong induction proving Per Alexandersson's Ordered Big-Block Conjecture
  for `j = 2` (all `n ≥ 1`):
    1. `O_n(t)` has degree `⌊n/2⌋`, positive coefficients, and all roots real,
       simple, and strictly negative.
    2. `O_n(t) <_{str} O_{n+1}(t)` (strict Obreschkoff interlacing) for all `n ≥ 2`.

  Zero `sorry`s, zero custom axioms.
-/
import OrderedBigBlocks.WronskianIdentity

namespace OrderedBigBlocks.J2

open OrderedBigBlocks.RealPoly

section MainJ2

variable {R : Type} [RealField R]

/-! ### Helper: Uniqueness of simple root lists & pointwise-equal polynomial transport -/

theorem hasSimpleRoots_congr {p q rs : List R} (hp : HasSimpleRoots p rs)
    (hlen : q.length = p.length) (heq : ∀ x : R, evalPoly p x = evalPoly q x) :
    HasSimpleRoots q rs := by
  have htop_eq : q[rs.length]'(by have := hp.len; omega) = p[rs.length]'(by have := hp.len; omega) := by
    apply poly_top_coeff_of_prodLinear rs (p[rs.length]'(by have := hp.len; omega)) q (by have := hp.len; omega)
    intro x; rw [← heq x]; exact hp.factor x
  exact ⟨by have := hp.len; omega, by rw [htop_eq]; exact hp.top_pos, hp.inc, fun r hr => by rw [← heq r]; exact hp.roots r hr⟩

theorem strictInterlaces_congr_left {f1 f2 αs g βs : List R} (h : StrictInterlaces f1 αs g βs)
    (hlen : f2.length = f1.length) (heq : ∀ x : R, evalPoly f1 x = evalPoly f2 x) :
    StrictInterlaces f2 αs g βs :=
  ⟨hasSimpleRoots_congr h.1 hlen heq, h.2.1, h.2.2⟩

theorem strictInterlaces_congr_right {f αs g1 g2 βs : List R} (h : StrictInterlaces f αs g1 βs)
    (hlen : g2.length = g1.length) (heq : ∀ x : R, evalPoly g1 x = evalPoly g2 x) :
    StrictInterlaces f αs g2 βs :=
  ⟨h.1, hasSimpleRoots_congr h.2.1 hlen heq, h.2.2⟩

theorem hasSimpleRoots_unique {p r1 r2 : List R} (h1 : HasSimpleRoots p r1) (h2 : HasSimpleRoots p r2) :
    r1 = r2 := by
  have hmem : ∀ (a b : List R), HasSimpleRoots p a → HasSimpleRoots p b → ∀ x ∈ a, x ∈ b := by
    intro a b ha hb x hx
    by_cases hm : x ∈ b
    · exact hm
    · exfalso
      have h0 : evalPoly p x = 0 := ha.roots x hx
      rw [hb.factor x] at h0
      have hprod_ne : prodLinear b x ≠ 0 := by
        clear ha hb h0 hx
        induction b with
        | nil => exact RealField.zero_ne_one.symm
        | cons u us ih =>
          have hxu : x ≠ u := fun h => hm (h ▸ List.Mem.head _)
          have hsub : x - u ≠ 0 := by
            intro h; have h1 := congrArg (fun z => z + u) h
            rw [sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r, RealField.zero_add] at h1
            exact hxu h1
          have hr := ih (fun h => hm (List.Mem.tail _ h))
          change (x - u) * prodLinear us x ≠ 0
          intro hmul; have h1 := congrArg (fun z => RealField.inv (x - u) * z) hmul
          rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv (x - u)) (x - u),
              RealField.mul_inv_cancel _ hsub, RealField.one_mul, mul_zero_r] at h1
          exact hr h1
      have hlc_ne := ne_zero_of_pos hb.top_pos
      have h1 := congrArg (fun z => RealField.inv (p[b.length]'(by have := hb.len; omega)) * z) h0
      rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv _) _,
          RealField.mul_inv_cancel _ hlc_ne, RealField.one_mul, mul_zero_r] at h1
      exact hprod_ne h1
  have hm1 := hmem r1 r2 h1 h2
  have hm2 := hmem r2 r1 h2 h1
  suffices hsort : ∀ (l1 l2 : List R), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
      (∀ x ∈ l1, x ∈ l2) → (∀ x ∈ l2, x ∈ l1) → l1 = l2 from hsort r1 r2 h1.inc h2.inc hm1 hm2
  intro l1; induction l1 with
  | nil => intro l2 _ _ _ h21; cases l2 with | nil => rfl | cons b _ => exfalso; exact List.not_mem_nil (h21 b (List.Mem.head _))
  | cons a as iha =>
    intro l2 hi1 hi2 h12 h21
    cases l2 with
    | nil => exfalso; exact List.not_mem_nil (h12 a (List.Mem.head _))
    | cons b bs =>
      have ha_lt := (List.pairwise_cons.mp hi1).1
      have hb_lt := (List.pairwise_cons.mp hi2).1
      have hab : a = b := by
        rcases List.mem_cons.mp (h12 a (List.Mem.head _)) with h | ha_bs
        · exact h
        · rcases List.mem_cons.mp (h21 b (List.Mem.head _)) with h | hb_as
          · exact h.symm
          · exact False.elim (RealField.lt_irrefl a (RealField.lt_trans a b a (ha_lt b hb_as) (hb_lt a ha_bs)))
      subst hab; congr 1
      apply iha bs (List.pairwise_cons.mp hi1).2 (List.pairwise_cons.mp hi2).2
      · intro x hx; rcases List.mem_cons.mp (h12 x (List.Mem.tail _ hx)) with rfl | hx'
        · exact False.elim (RealField.lt_irrefl x (ha_lt x hx))
        · exact hx'
      · intro x hx; rcases List.mem_cons.mp (h21 x (List.Mem.tail _ hx)) with rfl | hx'
        · exact False.elim (RealField.lt_irrefl x (hb_lt x hx))
        · exact hx'

theorem hasSimpleRoots_all_neg {p rs : List R} (h : HasSimpleRoots p rs)
    (hpos : ∀ c ∈ p, (0 : R) < c) : ∀ r ∈ rs, r < 0 := by
  have hp_ne : p ≠ [] := by intro h0; have := h.len; rw [h0] at this; simp at this
  exact fun r hr => root_neg_of_all_pos p hp_ne hpos r (h.roots r hr)

/-- Helper: top coefficient of any all-positive polynomial is positive. -/
theorem top_pos_of_all_pos (p : List R) (d : Nat) (hlen : p.length = d + 1)
    (hpos : ∀ c ∈ p, (0 : R) < c) : (0 : R) < p[d]'(by omega) :=
  hpos _ (List.getElem_mem (by omega))

/-! ### Inductive Invariant `IndHyp n` -/

structure IndHyp (n : Nat) : Prop where
  O_roots : ∃ rsO : List R, HasSimpleRoots (OPoly n : List R) rsO
  qt_roots : ∀ k, 1 ≤ k → k ≤ n → ∃ rsq : List R, HasSimpleRoots (qtPoly n k : List R) rsq
  qt_inter : 3 ≤ n → ∀ i j, 1 ≤ i → i < j → j ≤ n →
    ∃ αs βs : List R, StrictInterlaces (qtPoly n j) αs (qtPoly n i) βs
  qt_O_inter : 2 ≤ n → ∀ k, 1 ≤ k → k ≤ n →
    ∃ αs βs : List R, StrictInterlaces (qtPoly n k) αs (OPoly n) βs

/-! ### Base Cases: `n = 1, 2, 3` -/

private theorem base_1 : IndHyp (R := R) 1 := by
  refine ⟨⟨[], ⟨rfl, by simp [OPoly_one]; exact zero_lt_one_r, List.Pairwise.nil, fun _ h => by cases h⟩⟩,
          fun k _ _ => ⟨[], ⟨rfl, by simp [qtPoly_one]; exact zero_lt_one_r, List.Pairwise.nil, fun _ h => by cases h⟩⟩,
          fun h => by omega, fun h => by omega⟩

private theorem eval_linear_root (a b : R) (hb : (0 : R) < b) :
    evalPoly [a, b] (-(a * RealField.inv b)) = 0 := by
  change a + (-(a * RealField.inv b)) * (b + (-(a * RealField.inv b)) * 0) = 0
  rw [mul_zero_r, add_zero_r, neg_mul_r, RealField.mul_assoc,
      RealField.mul_comm (RealField.inv b) b, RealField.mul_inv_cancel b (ne_zero_of_pos hb),
      mul_one_r, add_right_neg_r]

private theorem hasSimpleRoots_linear (a b : R) (hb : (0 : R) < b) :
    HasSimpleRoots [a, b] [-(a * RealField.inv b)] := by
  refine ⟨rfl, hb, List.pairwise_singleton _ _, fun r hr => ?_⟩
  simp at hr; rw [hr]; exact eval_linear_root a b hb

private theorem base_2 : IndHyp (R := R) 2 := by
  -- O_2 = [2, 1], qt_{2, 1} = [1], qt_{2, 2} = [2]
  have hO2_len : (OPoly 2 : List R).length = 2 := OPoly_len 2 (by omega)
  have hO2_pos : ∀ c ∈ (OPoly 2 : List R), (0 : R) < c := OPoly_all_pos 2 (by omega)
  have hO2_val : ∀ x : R, evalPoly (OPoly 2 : List R) x = evalPoly [natCastR 2, 1] x := fun x => by
    rw [OPoly_succ 1 (by omega), evalPoly_add, evalPoly_scale, evalPoly_mulX, evalPoly_polySum1]
    simp only [sum1R, evalPoly_scale, OPoly_one, qtPoly_one, evalPoly_cons, evalPoly_nil,
               mul_zero_r, add_zero_r, RealField.zero_add, mul_one_r]
    change natCastR 2 + x * natCastR 1 = natCastR 2 + x
    rw [natCastR_one, mul_one_r]
  have hO2_r : HasSimpleRoots (OPoly 2 : List R) [-(natCastR 2 * RealField.inv 1)] :=
    hasSimpleRoots_congr (hasSimpleRoots_linear (natCastR 2) 1 zero_lt_one_r) hO2_len (fun x => (hO2_val x).symm)
  have hqt2_r : ∀ k, 1 ≤ k → k ≤ 2 → HasSimpleRoots (qtPoly 2 k : List R) [] := fun k hk1 hk2 =>
    ⟨qtPoly_len 2 k (by omega) hk1 hk2,
     top_pos_of_all_pos _ 0 (qtPoly_len 2 k (by omega) hk1 hk2) (qtPoly_all_pos 2 k (by omega) hk1 hk2),
     List.Pairwise.nil, fun _ h => by cases h⟩
  refine ⟨⟨_, hO2_r⟩, fun k h1 h2 => ⟨[], hqt2_r k h1 h2⟩, fun h => by omega, fun _ k h1 h2 => ?_⟩
  exact ⟨[], [-(natCastR 2 * RealField.inv 1)], hqt2_r k h1 h2, hO2_r, Or.inr ⟨rfl, fun _ hi => by simp at hi⟩⟩

private theorem inv_pos_of_pos {a : R} (ha : (0 : R) < a) : (0 : R) < RealField.inv a := by
  rcases RealField.lt_total (0 : R) (RealField.inv a) with h | h | h
  · exact h
  · exfalso; have hm := RealField.mul_inv_cancel a (ne_zero_of_pos ha); rw [← h, mul_zero_r] at hm; exact RealField.zero_ne_one hm
  · exfalso; have hn := mul_neg_of_pos_of_neg ha h; rw [RealField.mul_inv_cancel a (ne_zero_of_pos ha)] at hn
    exact RealField.lt_irrefl 0 (RealField.lt_trans 0 1 0 zero_lt_one_r hn)

private theorem base_3 : IndHyp (R := R) 3 := by
  -- Evaluate O_3 = [6, 7], qt_{3, 1} = [2, 1], qt_{3, 2} = [3, 1], qt_{3, 3} = [5, 1]
  have hO2_val : ∀ x : R, evalPoly (OPoly 2 : List R) x = natCastR 2 + x := fun x => by
    rw [OPoly_succ 1 (by omega), evalPoly_add, evalPoly_scale, evalPoly_mulX, evalPoly_polySum1]
    simp only [sum1R, evalPoly_scale, OPoly_one, qtPoly_one, evalPoly_cons, evalPoly_nil,
               mul_zero_r, add_zero_r, RealField.zero_add, mul_one_r]
    change natCastR 2 + x * natCastR 1 = natCastR 2 + x
    rw [natCastR_one, mul_one_r]
  have hqt21_val : ∀ x : R, evalPoly (qtPoly 2 1 : List R) x = 1 := fun x => by
    rw [qtPoly_succ 1 1 (by omega), evalPoly_add, evalPoly_polySum1]
    simp only [Nat.sub_self, sum1R, OPoly_one, evalPoly_cons, evalPoly_nil, mul_zero_r, add_zero_r]
  have hqt22_val : ∀ x : R, evalPoly (qtPoly 2 2 : List R) x = natCastR 2 := fun x => by
    rw [qtPoly_succ 1 2 (by omega), evalPoly_add, evalPoly_polySum1]
    simp only [sum1R, OPoly_one, qtPoly_one, evalPoly_cons, evalPoly_nil, mul_zero_r, add_zero_r, RealField.zero_add]
    change (1 : R) + 1 = natCastR 2
    rw [← natCastR_one, ← natCastR_add]
  have hqt31_val : ∀ x : R, evalPoly (qtPoly 3 1 : List R) x = evalPoly [natCastR 2, 1] x := fun x => by
    rw [qtPoly_succ 2 1 (by omega), evalPoly_add, evalPoly_polySum1, hO2_val x]
    simp only [Nat.sub_self, sum1R, evalPoly_cons, evalPoly_nil, mul_zero_r, add_zero_r, mul_one_r]
  have hqt32_val : ∀ x : R, evalPoly (qtPoly 3 2 : List R) x = evalPoly [natCastR 3, 1] x := fun x => by
    rw [qtPoly_succ 2 2 (by omega), evalPoly_add, evalPoly_polySum1, hO2_val x]
    simp only [sum1R, RealField.zero_add, hqt21_val x, evalPoly_cons, evalPoly_nil, mul_zero_r, add_zero_r, mul_one_r]
    rw [RealField.add_assoc, RealField.add_comm x 1, ← RealField.add_assoc, ← natCastR_one, ← natCastR_add]
  have hqt33_val : ∀ x : R, evalPoly (qtPoly 3 3 : List R) x = evalPoly [natCastR 5, 1] x := fun x => by
    rw [qtPoly_succ 2 3 (by omega), evalPoly_add, evalPoly_polySum1, hO2_val x]
    simp only [sum1R, RealField.zero_add, hqt21_val x, hqt22_val x, evalPoly_cons, evalPoly_nil, mul_zero_r, add_zero_r, mul_one_r]
    rw [RealField.add_assoc (natCastR 2) x, RealField.add_comm x (1 + natCastR 2), ← RealField.add_assoc]
    congr 1; rw [← natCastR_one, ← natCastR_add, ← natCastR_add]
  have hO3_val : ∀ x : R, evalPoly (OPoly 3 : List R) x = evalPoly [natCastR 6, natCastR 7] x := fun x => by
    rw [OPoly_succ 2 (by omega), evalPoly_add, evalPoly_scale, evalPoly_mulX, evalPoly_polySum1, hO2_val x]
    simp only [sum1R, RealField.zero_add, evalPoly_scale, hqt21_val x, hqt22_val x, evalPoly_cons, evalPoly_nil,
               mul_zero_r, add_zero_r, mul_one_r]
    rw [RealField.left_distrib, ← natCastR_mul]
    change natCastR 6 + natCastR 3 * x + x * (natCastR 2 + natCastR 1 * natCastR 2) = natCastR 6 + x * natCastR 7
    rw [← natCastR_mul, ← natCastR_add, RealField.add_assoc, RealField.mul_comm (natCastR 3) x,
        ← RealField.left_distrib, ← natCastR_add]
  -- Roots: r3 = -5, r2 = -3, r1 = -2, rO = -6/7
  have hinv1 : RealField.inv (1 : R) = 1 := by
    have h := RealField.mul_inv_cancel (1 : R) (ne_zero_of_pos zero_lt_one_r)
    rw [RealField.one_mul] at h; exact h
  have hr3 : HasSimpleRoots (qtPoly 3 3 : List R) [-(natCastR 5)] := by
    have h := hasSimpleRoots_congr (hasSimpleRoots_linear (natCastR 5) 1 zero_lt_one_r)
      (qtPoly_len 3 3 (by omega) (by omega) (by omega)) (fun x => (hqt33_val x).symm)
    rwa [hinv1, mul_one_r] at h
  have hr2 : HasSimpleRoots (qtPoly 3 2 : List R) [-(natCastR 3)] := by
    have h := hasSimpleRoots_congr (hasSimpleRoots_linear (natCastR 3) 1 zero_lt_one_r)
      (qtPoly_len 3 2 (by omega) (by omega) (by omega)) (fun x => (hqt32_val x).symm)
    rwa [hinv1, mul_one_r] at h
  have hr1 : HasSimpleRoots (qtPoly 3 1 : List R) [-(natCastR 2)] := by
    have h := hasSimpleRoots_congr (hasSimpleRoots_linear (natCastR 2) 1 zero_lt_one_r)
      (qtPoly_len 3 1 (by omega) (by omega) (by omega)) (fun x => (hqt31_val x).symm)
    rwa [hinv1, mul_one_r] at h
  have hrO : HasSimpleRoots (OPoly 3 : List R) [-(natCastR 6 * RealField.inv (natCastR 7))] :=
    hasSimpleRoots_congr (hasSimpleRoots_linear (natCastR 6) (natCastR 7) (natCastR_pos 7 (by omega)))
      (OPoly_len 3 (by omega)) (fun x => (hO3_val x).symm)
  -- Order: -5 < -3 < -2 < -6/7
  have hnat_lt : ∀ a b : Nat, a < b → (natCastR a : R) < natCastR b := by
    intro a b hab
    have hsub : b = a + (b - a) := by omega
    rw [hsub, natCastR_add]
    have hp := natCastR_pos (R := R) (b - a) (by omega)
    have h1 := RealField.add_lt_add_left (0 : R) (natCastR (b - a)) (natCastR a) hp
    rw [add_zero_r] at h1; exact h1
  have h53 : -(natCastR 5 : R) < -(natCastR 3) := neg_lt_neg_r (hnat_lt 3 5 (by omega))
  have h32 : -(natCastR 3 : R) < -(natCastR 2) := neg_lt_neg_r (hnat_lt 2 3 (by omega))
  have h2O : -(natCastR 2 : R) < -(natCastR 6 * RealField.inv (natCastR 7)) := by
    apply neg_lt_neg_r
    have h6_14 : (natCastR 6 : R) < natCastR 14 := hnat_lt 6 14 (by omega)
    have hmul := RealField.mul_pos (RealField.inv (natCastR 7 : R)) ((natCastR 14 : R) - natCastR 6)
      (inv_pos_of_pos (natCastR_pos (R := R) 7 (by omega))) (sub_pos_of_lt h6_14)
    rw [mul_sub_r] at hmul
    have h14 : RealField.inv (natCastR 7 : R) * (natCastR 14 : R) = (natCastR 2 : R) := by
      have : (14 : Nat) = 7 * 2 := rfl
      rw [this, natCastR_mul, ← RealField.mul_assoc, RealField.mul_comm (RealField.inv (natCastR 7 : R)) (natCastR 7 : R),
          RealField.mul_inv_cancel _ (ne_zero_of_pos (natCastR_pos (R := R) 7 (by omega))), RealField.one_mul]
    rw [h14, RealField.mul_comm (RealField.inv (natCastR 7)) (natCastR 6)] at hmul
    have h1 := add_lt_add_right_r (natCastR 6 * RealField.inv (natCastR 7)) hmul
    rw [RealField.zero_add, sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r] at h1
    exact h1
  have mkStr : ∀ {f g : List R} {a b : R}, HasSimpleRoots f [a] → HasSimpleRoots g [b] → a < b →
      StrictInterlaces f [a] g [b] := fun hf hg hab =>
    ⟨hf, hg, Or.inl ⟨rfl, fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact ⟨hab, fun hi1 => by simp at hi1⟩⟩⟩
  refine ⟨⟨_, hrO⟩, ?_, ?_, ?_⟩
  · intro k hk1 hk3
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨_, hr1⟩
    · exact ⟨_, hr2⟩
    · exact ⟨_, hr3⟩
  · intro _ i j hi1 hij hj3
    have : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, mkStr hr2 hr1 h32⟩
    · exact ⟨_, _, mkStr hr3 hr1 (RealField.lt_trans _ _ _ h53 h32)⟩
    · exact ⟨_, _, mkStr hr3 hr2 h53⟩
  · intro _ k hk1 hk3
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨_, _, mkStr hr1 hrO h2O⟩
    · exact ⟨_, _, mkStr hr2 hrO (RealField.lt_trans _ _ _ h32 h2O)⟩
    · exact ⟨_, _, mkStr hr3 hrO (RealField.lt_trans _ _ _ h53 (RealField.lt_trans _ _ _ h32 h2O))⟩

/-! ### Inductive Step (`n ≥ 3`): Assume `∀ m ≤ n, IndHyp m`, Prove `IndHyp (n + 1)` -/

private theorem ind_step (n : Nat) (hn3 : 3 ≤ n)
    (ih : ∀ m, 1 ≤ m → m ≤ n → IndHyp (R := R) m) :
    IndHyp (R := R) (n + 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hPn := ih n hn1 (Nat.le_refl _)
  have hPnm1 := ih (n - 1) (by omega) (by omega)
  -- Helper: deg O_n = n / 2 ≥ 1, deg qt_{n,k} = (n - 1) / 2 ≥ 1!
  have hO_deg_pos : 0 < n / 2 := by omega
  have hqt_deg_pos : 0 < (n - 1) / 2 := by omega
  -- Helper: StrictInterlaces on O_n and qt_{n, k} yields W(q_{n, k}, O_n) > 0 and W(t O_n, q_{n, k}) ≥ 0!
  have hq_O_inter : ∀ k, 1 ≤ k → k ≤ n →
      ∃ αs βs : List R, StrictInterlaces (OPoly n) αs (qPoly n k) βs := by
    intro k hk1 hkn
    obtain ⟨αs, βs, hstr⟩ := hPn.qt_O_inter hn2 k hk1 hkn
    have hα_neg := hasSimpleRoots_all_neg hstr.1 (qtPoly_all_pos n k hn1 hk1 hkn)
    have hβ_neg := hasSimpleRoots_all_neg hstr.2.1 (OPoly_all_pos n hn1)
    exact ⟨βs, αs ++ [0], (shift_mulX_iff hα_neg hβ_neg).mp hstr⟩
  -- =========================================================================
  -- STEP 2a: Inner induction on k ∈ {1, ..., n + 1}:
  --   qt_{n+1, k} has simple roots, and ∀ m ∈ {k, ..., n}, qt_{n, m} <_{str} qt_{n+1, k}!
  -- =========================================================================
  have hStep2a : ∀ k, 1 ≤ k → k ≤ n + 1 →
      (∃ rs : List R, HasSimpleRoots (qtPoly (n + 1) k : List R) rs) ∧
      (∀ m, k ≤ m → m ≤ n → ∃ αs βs : List R, StrictInterlaces (qtPoly n m) αs (qtPoly (n + 1) k) βs) := by
    intro k hk1 hkn1
    induction k with
    | zero => omega
    | succ k' ihk =>
      cases k' with
      | zero =>
        -- k = 1: qt_{n+1, 1} = O_n!
        have h1_len : (qtPoly (n + 1) 1 : List R).length = (OPoly n : List R).length := by
          rw [qtPoly_len (n + 1) 1 (by omega) (by omega) (by omega), OPoly_len n hn1]; simp
        have h1_eq : ∀ x : R, evalPoly (OPoly n : List R) x = evalPoly (qtPoly (n + 1) 1 : List R) x := fun x => by
          rw [qtPoly_succ n 1 hn1, evalPoly_add, evalPoly_polySum1]; simp [sum1R, add_zero_r]
        obtain ⟨rsO, hO_r⟩ := hPn.O_roots
        refine ⟨⟨rsO, hasSimpleRoots_congr hO_r h1_len h1_eq⟩, fun m hm1 hmn => ?_⟩
        obtain ⟨αs, βs, hstr⟩ := hPn.qt_O_inter hn2 m hm1 hmn
        exact ⟨αs, βs, strictInterlaces_congr_right hstr h1_len h1_eq⟩
      | succ k'' =>
        -- k = k'' + 2 = (k'' + 1) + 1: qt_{n+1, k''+2} = qt_{n+1, k''+1} + qt_{n, k''+1}!
        let k0 := k'' + 1
        have hk0_1 : 1 ≤ k0 := by omega
        have hk0_n : k0 ≤ n := by omega
        obtain ⟨_, hPrev⟩ := ihk hk0_1 (by omega)
        obtain ⟨α0, β0, hstr0⟩ := hPrev k0 (Nat.le_refl _) hk0_n
        have hβ0_pos : 0 < β0.length := by
          have := hstr0.2.1.len; rw [qtPoly_len (n + 1) k0 (by omega) hk0_1 (by omega)] at this; omega
        obtain ⟨γs, _, hγ_right⟩ := interlacing_sum hstr0 hβ0_pos
        -- polyAdd (qtPoly n k0) (qtPoly (n+1) k0) agrees pointwise with qtPoly (n+1) (k0 + 1)!
        have hadd_eq : ∀ x : R, evalPoly (polyAdd (qtPoly n k0) (qtPoly (n + 1) k0) : List R) x =
            evalPoly (qtPoly (n + 1) (k0 + 1) : List R) x := fun x => by
          rw [qtPoly_step n k0 hn1 hk0_1 x, evalPoly_add, evalPoly_add, RealField.add_comm]
        have hadd_len : (qtPoly (n + 1) (k0 + 1) : List R).length =
            (polyAdd (qtPoly n k0) (qtPoly (n + 1) k0) : List R).length := by
          rw [polyAdd_len_eq, qtPoly_len n k0 hn1 hk0_1 hk0_n,
              qtPoly_len (n + 1) k0 (by omega) hk0_1 (by omega),
              qtPoly_len (n + 1) (k0 + 1) (by omega) (by omega) (by omega)]
          omega
        refine ⟨⟨γs, hasSimpleRoots_congr hγ_right.1 hadd_len hadd_eq⟩, fun m hm_ge hmn => ?_⟩
        -- For m ≥ k0 + 1: qt_{n, m} <_{str} qt_{n+1, k0} (hPrev) and qt_{n, m} <_{str} qt_{n, k0} (hPn.qt_inter)!
        obtain ⟨αm, β1, h1⟩ := hPrev m (by omega) hmn
        obtain ⟨αm2, β2, h2⟩ := hPn.qt_inter hn3 k0 m hk0_1 (by omega) hmn
        have hαeq : αm = αm2 := hasSimpleRoots_unique h1.1 h2.1
        subst hαeq
        have hβ1_pos : 0 < β1.length := by
          have := h1.2.1.len; rw [qtPoly_len (n + 1) k0 (by omega) hk0_1 (by omega)] at this; omega
        have hsum_len : (polyAdd (qtPoly (n + 1) k0) (qtPoly n k0) : List R).length = n / 2 + 1 := by
          rw [polyAdd_len_eq, qtPoly_len (n + 1) k0 (by omega) hk0_1 (by omega),
              qtPoly_len n k0 hn1 hk0_1 hk0_n]; omega
        have hsum_top : (0 : R) < (polyAdd (qtPoly (n + 1) k0) (qtPoly n k0) : List R)[n / 2]'(by omega) :=
          top_pos_of_all_pos _ (n / 2) hsum_len
            (polyAdd_all_pos _ _ (qtPoly_all_pos (n + 1) k0 (by omega) hk0_1 (by omega))
                                 (qtPoly_all_pos n k0 hn1 hk0_1 hk0_n))
        have he : n / 2 = αm.length ∨ n / 2 = αm.length + 1 := by
          have := h1.1.len; rw [qtPoly_len n m hn1 (by omega) hmn] at this; omega
        obtain ⟨βs, hrc⟩ := right_cone (n / 2) h1 hβ1_pos
          (wronskian_nonneg_of_strictInterlaces h2) he hsum_len hsum_top
        have hrc_len : (qtPoly (n + 1) (k0 + 1) : List R).length =
            (polyAdd (qtPoly (n + 1) k0) (qtPoly n k0) : List R).length := by
          rw [hsum_len, qtPoly_len (n + 1) (k0 + 1) (by omega) (by omega) (by omega)]; simp
        exact ⟨αm, βs, strictInterlaces_congr_right hrc hrc_len (fun x => (qtPoly_step n k0 hn1 hk0_1 x).symm)⟩
  -- =========================================================================
  -- STEP 2b: Pairwise strict interlacing qt_{n+1, b} <_{str} qt_{n+1, a} for 1 ≤ a < b ≤ n + 1!
  -- =========================================================================
  have hStep2b : ∀ a b, 1 ≤ a → a < b → b ≤ n + 1 →
      ∃ αs βs : List R, StrictInterlaces (qtPoly (n + 1) b) αs (qtPoly (n + 1) a) βs := by
    intro a b ha1 hab hbn1
    -- Let S_{a, b} = sum_{j = a}^{b - 1} qt_{n, j}. Build S(c) = sum_{j = a}^{a + c} qt_{n, j} by induction on c!
    let S (c : Nat) : List R := polySum1 (c + 1) (fun r => qtPoly n (a + r - 1))
    have hS_len_pos : ∀ c, a + c ≤ n →
        (S c).length = (n - 1) / 2 + 1 ∧ ∀ u ∈ S c, (0 : R) < u := fun c hc =>
      ⟨polySum1_len_eq (c + 1) (Nat.succ_pos _) _ _ (fun r hr1 hrc => qtPoly_len n (a + r - 1) hn1 (by omega) (by omega)),
       polySum1_all_pos (c + 1) _ (fun r hr1 hrc => qtPoly_all_pos n (a + r - 1) hn1 (by omega) (by omega))⟩
    -- Show S c <_{str} qt_{n+1, a} for all c with a + c ≤ n!
    have hS_inter : ∀ c, a + c ≤ n →
        ∃ αs βs : List R, StrictInterlaces (S c) αs (qtPoly (n + 1) a) βs := by
      intro c; induction c with
      | zero =>
        intro hc
        obtain ⟨αs, βs, hstr⟩ := (hStep2a a ha1 (by omega)).2 a (Nat.le_refl _) (by omega)
        have hS0_len : (S 0).length = (qtPoly n a : List R).length := by
          rw [(hS_len_pos 0 hc).1, qtPoly_len n a hn1 ha1 (by omega)]
        have hS0_eq : ∀ x : R, evalPoly (qtPoly n a : List R) x = evalPoly (S 0) x := fun x => by
          simp only [S, evalPoly_polySum1, sum1R, RealField.zero_add]
          have hidx : a + (0 + 1) - 1 = a := by omega
          rw [hidx]
        exact ⟨αs, βs, strictInterlaces_congr_left hstr hS0_len hS0_eq⟩
      | succ c' ihc =>
        intro hc
        obtain ⟨α1, β1, h1⟩ := ihc (by omega)
        obtain ⟨α2, β2, h2⟩ := (hStep2a a ha1 (by omega)).2 (a + c' + 1) (by omega) (by omega)
        have hβeq : β1 = β2 := hasSimpleRoots_unique h1.2.1 h2.2.1
        subst hβeq
        have hβ_pos : 0 < β1.length := by
          have := h1.2.1.len; rw [qtPoly_len (n + 1) a (by omega) ha1 (by omega)] at this; omega
        have hsum_len : (polyAdd (S c') (qtPoly n (a + c' + 1))).length = (n - 1) / 2 + 1 := by
          rw [polyAdd_len_eq, (hS_len_pos c' (by omega)).1, qtPoly_len n (a + c' + 1) hn1 (by omega) (by omega)]; omega
        have hsum_top : (0 : R) < (polyAdd (S c') (qtPoly n (a + c' + 1)))[(n - 1) / 2]'(by omega) :=
          top_pos_of_all_pos _ ((n - 1) / 2) hsum_len
            (polyAdd_all_pos _ _ (hS_len_pos c' (by omega)).2 (qtPoly_all_pos n (a + c' + 1) hn1 (by omega) (by omega)))
        have hd : β1.length = (n - 1) / 2 ∨ β1.length = (n - 1) / 2 + 1 := by
          have := h1.2.1.len; rw [qtPoly_len (n + 1) a (by omega) ha1 (by omega)] at this; omega
        obtain ⟨αs, hlc⟩ := left_cone ((n - 1) / 2) h1 hβ_pos
          (wronskian_nonneg_of_strictInterlaces h2) hd hsum_len hsum_top
        have hS_eq : ∀ x : R, evalPoly (polyAdd (S c') (qtPoly n (a + c' + 1))) x = evalPoly (S (c' + 1)) x := fun x => by
          simp only [S, polySum1, evalPoly_add]
          have hidx : a + (c' + 1 + 1) - 1 = a + c' + 1 := by omega
          rw [hidx]
        have hS_len : (S (c' + 1)).length = (polyAdd (S c') (qtPoly n (a + c' + 1))).length := by
          rw [(hS_len_pos (c' + 1) hc).1, hsum_len]
        exact ⟨αs, β1, strictInterlaces_congr_left hlc hS_len hS_eq⟩
    -- Now qt_{n+1, b} = S(b - a - 1) + qt_{n+1, a}, so interlacing_sum gives qt_{n+1, b} <_{str} qt_{n+1, a}!
    let c := b - a - 1
    obtain ⟨αs, βs, hSstr⟩ := hS_inter c (by omega)
    have hβ_pos : 0 < βs.length := by
      have := hSstr.2.1.len; rw [qtPoly_len (n + 1) a (by omega) ha1 (by omega)] at this; omega
    obtain ⟨γs, _, hγ_right⟩ := interlacing_sum hSstr hβ_pos
    have hb_len : (qtPoly (n + 1) b : List R).length = (polyAdd (S c) (qtPoly (n + 1) a)).length := by
      rw [polyAdd_len_eq, (hS_len_pos c (by omega)).1,
          qtPoly_len (n + 1) a (by omega) ha1 (by omega),
          qtPoly_len (n + 1) b (by omega) (by omega) hbn1]
      omega
    have hb_eq : ∀ x : R, evalPoly (polyAdd (S c) (qtPoly (n + 1) a)) x = evalPoly (qtPoly (n + 1) b : List R) x := by
      intro x
      rw [evalPoly_add, qtPoly_succ n a hn1, qtPoly_succ n b hn1, evalPoly_add, evalPoly_add,
          evalPoly_polySum1, evalPoly_polySum1, evalPoly_polySum1, RealField.add_comm (sum1R (c + 1) _),
          RealField.add_assoc]
      congr 1
      -- Show sum1R (a - 1) f + sum1R (c + 1) (fun r => f (a + r - 1)) = sum1R (b - 1) f
      have hsplit : ∀ d, sum1R (a - 1) (fun j => evalPoly (qtPoly n j : List R) x) +
          sum1R d (fun r => evalPoly (qtPoly n (a + r - 1) : List R) x) =
          sum1R (a - 1 + d) (fun j => evalPoly (qtPoly n j : List R) x) := by
        intro d; induction d with
        | zero => simp [sum1R, add_zero_r]
        | succ d' ihd =>
          rw [Nat.add_succ]; simp only [sum1R, ← RealField.add_assoc, ihd]
          have hidx : a + (d' + 1) - 1 = a - 1 + d' + 1 := by omega
          rw [hidx]; rfl
      have h1 := hsplit (c + 1)
      have hbm1 : a - 1 + (c + 1) = b - 1 := by omega
      rw [hbm1] at h1; exact h1
    exact ⟨γs, βs, strictInterlaces_congr_left hγ_right hb_len hb_eq⟩
  -- =========================================================================
  -- STEP 3: Real-rootedness of O_{n+1} and qt_{n+1, 1} = O_n <_{str} O_{n+1}!
  -- =========================================================================
  have hStep3 : ∃ αs βs : List R, StrictInterlaces (OPoly n) αs (OPoly (n + 1)) βs := by
    obtain ⟨αs, hO_r⟩ := hPn.O_roots
    have hO1_len : (OPoly (n + 1) : List R).length = (n + 1) / 2 + 1 := OPoly_len (n + 1) (by omega)
    have hO1_top : (0 : R) < (OPoly (n + 1) : List R)[(n + 1) / 2]'(by omega) :=
      top_pos_of_all_pos _ ((n + 1) / 2) hO1_len (OPoly_all_pos (n + 1) (by omega))
    have he : (n + 1) / 2 = αs.length ∨ (n + 1) / 2 = αs.length + 1 := by
      have := hO_r.len; rw [OPoly_len n hn1] at this; omega
    obtain ⟨βs, hstr⟩ := strictInterlaces_of_wronskian_pos ((n + 1) / 2) hO_r he hO1_len hO1_top (fun x _ => by
      have hW_eq : evalPoly (polyWronskian (OPoly (n + 1)) (OPoly n)) x =
          sum1R n (fun j => natCastR (n + 1 - j) * evalPoly (polyWronskian (qPoly n j) (OPoly n)) x) := by
        have hO_exp := evalPoly_OPoly_succ_q (R := R) n hn1
        rw [evalPoly_wronskian, hO_exp x, evalPoly_deriv_eq_of_eval_eq _ _ hO_exp x,
            ← evalPoly_wronskian, wronskian_add_left, wronskian_scale_left, wronskian_self,
            mul_zero_r, RealField.zero_add, wronskian_sum1_left]
        apply sum1R_congr; intro j _ _; exact wronskian_scale_left _ _ _ x
      rw [hW_eq]
      refine sum1R_pos_of_mem n _ ?_ 1 (Nat.le_refl _) hn1 ?_
      · intro j hj1 hjn
        obtain ⟨_, βj, hj⟩ := hq_O_inter j hj1 hjn
        have hpos_c : (0 : R) < natCastR (n + 1 - j) := natCastR_pos (n + 1 - j) (by omega)
        rcases wronskian_nonneg_of_strictInterlaces hj x with hp | hz
        · exact Or.inl (RealField.mul_pos _ _ hpos_c hp)
        · rw [hz, mul_zero_r]; exact Or.inr rfl
      · obtain ⟨_, β1, h1⟩ := hq_O_inter 1 (Nat.le_refl _) hn1
        have hβ1_pos : 0 < β1.length := by
          have := h1.2.1.len; simp only [qPoly, polyMulX, List.length_cons] at this
          rw [qtPoly_len n 1 hn1 (Nat.le_refl _) hn1] at this; omega
        exact RealField.mul_pos _ _ (natCastR_pos n (by omega))
          (wronskian_pos_of_strictInterlaces h1 hβ1_pos x))
    exact ⟨αs, βs, hstr⟩
  -- =========================================================================
  -- STEP 4: Strict interlacing qt_{n+1, n+1} <_{str} O_{n+1} via Lemma 3.1!
  -- =========================================================================
  have hStep4 : ∃ αs βs : List R, StrictInterlaces (qtPoly (n + 1) (n + 1)) αs (OPoly (n + 1)) βs := by
    obtain ⟨_, rsO1, hO1_str⟩ := hStep3
    have hO1_r := hO1_str.2.1
    have hq_len : (qPoly (n + 1) (n + 1) : List R).length = (n / 2 + 1) + 1 := by
      simp only [qPoly, polyMulX, List.length_cons]
      rw [qtPoly_len (n + 1) (n + 1) (by omega) (by omega) (Nat.le_refl _)]; simp
    have hq_top : (0 : R) < (qPoly (n + 1) (n + 1) : List R)[n / 2 + 1]'(by omega) := by
      simp only [qPoly, polyMulX, List.getElem_cons_succ]
      exact top_pos_of_all_pos _ (n / 2)
        (by rw [qtPoly_len (n + 1) (n + 1) (by omega) (by omega) (Nat.le_refl _)]; simp)
        (qtPoly_all_pos (n + 1) (n + 1) (by omega) (by omega) (Nat.le_refl _))
    have he : n / 2 + 1 = rsO1.length ∨ n / 2 + 1 = rsO1.length + 1 := by
      have := hO1_r.len; rw [OPoly_len (n + 1) (by omega)] at this; omega
    -- Helper: square is nonneg, and a ≥ 0 ∧ b ≥ 0 → a * b ≥ 0
    have hsq_nn : ∀ z : R, (0 : R) < z * z ∨ z * z = 0 := fun z => by
      rcases RealField.lt_total z 0 with h | h | h
      · exact Or.inl (mul_pos_of_neg_of_neg h h)
      · rw [h, zero_mul_r]; exact Or.inr rfl
      · exact Or.inl (RealField.mul_pos z z h h)
    have hmul_nn : ∀ a b : R, ((0 : R) < a ∨ a = 0) → ((0 : R) < b ∨ b = 0) → (0 : R) < a * b ∨ a * b = 0 := by
      intro a b ha hb
      rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact Or.inl (RealField.mul_pos a b ha hb)
      · rw [mul_zero_r]; exact Or.inr rfl
      · rw [zero_mul_r]; exact Or.inr rfl
      · rw [zero_mul_r]; exact Or.inr rfl
    have hadd_nn : ∀ a b : R, ((0 : R) < a ∨ a = 0) → ((0 : R) < b ∨ b = 0) → (0 : R) < a + b ∨ a + b = 0 := by
      intro a b ha hb
      rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact Or.inl (add_pos_r ha hb)
      · rw [add_zero_r]; exact Or.inl ha
      · rw [RealField.zero_add]; exact Or.inl hb
      · rw [add_zero_r]; exact Or.inr rfl
    have hadd_pos_r : ∀ a b : R, ((0 : R) < a ∨ a = 0) → (0 : R) < b → (0 : R) < a + b := by
      intro a b ha hb; rcases ha with ha | rfl; exact add_pos_r ha hb; rw [RealField.zero_add]; exact hb
    have hadd_pos_l : ∀ a b : R, (0 : R) < a → ((0 : R) < b ∨ b = 0) → (0 : R) < a + b := by
      intro a b ha hb; rcases hb with hb | rfl; exact add_pos_r ha hb; rw [add_zero_r]; exact ha
    -- Apply Lemma 1.1(2) using Lemma 3.1 (universal_wronskian_identity)!
    obtain ⟨βq, hO1_q⟩ := strictInterlaces_of_wronskian_pos (n / 2 + 1) hO1_r he hq_len hq_top (fun x _ => by
      rw [universal_wronskian_identity n hn2 x]
      -- Term 1: (n+1) O_n(x)^2 ≥ 0
      have hT1 : (0 : R) < natCastR (n + 1) * (evalPoly (OPoly n) x * evalPoly (OPoly n) x) ∨
                 natCastR (n + 1) * (evalPoly (OPoly n) x * evalPoly (OPoly n) x) = 0 :=
        hmul_nn _ _ (natCastR_nonneg _) (hsq_nn _)
      -- Term 2: ∑_{j=1}^n (n+1-j) W(t O_n, q_{n,j})(x) ≥ 0 (since W(t O_n, t qt_{n,j}) = x^2 W(O_n, qt_{n,j}) ≥ 0!)
      have hT2 : (0 : R) < sum1R n (fun j => natCastR (n + 1 - j) * evalPoly (polyWronskian (polyMulX (OPoly n)) (qPoly n j)) x) ∨
                 sum1R n (fun j => natCastR (n + 1 - j) * evalPoly (polyWronskian (polyMulX (OPoly n)) (qPoly n j)) x) = 0 := by
        apply sum1R_nonneg n; intro j hj1 hjn
        obtain ⟨_, _, hj⟩ := hPn.qt_O_inter hn2 j hj1 hjn
        simp only [qPoly]; rw [wronskian_mulX_mulX]
        exact hmul_nn _ _ (natCastR_nonneg _) (hmul_nn _ _ (hsq_nn x) (wronskian_nonneg_of_strictInterlaces hj x))
      -- Term 3: ∑_{k=1}^n (k-1) W(q_{n,k}, O_n)(x) > 0 STRICTLY (from k = 2, since n ≥ 3)!
      have hT3 : (0 : R) < sum1R n (fun k => natCastR (k - 1) * evalPoly (polyWronskian (qPoly n k) (OPoly n)) x) := by
        refine sum1R_pos_of_mem n _ ?_ 2 (by omega) (by omega) ?_
        · intro k hk1 hkn
          obtain ⟨_, _, hk⟩ := hq_O_inter k hk1 hkn
          exact hmul_nn _ _ (natCastR_nonneg _) (wronskian_nonneg_of_strictInterlaces hk x)
        · obtain ⟨_, β2, h2⟩ := hq_O_inter 2 (by omega) (by omega)
          have hβ2_pos : 0 < β2.length := by
            have := h2.2.1.len; simp only [qPoly, polyMulX, List.length_cons] at this
            rw [qtPoly_len n 2 hn1 (by omega) (by omega)] at this; omega
          exact RealField.mul_pos _ _ (natCastR_pos 1 (by omega))
            (wronskian_pos_of_strictInterlaces h2 hβ2_pos x)
      -- Term 4: (n^2(n+3)/2) O_{n-1}(x)^2 ≥ 0
      have hT4 : (0 : R) < natCastR (n * n * (n + 3) / 2) * (evalPoly (OPoly (n - 1)) x * evalPoly (OPoly (n - 1)) x) ∨
                 natCastR (n * n * (n + 3) / 2) * (evalPoly (OPoly (n - 1)) x * evalPoly (OPoly (n - 1)) x) = 0 :=
        hmul_nn _ _ (natCastR_nonneg _) (hsq_nn _)
      -- Term 5: ∑_{a=1}^{n-1} (...) (W(q_{n-1,a}, O_{n-1}) + W(t O_{n-1}, q_{n-1,a})) ≥ 0!
      have hT5 : (0 : R) < sum1R (n - 1) (fun a => natCastR (n * (n - a) * (n - a + 3) / 2) *
                   (evalPoly (polyWronskian (qPoly (n - 1) a) (OPoly (n - 1))) x +
                    evalPoly (polyWronskian (polyMulX (OPoly (n - 1))) (qPoly (n - 1) a)) x)) ∨
                 sum1R (n - 1) (fun a => natCastR (n * (n - a) * (n - a + 3) / 2) *
                   (evalPoly (polyWronskian (qPoly (n - 1) a) (OPoly (n - 1))) x +
                    evalPoly (polyWronskian (polyMulX (OPoly (n - 1))) (qPoly (n - 1) a)) x)) = 0 := by
        apply sum1R_nonneg (n - 1); intro a ha1 han1
        obtain ⟨αa, βa, ha⟩ := hPnm1.qt_O_inter (by omega) a ha1 han1
        have hαa_neg := hasSimpleRoots_all_neg ha.1 (qtPoly_all_pos (n - 1) a (by omega) ha1 han1)
        have hβa_neg := hasSimpleRoots_all_neg ha.2.1 (OPoly_all_pos (n - 1) (by omega))
        have hqa := (shift_mulX_iff hαa_neg hβa_neg).mp ha
        have hW1 := wronskian_nonneg_of_strictInterlaces hqa x
        have hW2 : (0 : R) < evalPoly (polyWronskian (polyMulX (OPoly (n - 1))) (qPoly (n - 1) a)) x ∨
                   evalPoly (polyWronskian (polyMulX (OPoly (n - 1))) (qPoly (n - 1) a)) x = 0 := by
          simp only [qPoly]; rw [wronskian_mulX_mulX]
          exact hmul_nn _ _ (hsq_nn x) (wronskian_nonneg_of_strictInterlaces ha x)
        exact hmul_nn _ _ (natCastR_nonneg _) (hadd_nn _ _ hW1 hW2)
      exact hadd_pos_l _ _ (hadd_pos_l _ _ (hadd_pos_r _ _ (hadd_nn _ _ hT1 hT2) hT3) hT4) hT5)
    -- Now O_{n+1} <_{str} q_{n+1, n+1} = polyMulX (qtPoly (n+1) (n+1)); apply shift_mulX_iff!
    obtain ⟨rs_qt, hqt_r⟩ := (hStep2a (n + 1) (by omega) (Nat.le_refl _)).1
    have hqt_neg := hasSimpleRoots_all_neg hqt_r (qtPoly_all_pos (n + 1) (n + 1) (by omega) (by omega) (Nat.le_refl _))
    have hO1_neg := hasSimpleRoots_all_neg hO1_r (OPoly_all_pos (n + 1) (by omega))
    -- Note: polyMulX (qtPoly (n+1) (n+1)) has roots rs_qt ++ [0], so βq = rs_qt ++ [0] by uniqueness!
    have hq_r2 : HasSimpleRoots (qPoly (n + 1) (n + 1) : List R) (rs_qt ++ [0]) := by
      refine ⟨by simp [qPoly, polyMulX, hqt_r.len], ?_, ?_, ?_⟩
      · simp only [qPoly, polyMulX, List.length_append, List.length_singleton, List.getElem_cons_succ]
        exact hqt_r.top_pos
      · rw [List.pairwise_append]; refine ⟨hqt_r.inc, List.pairwise_singleton _ _, ?_⟩
        intro a ha z hz; simp at hz; rw [hz]; exact hqt_neg a ha
      · intro r hr; simp only [qPoly, evalPoly_mulX]
        rcases List.mem_append.mp hr with hr' | hr'
        · rw [hqt_r.roots r hr', mul_zero_r]
        · simp at hr'; rw [hr', zero_mul_r]
    have hβq_eq : βq = rs_qt ++ [0] := hasSimpleRoots_unique hO1_q.2.1 hq_r2
    rw [hβq_eq] at hO1_q
    exact ⟨rs_qt, rsO1, (shift_mulX_iff hqt_neg hO1_neg).mpr hO1_q⟩
  -- =========================================================================
  -- STEP 5: Close the induction via the Sandwich Lemma (Lemma 1.4)!
  -- =========================================================================
  obtain ⟨αO, βO1, hO_O1⟩ := hStep3
  have hqt1_O1 : ∃ αs βs : List R, StrictInterlaces (qtPoly (n + 1) 1) αs (OPoly (n + 1)) βs := by
    have h1_len : (qtPoly (n + 1) 1 : List R).length = (OPoly n : List R).length := by
      rw [qtPoly_len (n + 1) 1 (by omega) (by omega) (by omega), OPoly_len n hn1]; simp
    have h1_eq : ∀ x : R, evalPoly (OPoly n : List R) x = evalPoly (qtPoly (n + 1) 1 : List R) x := fun x => by
      rw [qtPoly_succ n 1 hn1, evalPoly_add, evalPoly_polySum1]; simp [sum1R, add_zero_r]
    exact ⟨αO, βO1, strictInterlaces_congr_left hO_O1 h1_len h1_eq⟩
  refine ⟨⟨βO1, hO_O1.2.1⟩, fun k hk1 hkn1 => (hStep2a k hk1 hkn1).1, fun _ => hStep2b, fun _ k hk1 hkn1 => ?_⟩
  by_cases hk_eq1 : k = 1
  · subst hk_eq1; exact hqt1_O1
  · by_cases hk_eqn1 : k = n + 1
    · subst hk_eqn1; exact hStep4
    · -- 1 < k < n + 1: sandwich qt_{n+1, n+1} <_{str} qt_{n+1, k} <_{str} qt_{n+1, 1} with O_{n+1}!
      obtain ⟨αn1, αk, h12⟩ := hStep2b k (n + 1) hk1 (by omega) (Nat.le_refl _)
      obtain ⟨αk', α1, h23⟩ := hStep2b 1 k (Nat.le_refl _) (by omega) hkn1
      obtain ⟨αn1', βg1, h1g⟩ := hStep4
      obtain ⟨α1', βg3, h3g⟩ := hqt1_O1
      have e1 : αk' = αk := hasSimpleRoots_unique h23.1 h12.2.1
      have e2 : αn1' = αn1 := hasSimpleRoots_unique h1g.1 h12.1
      have e3 : α1' = α1 := hasSimpleRoots_unique h3g.1 h23.2.1
      have e4 : βg3 = βg1 := hasSimpleRoots_unique h3g.2.1 h1g.2.1
      rw [e1] at h23; rw [e2] at h1g; rw [e3, e4] at h3g
      have heq12 : αk.length = αn1.length := by
        have h1 := h12.1.len; have h2 := h12.2.1.len
        rw [qtPoly_len (n + 1) (n + 1) (by omega) (by omega) (Nat.le_refl _)] at h1
        rw [qtPoly_len (n + 1) k (by omega) hk1 hkn1] at h2; omega
      have heq23 : α1.length = αk.length := by
        have h1 := h23.1.len; have h2 := h23.2.1.len
        rw [qtPoly_len (n + 1) k (by omega) hk1 hkn1] at h1
        rw [qtPoly_len (n + 1) 1 (by omega) (by omega) (by omega)] at h2; omega
      exact ⟨αk, βg1, sandwich_lemma h12 h23 h1g h3g heq12 heq23⟩

/-! ### Main Theorem: Full `j = 2` Ordered Big-Block Conjecture -/

private theorem indHyp_all (n : Nat) (hn : 1 ≤ n) : IndHyp (R := R) n := by
  -- Strong induction on n
  suffices hstrong : ∀ N, ∀ m, 1 ≤ m → m ≤ N → IndHyp (R := R) m from hstrong n n hn (Nat.le_refl _)
  intro N; induction N with
  | zero => intro m hm1 hm0; omega
  | succ N' ih =>
    intro m hm1 hmN
    by_cases hle : m ≤ N'
    · exact ih m hm1 hle
    · have hm_eq : m = N' + 1 := by omega
      subst hm_eq
      cases N' with
      | zero => exact base_1
      | succ N'' =>
        cases N'' with
        | zero => exact base_2
        | succ N''' =>
          cases N''' with
          | zero => exact base_3
          | succ k => exact ind_step (k + 3) (by omega) ih

/-- **Main Theorem (Alexandersson's Ordered Big-Block Conjecture, Full `j = 2` Case):**
    For every `n ≥ 1`, `O_n(t) = O_{n, 2}(1, t)` has exact degree `⌊n/2⌋`, strictly positive
    coefficients, and `⌊n/2⌋` simple strictly negative real roots; and for every `n ≥ 2`,
    `O_n(t) <_{str} O_{n+1}(t)` (strict Obreschkoff interlacing). -/
theorem alexandersson_j2_full :
    (∀ n, 1 ≤ n →
      ∃ rs : List R,
        HasSimpleRoots (OPoly n : List R) rs ∧
        rs.length = n / 2 ∧
        (∀ c ∈ (OPoly n : List R), (0 : R) < c) ∧
        (∀ r ∈ rs, r < 0)) ∧
    (∀ n, 2 ≤ n →
      ∃ αs βs : List R, StrictInterlaces (OPoly n) αs (OPoly (n + 1)) βs) := by
  constructor
  · intro n hn
    obtain ⟨rs, hrs⟩ := (indHyp_all (R := R) n hn).O_roots
    have hlen : rs.length = n / 2 := by have := hrs.len; rw [OPoly_len n hn] at this; omega
    have hpos := OPoly_all_pos (R := R) n hn
    exact ⟨rs, hrs, hlen, hpos, hasSimpleRoots_all_neg hrs hpos⟩
  · intro n hn
    obtain ⟨αs, βs, hstr⟩ := (indHyp_all (R := R) (n + 1) (by omega)).qt_O_inter (by omega) 1 (Nat.le_refl _) (by omega)
    have h1_len : (OPoly n : List R).length = (qtPoly (n + 1) 1 : List R).length := by
      rw [qtPoly_len (n + 1) 1 (by omega) (by omega) (by omega), OPoly_len n (by omega)]; simp
    have h1_eq : ∀ x : R, evalPoly (qtPoly (n + 1) 1 : List R) x = evalPoly (OPoly n : List R) x := fun x => by
      rw [qtPoly_succ n 1 (by omega), evalPoly_add, evalPoly_polySum1]; simp [sum1R, add_zero_r]
    exact ⟨αs, βs, strictInterlaces_congr_left hstr h1_len h1_eq⟩

end MainJ2

end OrderedBigBlocks.J2
