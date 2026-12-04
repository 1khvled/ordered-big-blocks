/-
  OrderedBigBlocks/Interlacing.lean
  Complete formalization of Section 1 of `docs/proof_j2_full.md`:
    - `HasSimpleRoots p rs`: exact degree `rs.length`, positive leading coeff, strictly increasing roots.
    - `StrictInterlaces f αs g βs`: strict interlacing (`f <_{str} g`).
    - Lemma 1.1: Wronskian characterization (necessity via Lagrange sum-of-squares, sufficiency via IVT).
    - Lemma 1.2: Right cone, Left cone, and Sum of an interlacing pair.
    - Lemma 1.3: Shift / Multiplication by `t`.
    - Lemma 1.4: Sandwich Lemma.
-/
import OrderedBigBlocks.Wronskian

namespace OrderedBigBlocks.J2

open OrderedBigBlocks.RealPoly

section Interlacing
variable {R : Type} [RealField R]

/-! ### Basic list-length & coefficient helpers -/

theorem polyAdd_len_eq (a b : List R) : (polyAdd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [polyAdd]
  | cons _ _ ih => cases b with | nil => simp [polyAdd] | cons _ _ => simp [polyAdd, ih]

theorem polyAdd_getElem (a b : List R) (i : Nat) (hi : i < max a.length b.length) :
    (polyAdd a b)[i]'(by rw [polyAdd_len_eq]; exact hi) =
    (if h1 : i < a.length then a[i]'h1 else 0) + (if h2 : i < b.length then b[i]'h2 else 0) := by
  induction a generalizing b i with
  | nil =>
    simp only [polyAdd, List.length_nil, Nat.not_lt_zero, dite_false, RealField.zero_add]
    have hb : i < b.length := by simp at hi; exact hi
    simp [hb]
  | cons x xs ih =>
    cases b with
    | nil =>
      have ha : i < xs.length + 1 := by simp at hi; exact hi
      simp [polyAdd, ha, add_zero_r]
    | cons y ys =>
      cases i with
      | zero => simp [polyAdd]
      | succ i' =>
        simp only [polyAdd, List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
        exact ih ys i' (by simp at hi; omega)

theorem polySub_len_eq (a b : List R) : (polySub a b).length = max a.length b.length := by
  unfold polySub; rw [polyAdd_len_eq]; simp [polyNeg]

theorem polySub_getElem (a b : List R) (i : Nat) (hi : i < max a.length b.length) :
    (polySub a b)[i]'(by rw [polySub_len_eq]; exact hi) =
    (if h1 : i < a.length then a[i]'h1 else 0) - (if h2 : i < b.length then b[i]'h2 else 0) := by
  unfold polySub
  have hi' : i < max a.length (polyNeg b).length := by simp [polyNeg]; exact hi
  rw [polyAdd_getElem a (polyNeg b) i hi']
  have hneglen : (polyNeg b).length = b.length := List.length_map ..
  by_cases h2 : i < b.length
  · have h2' : i < (polyNeg b).length := hneglen ▸ h2
    simp only [h2, h2', dite_true]
    have hget : (polyNeg b)[i]'h2' = -(b[i]'h2) := List.getElem_map ..
    rw [hget, sub_eq_add_neg]
  · have h2' : ¬ (i < (polyNeg b).length) := fun h => h2 (hneglen ▸ h)
    simp only [h2, h2', dite_false, sub_zero_r, add_zero_r]

theorem prodLinearPoly_len_top (ls : List R) :
    ∃ (hlen : (prodLinearPoly ls).length = ls.length + 1),
      (prodLinearPoly ls)[ls.length]'(by omega) = 1 := by
  induction ls with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rest ih =>
    obtain ⟨hlen, htop⟩ := ih
    have hl : (prodLinearPoly (r :: rest)).length = rest.length + 2 := by
      simp only [prodLinearPoly, polySub_len_eq, polyMulX, List.length_cons, polyScale_len, hlen]
      omega
    refine ⟨hl, ?_⟩
    have hmax : rest.length + 1 < max (polyMulX (prodLinearPoly rest)).length (polyScale r (prodLinearPoly rest)).length := by
      simp only [polyMulX, List.length_cons, polyScale_len, hlen]; omega
    change (polySub (polyMulX (prodLinearPoly rest)) (polyScale r (prodLinearPoly rest)))[rest.length + 1]'(by rw [polySub_len_eq]; exact hmax) = 1
    rw [polySub_getElem (polyMulX (prodLinearPoly rest)) (polyScale r (prodLinearPoly rest)) (rest.length + 1) hmax]
    have h1 : rest.length + 1 < (polyMulX (prodLinearPoly rest)).length := by simp [polyMulX, hlen]
    have h2 : ¬ (rest.length + 1 < (polyScale r (prodLinearPoly rest)).length) := by rw [polyScale_len, hlen]; omega
    simp only [h1, h2, dite_true, dite_false, sub_zero_r]
    simp only [polyMulX, List.getElem_cons_succ, htop]

theorem poly_top_coeff_of_prodLinear (rs : List R) (c : R) (p : List R) (hp : p.length = rs.length + 1)
    (heq : ∀ x : R, evalPoly p x = c * prodLinear rs x) :
    p[rs.length]'(by omega) = c := by
  obtain ⟨hpl_len, hpl_top⟩ := prodLinearPoly_len_top rs
  have hsub0 : ∀ x : R, evalPoly (polySub p (polyScale c (prodLinearPoly rs))) x = 0 := fun x => by
    rw [evalPoly_sub, evalPoly_scale, evalPoly_prodLinearPoly, heq x, sub_self_r]
  have hall := poly_all_zero_of_eval_zero _ hsub0
  have hidx : rs.length < (polySub p (polyScale c (prodLinearPoly rs))).length := by
    rw [polySub_len_eq, hp, polyScale_len, hpl_len]; omega
  have hzero := hall _ (List.getElem_mem hidx)
  rw [polySub_getElem p (polyScale c (prodLinearPoly rs)) rs.length (by rw [hp, polyScale_len, hpl_len]; omega)] at hzero
  have h1 : rs.length < p.length := by omega
  have h2 : rs.length < (polyScale c (prodLinearPoly rs)).length := by rw [polyScale_len, hpl_len]; omega
  simp only [h1, h2, dite_true] at hzero
  simp only [polyScale, List.getElem_map, hpl_top, mul_one_r] at hzero
  have hadd := congrArg (fun z => z + c) hzero
  rw [sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r, RealField.zero_add] at hadd
  exact hadd

/-! ### `HasSimpleRoots` and `StrictInterlaces` -/

structure HasSimpleRoots (p : List R) (rs : List R) : Prop where
  len : p.length = rs.length + 1
  top_pos : (0 : R) < p[rs.length]'(by omega)
  inc : rs.Pairwise (· < ·)
  roots : ∀ r ∈ rs, evalPoly p r = 0

theorem HasSimpleRoots.factor {p rs : List R} (h : HasSimpleRoots p rs) :
    ∀ x : R, evalPoly p x = p[rs.length]'(by have := h.len; omega) * prodLinear rs x := by
  have hne : rs.Pairwise (· ≠ ·) :=
    h.inc.imp (fun {a b} hab (heq : a = b) => RealField.lt_irrefl a (heq ▸ hab))
  obtain ⟨c, hc⟩ := poly_factor_of_roots rs p (by have := h.len; omega) h.roots hne
  have hceq := poly_top_coeff_of_prodLinear rs c p h.len hc
  rw [hceq]
  exact hc

theorem HasSimpleRoots.sign {p rs : List R} (h : HasSimpleRoots p rs) (x : R) (k : Nat)
    (hord : ∀ i : Fin rs.length, if i.1 < k then rs[i] < x else x < rs[i]) :
    HasSign ((rs.length - k) % 2 == 0) (evalPoly p x) := by
  rw [h.factor x]
  exact hasSign_mul_pos h.top_pos (prodLinear_sign rs x k hord)

theorem HasSimpleRoots.deriv_sign {p rs : List R} (h : HasSimpleRoots p rs) (i : Nat) (hi : i < rs.length) :
    HasSign ((rs.length - 1 - i) % 2 == 0) (evalPoly (polyDeriv p) (rs[i]'hi)) := by
  let lc := p[rs.length]'(by have := h.len; omega)
  have hpeq : ∀ x : R, evalPoly p x = evalPoly (polyScale lc (prodLinearPoly rs)) x := fun x => by
    rw [h.factor x, evalPoly_scale, evalPoly_prodLinearPoly]
  rw [evalPoly_deriv_eq_of_eval_eq p (polyScale lc (prodLinearPoly rs)) hpeq (rs[i]'hi),
      evalPoly_deriv_scale, evalPoly_deriv_prodLinearPoly]
  exact hasSign_mul_pos h.top_pos (prodLinearDeriv_sign rs h.inc i hi)

theorem HasSimpleRoots.deriv_ne_zero {p rs : List R} (h : HasSimpleRoots p rs) (i : Nat) (hi : i < rs.length) :
    evalPoly (polyDeriv p) (rs[i]'hi) ≠ 0 := by
  have hs := h.deriv_sign i hi
  cases hm : ((rs.length - 1 - i) % 2 == 0) <;> rw [hm] at hs
  · exact ne_zero_of_neg hs
  · exact ne_zero_of_pos hs

/-- Strict interlacing `f <_{str} g` with root lists `αs` and `βs`. -/
def StrictInterlaces (f αs g βs : List R) : Prop :=
  HasSimpleRoots f αs ∧ HasSimpleRoots g βs ∧
  ((∃ (heq : βs.length = αs.length),
    ∀ (i : Nat) (hi : i < αs.length),
      αs[i]'hi < βs[i]'(by omega) ∧
      ∀ (hi1 : i + 1 < αs.length), βs[i]'(by omega) < αs[i + 1]'hi1) ∨
   (∃ (heq : βs.length = αs.length + 1),
    ∀ (i : Nat) (hi : i < αs.length),
      βs[i]'(by omega) < αs[i]'hi ∧ αs[i]'hi < βs[i + 1]'(by omega)))

/-! ### Large `±∞` signs for any polynomial with positive top coefficient -/

open Classical in
theorem exists_large_neg_sign (p : List R) (hp : p ≠ [])
    (htop : (0 : R) < p[p.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hp) Nat.zero_lt_one))
    (bound : R) :
    ∃ M : R, M < bound ∧ HasSign ((p.length - 1) % 2 == 0) (evalPoly p M) := by
  suffices hstrong : ∀ (q : List R) (hq : q ≠ [])
      (ht : (0 : R) < q[q.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hq) Nat.zero_lt_one)),
      (2 ≤ q.length → ∀ (B a : R), (0 : R) < B →
        ∃ M : R, M < a ∧ ∀ x : R, x < M →
          HasSign ((q.length - 1) % 2 == 0) (evalPoly q x) ∧
          (if (q.length - 1) % 2 == 0 then B < evalPoly q x else evalPoly q x < -B)) by
    by_cases hlen : 2 ≤ p.length
    · obtain ⟨M, hMb, hM⟩ := hstrong p hp htop hlen 1 bound zero_lt_one_r
      have hM1 : M - 1 < M := by
        have h := RealField.add_lt_add_left (-(1 : R)) 0 M (neg_neg_of_pos zero_lt_one_r)
        rw [add_zero_r] at h; exact h
      exact ⟨M - 1, RealField.lt_trans _ M _ hM1 hMb, (hM (M - 1) hM1).1⟩
    · cases p with
      | nil => exact False.elim (hp rfl)
      | cons c cs =>
        cases cs with
        | nil =>
          refine ⟨bound - 1, ?_, ?_⟩
          · have h := RealField.add_lt_add_left (-(1 : R)) 0 bound (neg_neg_of_pos zero_lt_one_r)
            rw [add_zero_r] at h; exact h
          · simp only [List.length_singleton, Nat.sub_self, Nat.zero_mod, beq_self_eq_true,
                       HasSign, ite_true, evalPoly_cons, evalPoly_nil, mul_zero_r, add_zero_r]
            simpa using htop
        | cons _ _ => simp at hlen
  intro q
  induction q with
  | nil => intro hq; exact False.elim (hq rfl)
  | cons c cs ih =>
    intro hq ht hlen B a hB
    cases cs with
    | nil => simp at hlen
    | cons d ds =>
      cases ds with
      | nil =>
        have hd : (0 : R) < d := by simpa using ht
        let target := (-(B + c)) * RealField.inv d
        let M := if a < target then a else target
        have hMa : M < a ∨ M = a := by
          by_cases h : a < target
          · simp [M, h]
          · rcases RealField.lt_total a target with h1 | h1 | h1
            · exact False.elim (h h1)
            · simp [M, h1]
            · simp [M, h]; exact Or.inl h1
        have hM1 : M - 1 < a := by
          have hlt : M - 1 < M := by
            have h := RealField.add_lt_add_left (-(1 : R)) 0 M (neg_neg_of_pos zero_lt_one_r)
            rw [add_zero_r] at h; exact h
          rcases hMa with h1 | h1
          · exact RealField.lt_trans _ M _ hlt h1
          · rw [← h1]; exact hlt
        refine ⟨M - 1, hM1, fun x hx => ?_⟩
        have hx_tgt : x < target := by
          have hMt : M < target ∨ M = target := by
            by_cases h : a < target
            · simp [M, h]
            · simp [M, h]
          have hM1M : M - 1 < M := by
            have h := RealField.add_lt_add_left (-(1 : R)) 0 M (neg_neg_of_pos zero_lt_one_r)
            rw [add_zero_r] at h; exact h
          have hxM := RealField.lt_trans x (M - 1) M hx hM1M
          rcases hMt with h1 | h1
          · exact RealField.lt_trans x M target hxM h1
          · rw [h1] at hxM; exact hxM
        have hdx : x * d < -(B + c) := by
          have hmul := RealField.mul_pos d (target - x) hd (sub_pos_of_lt hx_tgt)
          rw [mul_sub_r] at hmul
          have hdt : d * target = -(B + c) := by
            change d * ((-(B + c)) * RealField.inv d) = -(B + c)
            rw [RealField.mul_comm d, RealField.mul_assoc, RealField.mul_comm (RealField.inv d) d,
                RealField.mul_inv_cancel d (ne_zero_of_pos hd), mul_one_r]
          rw [hdt, RealField.mul_comm d x] at hmul
          have h1 := add_lt_add_right_r (x * d) hmul
          rw [RealField.zero_add, sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r] at h1
          exact h1
        have hval : evalPoly [c, d] x < -B := by
          change c + x * (d + x * 0) < -B
          rw [mul_zero_r, add_zero_r]
          have h1 := RealField.add_lt_add_left (x * d) (-(B + c)) c hdx
          rw [neg_add_r, RealField.add_comm (-B) (-c), ← RealField.add_assoc, add_right_neg_r,
              RealField.zero_add] at h1
          exact h1
        simp only [List.length_cons, List.length_nil]
        change HasSign false (evalPoly [c, d] x) ∧ evalPoly [c, d] x < -B
        exact ⟨RealField.lt_trans _ (-B) 0 hval (neg_neg_of_pos hB), hval⟩
      | cons e es =>
        have hcs_ne : d :: e :: es ≠ [] := List.cons_ne_nil _ _
        have hcs_top : (0 : R) < (d :: e :: es)[(d :: e :: es).length - 1]'(by simp) := by simpa using ht
        let absC : R := if (0 : R) < c then c else -c
        have habsC_ge : c < absC + 1 ∧ -(absC + 1) < c := by
          by_cases hc : (0 : R) < c
          · simp only [absC, hc, ite_true]
            refine ⟨?_, ?_⟩
            · have h := RealField.add_lt_add_left (0 : R) 1 c zero_lt_one_r; rw [add_zero_r] at h; exact h
            · exact RealField.lt_trans (-(c + 1)) 0 c (neg_neg_of_pos (add_pos_r hc zero_lt_one_r)) hc
          · simp only [absC, hc, ite_false]
            have hc_le : c < 0 ∨ c = 0 := by
              rcases RealField.lt_total (0 : R) c with h1 | h1 | h1
              · exact False.elim (hc h1)
              · exact Or.inr h1.symm
              · exact Or.inl h1
            have hneg_ge : (0 : R) < -c + 1 := by
              rcases hc_le with h1 | rfl
              · exact add_pos_r (neg_pos_of_neg h1) zero_lt_one_r
              · rw [neg_zero_r, RealField.zero_add]; exact zero_lt_one_r
            refine ⟨?_, ?_⟩
            · rcases hc_le with h1 | rfl
              · exact RealField.lt_trans c 0 (-c + 1) h1 hneg_ge
              · exact hneg_ge
            · have h1 := RealField.add_lt_add_left (0 : R) 1 (-c) zero_lt_one_r
              rw [add_zero_r] at h1
              have h2 := neg_lt_neg_r h1; rw [neg_neg_r] at h2; exact h2
        have hB' : (0 : R) < B + (absC + 1) := by
          have habs_nn : (0 : R) < absC + 1 := by
            by_cases hc : (0 : R) < c
            · simp only [absC, hc, ite_true]; exact add_pos_r hc zero_lt_one_r
            · simp only [absC, hc, ite_false]
              rcases RealField.lt_total (0 : R) c with h1 | h1 | h1
              · exact False.elim (hc h1)
              · rw [← h1, neg_zero_r, RealField.zero_add]; exact zero_lt_one_r
              · exact add_pos_r (neg_pos_of_neg h1) zero_lt_one_r
          exact add_pos_r hB habs_nn
        let a' := if a < -(1 : R) then a else -(1 : R)
        obtain ⟨M, hMa', hM⟩ := ih hcs_ne hcs_top (by simp) (B + (absC + 1)) a' hB'
        have hMa : M < a := by
          by_cases h : a < -(1 : R)
          · simp only [a', h, ite_true] at hMa'; exact hMa'
          · simp only [a', h, ite_false] at hMa'
            rcases RealField.lt_total a (-(1 : R)) with h1 | h1 | h1
            · exact False.elim (h h1)
            · rw [h1]; exact hMa'
            · exact RealField.lt_trans M (-1) a hMa' h1
        have hM_neg1 : M < -(1 : R) := by
          by_cases h : a < -(1 : R)
          · simp only [a', h, ite_true] at hMa'; exact RealField.lt_trans M a (-1) hMa' h
          · simp only [a', h, ite_false] at hMa'; exact hMa'
        refine ⟨M, hMa, fun x hx => ?_⟩
        have hx_neg1 : x < -(1 : R) := RealField.lt_trans x M (-1) hx hM_neg1
        have ⟨_, hmag_cs⟩ := hM x hx
        have hmod : (((c :: d :: e :: es).length - 1) % 2 == 0) =
                    !(((d :: e :: es).length - 1) % 2 == 0) := by
          simp only [List.length_cons, Nat.add_sub_cancel]
          have hlt : (es.length + 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          cases hm : (es.length + 1) % 2 with
          | zero =>
            have h1 : (es.length + 1 + 1) % 2 = 1 := by omega
            simp [h1]
          | succ k =>
            have hk : k = 0 := by omega
            subst hk
            have h1 : (es.length + 1 + 1) % 2 = 0 := by omega
            simp [h1]
        rw [hmod, evalPoly_cons]
        cases hcs_s : (((d :: e :: es).length - 1) % 2 == 0)
        · rw [hcs_s] at hmag_cs; simp only [Bool.false_eq_true, ite_false] at hmag_cs
          have hlt1 : (1 : R) < -x := by have h2 := neg_lt_neg_r hx_neg1; rw [neg_neg_r] at h2; exact h2
          have hpos_nx : (0 : R) < -x := RealField.lt_trans 0 1 (-x) zero_lt_one_r hlt1
          have hlt2 : B + (absC + 1) < -evalPoly (d :: e :: es) x := by
            have h2 := neg_lt_neg_r hmag_cs; rw [neg_neg_r] at h2; exact h2
          have hprod : B + (absC + 1) < x * evalPoly (d :: e :: es) x := by
            have step1 : (1 : R) * (B + (absC + 1)) < (-x) * (B + (absC + 1)) := by
              have hm := RealField.mul_pos (-x - 1) (B + (absC + 1)) (sub_pos_of_lt hlt1) hB'
              rw [sub_mul_r, RealField.one_mul] at hm
              have ha := add_lt_add_right_r (B + (absC + 1)) hm
              rw [RealField.zero_add, sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r] at ha
              rw [RealField.one_mul]; exact ha
            have step2 : (-x) * (B + (absC + 1)) < (-x) * (-evalPoly (d :: e :: es) x) := by
              have hm := RealField.mul_pos (-x) _ hpos_nx (sub_pos_of_lt hlt2)
              rw [mul_sub_r] at hm
              have ha := add_lt_add_right_r ((-x) * (B + (absC + 1))) hm
              rw [RealField.zero_add, sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r] at ha
              exact ha
            have h3 := RealField.lt_trans _ _ _ step1 step2
            rw [RealField.one_mul, neg_mul_r, mul_neg_r, neg_neg_r] at h3; exact h3
          have htot : B < c + x * evalPoly (d :: e :: es) x := by
            have h1 := RealField.add_lt_add_left (B + (absC + 1)) (x * evalPoly (d :: e :: es) x) c hprod
            have h2 := add_lt_add_right_r (B + (absC + 1)) habsC_ge.2
            have h3 : -(absC + 1) + (B + (absC + 1)) = B := by
              rw [RealField.add_comm B (absC + 1), ← RealField.add_assoc, RealField.add_left_neg, RealField.zero_add]
            rw [h3] at h2; exact RealField.lt_trans B _ _ h2 h1
          simp only [Bool.not_false, HasSign, ite_true]
          exact ⟨RealField.lt_trans 0 B _ hB htot, htot⟩
        · rw [hcs_s] at hmag_cs; simp only [ite_true] at hmag_cs
          have hlt1 : (1 : R) < -x := by have h2 := neg_lt_neg_r hx_neg1; rw [neg_neg_r] at h2; exact h2
          have hpos_nx : (0 : R) < -x := RealField.lt_trans 0 1 (-x) zero_lt_one_r hlt1
          have hprod : x * evalPoly (d :: e :: es) x < -(B + (absC + 1)) := by
            have step1 : B + (absC + 1) < (-x) * (B + (absC + 1)) := by
              have hm := RealField.mul_pos (-x - 1) (B + (absC + 1)) (sub_pos_of_lt hlt1) hB'
              rw [sub_mul_r, RealField.one_mul] at hm
              have ha := add_lt_add_right_r (B + (absC + 1)) hm
              rw [RealField.zero_add, sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r] at ha
              exact ha
            have step2 : (-x) * (B + (absC + 1)) < (-x) * evalPoly (d :: e :: es) x := by
              have hm := RealField.mul_pos (-x) _ hpos_nx (sub_pos_of_lt hmag_cs)
              rw [mul_sub_r] at hm
              have ha := add_lt_add_right_r ((-x) * (B + (absC + 1))) hm
              rw [RealField.zero_add, sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r] at ha
              exact ha
            have h3 := RealField.lt_trans _ _ _ step1 step2
            rw [neg_mul_r] at h3
            have h4 := neg_lt_neg_r h3; rw [neg_neg_r] at h4; exact h4
          have htot : c + x * evalPoly (d :: e :: es) x < -B := by
            have h1 := RealField.add_lt_add_left (x * evalPoly (d :: e :: es) x) (-(B + (absC + 1))) c hprod
            have h2 := add_lt_add_right_r (-(B + (absC + 1))) habsC_ge.1
            have h3 : (absC + 1) + (-(B + (absC + 1))) = -B := by
              rw [neg_add_r, RealField.add_comm (-B) (-(absC + 1)), ← RealField.add_assoc,
                  add_right_neg_r, RealField.zero_add]
            rw [h3] at h2; exact RealField.lt_trans _ _ (-B) h1 h2
          simp only [Bool.not_true, HasSign, Bool.false_eq_true, ite_false]
          exact ⟨RealField.lt_trans _ (-B) 0 htot (neg_neg_of_pos hB), htot⟩

private def polySubstNegAux : Bool → List R → List R
  | _, [] => []
  | true, c :: cs => c :: polySubstNegAux false cs
  | false, c :: cs => (-c) :: polySubstNegAux true cs

private theorem polySubstNegAux_len (b : Bool) (p : List R) : (polySubstNegAux b p).length = p.length := by
  induction p generalizing b with | nil => rfl | cons _ _ ih => cases b <;> simp [polySubstNegAux, ih]

private theorem evalPoly_substNegAux (b : Bool) (p : List R) (x : R) :
    evalPoly (polySubstNegAux b p) x = if b then evalPoly p (-x) else -evalPoly p (-x) := by
  induction p generalizing b with
  | nil => cases b <;> simp [polySubstNegAux, evalPoly_nil, neg_zero_r]
  | cons c cs ih =>
    cases b with
    | true =>
      change c + x * evalPoly (polySubstNegAux false cs) x = c + (-x) * evalPoly cs (-x)
      rw [ih false]; simp only [Bool.false_eq_true, ite_false, mul_neg_r, neg_mul_r]
    | false =>
      change (-c) + x * evalPoly (polySubstNegAux true cs) x = -(c + (-x) * evalPoly cs (-x))
      rw [ih true]; simp only [ite_true, neg_add_r, neg_mul_r, neg_neg_r]

theorem exists_large_pos_sign (p : List R) (hp : p ≠ [])
    (htop : (0 : R) < p[p.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hp) Nat.zero_lt_one))
    (bound : R) :
    ∃ M : R, bound < M ∧ (0 : R) < evalPoly p M := by
  have hget : ∀ (b : Bool) (q : List R) (i : Nat) (hi : i < q.length),
      (polySubstNegAux b q)[i]'(by rw [polySubstNegAux_len]; exact hi) =
      if (b == (i % 2 == 0)) then q[i]'hi else -(q[i]'hi) := by
    intro b q; induction q generalizing b with
    | nil => intro i hi; cases hi
    | cons c cs ih =>
      intro i hi; cases i with
      | zero => cases b <;> simp [polySubstNegAux]
      | succ i' =>
        have hi' : i' < cs.length := by simp at hi; omega
        have hfl : ((i' + 1) % 2 == 0) = !(i' % 2 == 0) := by
          have hlt : i' % 2 < 2 := Nat.mod_lt _ (by omega)
          cases hm : i' % 2 with
          | zero =>
            have h1 : (i' + 1) % 2 = 1 := by omega
            simp [h1]
          | succ k =>
            have hk : k = 0 := by omega
            subst hk
            have h1 : (i' + 1) % 2 = 0 := by omega
            simp [h1]
        cases b with
        | true => simp only [polySubstNegAux, List.getElem_cons_succ, hfl]; rw [ih false i' hi']; cases (i' % 2 == 0) <;> simp
        | false => simp only [polySubstNegAux, List.getElem_cons_succ, hfl]; rw [ih true i' hi']; cases (i' % 2 == 0) <;> simp
  let b0 := ((p.length - 1) % 2 == 0)
  let q := polySubstNegAux b0 p
  have hq_len : q.length = p.length := polySubstNegAux_len b0 p
  have hq_ne : q ≠ [] := by intro h0; rw [h0] at hq_len; exact hp (List.eq_nil_of_length_eq_zero hq_len.symm)
  have hq_top : (0 : R) < q[q.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hq_ne) Nat.zero_lt_one) := by
    have hidx : p.length - 1 < p.length := Nat.sub_lt (List.length_pos_iff.mpr hp) Nat.zero_lt_one
    have hg := hget b0 p (p.length - 1) hidx
    have hge : q[q.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hq_ne) Nat.zero_lt_one) =
               q[p.length - 1]'(by omega) := by simp [hq_len]
    rw [hge]; change (0 : R) < (polySubstNegAux b0 p)[p.length - 1]'_; rw [hg]
    simp only [b0, beq_self_eq_true, ite_true]; exact htop
  obtain ⟨N, hNb, hNsign⟩ := exists_large_neg_sign q hq_ne hq_top (-bound)
  refine ⟨-N, ?_, ?_⟩
  · have h := neg_lt_neg_r hNb; rw [neg_neg_r] at h; exact h
  · rw [hq_len, evalPoly_substNegAux] at hNsign
    change HasSign b0 (if b0 then evalPoly p (-N) else -evalPoly p (-N)) at hNsign
    cases hm : b0
    · rw [hm] at hNsign; simp only [HasSign, Bool.false_eq_true, ite_false] at hNsign
      have hpos := neg_pos_of_neg hNsign; rw [neg_neg_r] at hpos; exact hpos
    · rw [hm] at hNsign; simp only [HasSign, ite_true] at hNsign; exact hNsign

/-! ### Lemma 1.1(1): Necessity of Wronskian Positivity via Lagrange Sum-of-Squares -/

theorem prodLinear_eraseIdx (αs : List R) :
    ∀ (k : Nat) (hk : k < αs.length) (x : R),
      (x - αs[k]'hk) * prodLinear (αs.eraseIdx k) x = prodLinear αs x := by
  induction αs with
  | nil => intro k hk; cases hk
  | cons a rest ih =>
    intro k hk x
    cases k with
    | zero => rfl
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      change (x - rest[k']'hk') * ((x - a) * prodLinear (rest.eraseIdx k') x) = (x - a) * prodLinear rest x
      rw [← RealField.mul_assoc, RealField.mul_comm (x - rest[k']'hk') (x - a),
          RealField.mul_assoc, ih k' hk' x]

theorem prodLinear_eraseIdx_at_root (αs : List R) :
    ∀ (k : Nat) (hk : k < αs.length),
      prodLinear (αs.eraseIdx k) (αs[k]'hk) = prodLinearDeriv αs (αs[k]'hk) := by
  induction αs with
  | nil => intro k hk; cases hk
  | cons a rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, List.eraseIdx_cons_zero, prodLinearDeriv,
                 sub_self_r, zero_mul_r, add_zero_r]
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      change (rest[k']'hk' - a) * prodLinear (rest.eraseIdx k') (rest[k']'hk') =
             prodLinear rest (rest[k']'hk') + (rest[k']'hk' - a) * prodLinearDeriv rest (rest[k']'hk')
      have hprod0 : prodLinear rest (rest[k']'hk') = 0 := by
        rw [← prodLinear_eraseIdx rest k' hk' (rest[k']'hk'), sub_self_r, zero_mul_r]
      rw [hprod0, RealField.zero_add, ih k' hk']

theorem prodLinear_eraseIdx_at_other (αs : List R) :
    ∀ (k j : Nat) (hk : k < αs.length) (hj : j < αs.length), j ≠ k →
      prodLinear (αs.eraseIdx k) (αs[j]'hj) = 0 := by
  induction αs with
  | nil => intro k _ hk; cases hk
  | cons a rest ih =>
    intro k j hk hj hne
    cases k with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j' =>
        have hj' : j' < rest.length := by simp at hj; omega
        simp only [List.eraseIdx_cons_zero, List.getElem_cons_succ]
        rw [← prodLinear_eraseIdx rest j' hj' (rest[j']'hj'), sub_self_r, zero_mul_r]
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      cases j with
      | zero =>
        simp only [List.eraseIdx_cons_succ, List.getElem_cons_zero]
        change (a - a) * prodLinear (rest.eraseIdx k') a = 0
        rw [sub_self_r, zero_mul_r]
      | succ j' =>
        have hj' : j' < rest.length := by simp at hj; omega
        simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ]
        change (rest[j']'hj' - a) * prodLinear (rest.eraseIdx k') (rest[j']'hj') = 0
        rw [ih k' j' hk' hj' (by omega), mul_zero_r]

theorem wronskian_factor_linear (r : R) (q : List R) (x : R) :
    evalPoly (polyWronskian q (polySub (polyMulX q) (polyScale r q))) x =
    -(evalPoly q x * evalPoly q x) := by
  rw [evalPoly_wronskian, evalPoly_sub, evalPoly_mulX, evalPoly_scale,
      evalPoly_deriv_linear_mul, ← sub_mul_r, RealField.left_distrib]
  let Q := evalPoly q x
  let Q' := evalPoly (polyDeriv q) x
  let D := x - r
  change Q' * (D * Q) - (Q * Q + Q * (D * Q')) = -(Q * Q)
  have hcomm : Q' * (D * Q) = Q * (D * Q') := by
    rw [← RealField.mul_assoc Q' D Q, RealField.mul_comm Q' D, RealField.mul_assoc D Q' Q,
        RealField.mul_comm Q' Q, ← RealField.mul_assoc D Q Q', RealField.mul_comm D Q, RealField.mul_assoc]
  rw [hcomm, sub_eq_add_neg, neg_add_r, RealField.add_comm (-(Q * Q)), ← RealField.add_assoc,
      add_right_neg_r, RealField.zero_add]

theorem wronskian_mulX_self (f : List R) (x : R) :
    evalPoly (polyWronskian (polyMulX f) f) x = evalPoly f x * evalPoly f x := by
  rw [evalPoly_wronskian, evalPoly_mulX, evalPoly_deriv_mulX, right_distrib_r]
  have hcomm : (x * evalPoly (polyDeriv f) x) * evalPoly f x =
               (x * evalPoly f x) * evalPoly (polyDeriv f) x := by
    rw [RealField.mul_assoc, RealField.mul_comm (evalPoly (polyDeriv f) x) (evalPoly f x),
        ← RealField.mul_assoc]
  rw [hcomm, sub_eq_add_neg, RealField.add_assoc, add_right_neg_r, add_zero_r]

theorem wronskian_self (f : List R) (x : R) :
    evalPoly (polyWronskian f f) x = 0 := by
  rw [evalPoly_wronskian, RealField.mul_comm (evalPoly f x), sub_self_r]

theorem wronskian_add_left (a b f : List R) (x : R) :
    evalPoly (polyWronskian (polyAdd a b) f) x =
    evalPoly (polyWronskian a f) x + evalPoly (polyWronskian b f) x := by
  rw [evalPoly_wronskian, evalPoly_wronskian, evalPoly_wronskian,
      evalPoly_deriv_add, evalPoly_add, right_distrib_r, right_distrib_r]
  let A1 := evalPoly (polyDeriv a) x * evalPoly f x
  let B1 := evalPoly (polyDeriv b) x * evalPoly f x
  let A2 := evalPoly a x * evalPoly (polyDeriv f) x
  let B2 := evalPoly b x * evalPoly (polyDeriv f) x
  change (A1 + B1) - (A2 + B2) = (A1 - A2) + (B1 - B2)
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_r,
      RealField.add_assoc A1 B1 ((-A2) + (-B2)), ← RealField.add_assoc B1 (-A2) (-B2),
      RealField.add_comm B1 (-A2), RealField.add_assoc (-A2) B1 (-B2),
      ← RealField.add_assoc A1 (-A2) (B1 + (-B2))]

theorem wronskian_scale_left (c : R) (a f : List R) (x : R) :
    evalPoly (polyWronskian (polyScale c a) f) x = c * evalPoly (polyWronskian a f) x := by
  rw [evalPoly_wronskian, evalPoly_wronskian, evalPoly_deriv_scale, evalPoly_scale,
      mul_sub_r, RealField.mul_assoc, RealField.mul_assoc]

/-- Helper: sum of a list of polynomials `polySum ps`. -/
def polySum : List (List R) → List R
  | [] => []
  | p :: ps => polyAdd p (polySum ps)

theorem evalPoly_polySum (ps : List (List R)) (x : R) :
    evalPoly (polySum ps) x = (ps.map (fun p => evalPoly p x)).foldr (· + ·) 0 := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [polySum, evalPoly_add, ih]

theorem polySum_len_le (ps : List (List R)) (bound : Nat) (h : ∀ p ∈ ps, p.length ≤ bound) :
    (polySum ps).length ≤ bound := by
  induction ps with
  | nil => simp [polySum]
  | cons p rest ih =>
    simp only [polySum, polyAdd_len_eq]
    have h1 := h p (List.Mem.head _)
    have h2 := ih (fun q hq => h q (List.Mem.tail _ hq))
    omega

theorem wronskian_polySum_left (ps : List (List R)) (f : List R) (x : R) :
    evalPoly (polyWronskian (polySum ps) f) x =
    (ps.map (fun p => evalPoly (polyWronskian p f) x)).foldr (· + ·) 0 := by
  induction ps with
  | nil => simp [polySum, evalPoly_wronskian, polyDeriv, evalPoly_nil, zero_mul_r, sub_self_r]
  | cons p rest ih => simp [polySum, wronskian_add_left, ih]

theorem foldr_add_nonneg (xs : List R) (h : ∀ y ∈ xs, (0 : R) < y ∨ y = 0) :
    (0 : R) < xs.foldr (· + ·) 0 ∨ xs.foldr (· + ·) 0 = 0 := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons a rest ih =>
    rcases h a (List.Mem.head _) with ha | rfl <;>
    rcases ih (fun y hy => h y (List.Mem.tail _ hy)) with hr | hr
    · exact Or.inl (add_pos_r ha hr)
    · simp only [List.foldr_cons, hr, add_zero_r]; exact Or.inl ha
    · simp only [List.foldr_cons, RealField.zero_add]; exact Or.inl hr
    · simp only [List.foldr_cons, hr]; rw [RealField.zero_add]; exact Or.inr rfl

theorem foldr_add_pos_of_mem_pos (xs : List R)
    (hnn : ∀ y ∈ xs, (0 : R) < y ∨ y = 0)
    (hpos : ∃ y ∈ xs, (0 : R) < y) :
    (0 : R) < xs.foldr (· + ·) 0 := by
  induction xs with
  | nil => obtain ⟨_, h, _⟩ := hpos; cases h
  | cons a rest ih =>
    obtain ⟨y, hy, hy_pos⟩ := hpos
    rcases List.mem_cons.mp hy with rfl | hy'
    · rcases foldr_add_nonneg rest (fun z hz => hnn z (List.Mem.tail _ hz)) with hr | hr
      · exact add_pos_r hy_pos hr
      · simp only [List.foldr_cons, hr, add_zero_r]; exact hy_pos
    · have hr := ih (fun z hz => hnn z (List.Mem.tail _ hz)) ⟨y, hy', hy_pos⟩
      rcases hnn a (List.Mem.head _) with ha | rfl
      · exact add_pos_r ha hr
      · simp only [List.foldr_cons, RealField.zero_add]; exact hr

/-- **Lemma 1.1(1) (Necessity):** If `f <_{str} g` and `deg g ≥ 1`, then `W(g, f)(x) > 0` for all `x : R`.
    (And without `deg g ≥ 1`, `W(g, f)(x) ≥ 0` for all `x : R`.) -/
theorem wronskian_pos_of_strictInterlaces {f αs g βs : List R}
    (h : StrictInterlaces f αs g βs) (hg_pos : 0 < βs.length) :
    ∀ x : R, (0 : R) < evalPoly (polyWronskian g f) x := by
  obtain ⟨hf, hg, hord⟩ := h
  let lcf := f[αs.length]'(by have := hf.len; omega)
  let lcg := g[βs.length]'(by have := hg.len; omega)
  have hlcf_pos : (0 : R) < lcf := hf.top_pos
  have hlcg_pos : (0 : R) < lcg := hg.top_pos
  have hlcf_ne : lcf ≠ 0 := ne_zero_of_pos hlcf_pos
  -- Case αs = []: deg f = 0, deg g = 1 => f = [lcf], g = [g0, lcg], W(g, f) = lcg * lcf > 0!
  by_cases hα : αs = []
  · intro x
    have hα0 : αs.length = 0 := by simp [hα]
    have hflen : f.length = 1 := by have := hf.len; omega
    have hglen : g.length = 2 := by
      have := hg.len; rcases hord with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
    cases f with
    | nil => simp at hflen
    | cons f0 fs =>
      cases fs with
      | cons _ _ => simp at hflen
      | nil =>
        cases g with
        | nil => simp at hglen
        | cons g0 gs =>
          cases gs with
          | nil => simp at hglen
          | cons g1 gs2 =>
            cases gs2 with
            | cons _ _ => simp at hglen
            | nil =>
              have hf0 : (0 : R) < f0 := by simpa [lcf, hα0] using hlcf_pos
              have hg1 : (0 : R) < g1 := by
                have hb1 : βs.length = 1 := by have := hg.len; simp at this; omega
                simpa [lcg, hb1] using hlcg_pos
              rw [evalPoly_wronskian]
              change ((1 : R) * g1 + x * 0) * (f0 + x * 0) - (g0 + x * (g1 + x * 0)) * 0 > 0
              rw [RealField.one_mul, mul_zero_r, add_zero_r, add_zero_r, mul_zero_r, sub_zero_r]
              exact RealField.mul_pos g1 f0 hg1 hf0
  · have hα_pos : 0 < αs.length := List.length_pos_iff.mpr hα
    -- Step 1: For each k < αs.length, g(αs[k]) and f'(αs[k]) have OPPOSITE signs!
    -- Specifically, sign(f'(αs[k])) = (-1)^{d - 1 - k} and sign(g(αs[k])) = (-1)^{d - k}!
    have hg_at_α : ∀ (k : Nat) (hk : k < αs.length),
        HasSign (!((αs.length - 1 - k) % 2 == 0)) (evalPoly g (αs[k]'hk)) := by
      intro k hk
      rcases hord with ⟨heq, hstep⟩ | ⟨heq, hstep⟩
      · -- βs.length = αs.length: α_0 < β_0 < α_1 < β_1 < ... < α_{d-1} < β_{d-1}
        -- At α_k, k roots of βs are < α_k and d - k are > α_k!
        have hord_g : ∀ i : Fin βs.length, if i.1 < k then βs[i] < αs[k]'hk else αs[k]'hk < βs[i] := by
          intro ⟨iv, hiv⟩
          by_cases hik : iv < k
          · simp only [hik, ite_true]
            have h2 := (hstep iv (by omega)).2 (by omega)
            by_cases hieq : iv + 1 = k
            · subst hieq; exact h2
            · exact RealField.lt_trans _ (αs[iv + 1]'(by omega)) _ h2
                (List.pairwise_iff_getElem.mp hf.inc (iv + 1) k (by omega) hk (by omega))
          · simp only [hik, ite_false]
            have h1 := (hstep k hk).1
            by_cases hieq : k = iv
            · subst hieq; exact h1
            · exact RealField.lt_trans _ (βs[k]'(by omega)) _ h1
                (List.pairwise_iff_getElem.mp hg.inc k iv (by omega) hiv (by omega))
        have hs := hg.sign (αs[k]'hk) k hord_g
        have hfl : ((βs.length - k) % 2 == 0) = !((αs.length - 1 - k) % 2 == 0) := by
          have hdiff : βs.length - k = (αs.length - 1 - k) + 1 := by omega
          rw [hdiff]
          have hlt : (αs.length - 1 - k) % 2 < 2 := Nat.mod_lt _ (by omega)
          cases hm : (αs.length - 1 - k) % 2 with
          | zero =>
            have h1 : (αs.length - 1 - k + 1) % 2 = 1 := by omega
            simp [h1]
          | succ m =>
            have hm' : m = 0 := by omega
            subst hm'
            have h1 : (αs.length - 1 - k + 1) % 2 = 0 := by omega
            simp [h1]
        rw [hfl] at hs; exact hs
      · -- βs.length = αs.length + 1: β_0 < α_0 < β_1 < α_1 < ... < α_{d-1} < β_d
        -- At α_k, k + 1 roots of βs are < α_k and d - k are > α_k!
        have hord_g : ∀ i : Fin βs.length, if i.1 < k + 1 then βs[i] < αs[k]'hk else αs[k]'hk < βs[i] := by
          intro ⟨iv, hiv⟩
          by_cases hik : iv < k + 1
          · simp only [hik, ite_true]
            have h1 := (hstep k hk).1
            by_cases hieq : iv = k
            · subst hieq; exact h1
            · exact RealField.lt_trans _ (βs[k]'(by omega)) _
                (List.pairwise_iff_getElem.mp hg.inc iv k hiv (by omega) (by omega)) h1
          · simp only [hik, ite_false]
            have h2 := (hstep k hk).2
            by_cases hieq : k + 1 = iv
            · subst hieq; exact h2
            · exact RealField.lt_trans _ (βs[k + 1]'(by omega)) _ h2
                (List.pairwise_iff_getElem.mp hg.inc (k + 1) iv (by omega) hiv (by omega))
        have hs := hg.sign (αs[k]'hk) (k + 1) hord_g
        have hfl : ((βs.length - (k + 1)) % 2 == 0) = !((αs.length - 1 - k) % 2 == 0) := by
          have hdiff : βs.length - (k + 1) = (αs.length - 1 - k) + 1 := by omega
          rw [hdiff]
          have hlt : (αs.length - 1 - k) % 2 < 2 := Nat.mod_lt _ (by omega)
          cases hm : (αs.length - 1 - k) % 2 with
          | zero =>
            have h1 : (αs.length - 1 - k + 1) % 2 = 1 := by omega
            simp [h1]
          | succ m =>
            have hm' : m = 0 := by omega
            subst hm'
            have h1 : (αs.length - 1 - k + 1) % 2 = 0 := by omega
            simp [h1]
        rw [hfl] at hs; exact hs
    -- Step 2: Lagrange interpolation for g(x) = (c * x + c0) * f(x) + sum_k r_k * f_k(x),
    -- where f_k(x) = lcf * prodLinear (αs.eraseIdx k) x, r_k = g(α_k) / f'(α_k) < 0!
    let c : R := if βs.length = αs.length + 1 then lcg * RealField.inv lcf else 0
    have hc_nn : (0 : R) < c ∨ c = 0 := by
      by_cases h1 : βs.length = αs.length + 1
      · simp only [c, h1, ite_true]
        left
        have hinv : (0 : R) < RealField.inv lcf := by
          rcases RealField.lt_total (0 : R) (RealField.inv lcf) with h | h | h
          · exact h
          · exfalso; have hm := RealField.mul_inv_cancel lcf hlcf_ne; rw [← h, mul_zero_r] at hm; exact RealField.zero_ne_one hm
          · exfalso; have hn := mul_neg_of_pos_of_neg hlcf_pos h; rw [RealField.mul_inv_cancel lcf hlcf_ne] at hn
            exact RealField.lt_irrefl 0 (RealField.lt_trans 0 1 0 zero_lt_one_r hn)
        exact RealField.mul_pos lcg _ hlcg_pos hinv
      · right; simp [c, h1]
    -- Build Lagrange term polynomials: for k < αs.length,
    --   fk k := polyScale lcf (prodLinearPoly (αs.eraseIdx k))
    --   rk k := evalPoly g (αs[k]) * RealField.inv (evalPoly (polyDeriv f) (αs[k]))
    let fk (k : Nat) : List R := polyScale lcf (prodLinearPoly (αs.eraseIdx k))
    let rk (k : Nat) : R :=
      if hk : k < αs.length then
        evalPoly g (αs[k]'hk) * RealField.inv (evalPoly (polyDeriv f) (αs[k]'hk))
      else 0
    have hrk_neg : ∀ (k : Nat) (hk : k < αs.length), rk k < 0 := by
      intro k hk
      simp only [rk, hk, dite_true]
      have hg_s := hg_at_α k hk
      have hdf_s := hf.deriv_sign k hk
      have hdf_ne := hf.deriv_ne_zero k hk
      cases hm : ((αs.length - 1 - k) % 2 == 0) <;> rw [hm] at hg_s hdf_s
      · -- hdf < 0, hg > 0 => inv(hdf) < 0 => hg * inv(hdf) < 0
        have hinv : RealField.inv (evalPoly (polyDeriv f) (αs[k]'hk)) < 0 := by
          rcases RealField.lt_total (RealField.inv (evalPoly (polyDeriv f) (αs[k]'hk))) 0 with h | h | h
          · exact h
          · exfalso; have hm := RealField.mul_inv_cancel _ hdf_ne; rw [h, mul_zero_r] at hm; exact RealField.zero_ne_one hm
          · exfalso; have hn := mul_neg_of_neg_of_pos hdf_s h; rw [RealField.mul_inv_cancel _ hdf_ne] at hn
            exact RealField.lt_irrefl 0 (RealField.lt_trans 0 1 0 zero_lt_one_r hn)
        exact mul_neg_of_pos_of_neg hg_s hinv
      · -- hdf > 0, hg < 0 => inv(hdf) > 0 => hg * inv(hdf) < 0
        have hinv : (0 : R) < RealField.inv (evalPoly (polyDeriv f) (αs[k]'hk)) := by
          rcases RealField.lt_total 0 (RealField.inv (evalPoly (polyDeriv f) (αs[k]'hk))) with h | h | h
          · exact h
          · exfalso; have hm := RealField.mul_inv_cancel _ hdf_ne; rw [← h, mul_zero_r] at hm; exact RealField.zero_ne_one hm
          · exfalso; have hn := mul_neg_of_pos_of_neg hdf_s h; rw [RealField.mul_inv_cancel _ hdf_ne] at hn
            exact RealField.lt_irrefl 0 (RealField.lt_trans 0 1 0 zero_lt_one_r hn)
        exact mul_neg_of_neg_of_pos hg_s hinv
    let lagTerms : List (List R) := (List.range αs.length).map (fun k => polyScale (rk k) (fk k))
    let lagPoly : List R := polySum lagTerms
    -- Check lagPoly agrees with g at every root αs[j] of f!
    have hlag_at_α : ∀ (j : Nat) (hj : j < αs.length), evalPoly lagPoly (αs[j]'hj) = evalPoly g (αs[j]'hj) := by
      intro j hj
      rw [evalPoly_polySum]
      -- Show foldr sum of (range m).map (fun k => evalPoly (rk k * fk k) (αs[j])) = if j < m then g(αs[j]) else 0
      suffices hsum : ∀ (m : Nat), m ≤ αs.length →
          ((List.range m).map (fun k => evalPoly (polyScale (rk k) (fk k)) (αs[j]'hj))).foldr (· + ·) 0 =
          if j < m then evalPoly g (αs[j]'hj) else 0 by
        have h0 := hsum αs.length (Nat.le_refl _)
        simp only [hj, ite_true] at h0
        simp only [lagTerms, List.map_map]; exact h0
      intro m hm
      induction m with
      | zero => simp
      | succ m' ihm =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldr_append,
            List.foldr_cons, List.foldr_nil, add_zero_r]
        -- Helper: foldr (· + ·) z xs = foldr (· + ·) 0 xs + z
        have hfold_shift : ∀ (xs : List R) (z : R), xs.foldr (· + ·) z = xs.foldr (· + ·) 0 + z := by
          intro xs z; induction xs with
          | nil => simp [RealField.zero_add]
          | cons u us ihu => simp only [List.foldr_cons, ihu, RealField.add_assoc]
        rw [hfold_shift, ihm (by omega)]
        have hm'_lt : m' < αs.length := by omega
        by_cases hjm : j = m'
        · subst hjm
          have hnot : ¬ (j < j) := Nat.lt_irrefl j
          simp only [hnot, Nat.lt_succ_self, ite_false, ite_true, RealField.zero_add]
          rw [evalPoly_scale, evalPoly_scale, evalPoly_prodLinearPoly, prodLinear_eraseIdx_at_root αs j hj]
          simp only [rk, hj, dite_true]
          have hdf_eq : evalPoly (polyDeriv f) (αs[j]'hj) = lcf * prodLinearDeriv αs (αs[j]'hj) := by
            have hpeq : ∀ x : R, evalPoly f x = evalPoly (polyScale lcf (prodLinearPoly αs)) x := fun x => by
              rw [hf.factor x, evalPoly_scale, evalPoly_prodLinearPoly]
            rw [evalPoly_deriv_eq_of_eval_eq f (polyScale lcf (prodLinearPoly αs)) hpeq (αs[j]'hj),
                evalPoly_deriv_scale, evalPoly_deriv_prodLinearPoly]
          rw [← hdf_eq, RealField.mul_assoc, RealField.mul_comm (RealField.inv _) (evalPoly (polyDeriv f) (αs[j]'hj)),
              RealField.mul_inv_cancel _ (hf.deriv_ne_zero j hj), mul_one_r]
        · have hterm0 : evalPoly (polyScale (rk m') (fk m')) (αs[j]'hj) = 0 := by
            rw [evalPoly_scale, evalPoly_scale, evalPoly_prodLinearPoly,
                prodLinear_eraseIdx_at_other αs m' j hm'_lt hj hjm, mul_zero_r, mul_zero_r]
          rw [hterm0, add_zero_r]
          by_cases hjlt : j < m'
          · have hjlt2 : j < m' + 1 := by omega
            simp [hjlt, hjlt2]
          · have hjlt2 : ¬ (j < m' + 1) := by omega
            simp [hjlt, hjlt2]
    -- Step 3: Let rem := g - c * t * f - lagPoly; its length (after dropping trailing 0 if deg g = d+1) is ≤ αs.length + 1!
    let remRaw := polySub (polySub g (polyScale c (polyMulX f))) lagPoly
    let rem := remRaw.take (αs.length + 1)
    have hlag_len : lagPoly.length ≤ αs.length := by
      apply polySum_len_le
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      have hk' : k < αs.length := List.mem_range.mp hk
      rw [polyScale_len, polyScale_len]
      obtain ⟨hl, _⟩ := prodLinearPoly_len_top (αs.eraseIdx k)
      rw [hl, List.length_eraseIdx_of_lt hk']; omega
    have hrem_eq : ∀ y : R, evalPoly rem y = evalPoly remRaw y := by
      have hlen_raw : remRaw.length ≤ αs.length + 2 := by
        simp only [remRaw, polySub_len_eq, hg.len, polyScale_len, polyMulX, List.length_cons, hf.len]
        rcases hord with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
      have hlast0 : ∀ (hi : αs.length + 1 < remRaw.length), remRaw[αs.length + 1]'hi = 0 := by
        intro hi
        have h1 : αs.length + 1 < max (polySub g (polyScale c (polyMulX f))).length lagPoly.length := by
          rw [← polySub_len_eq]; exact hi
        rw [polySub_getElem _ _ _ h1]
        have hnot_lag : ¬ (αs.length + 1 < lagPoly.length) := by omega
        simp only [hnot_lag, dite_false, sub_zero_r]
        have h2 : αs.length + 1 < (polySub g (polyScale c (polyMulX f))).length := by omega
        simp only [h2, dite_true]
        have h3 : αs.length + 1 < max g.length (polyScale c (polyMulX f)).length := by
          rw [← polySub_len_eq]; exact h2
        rw [polySub_getElem g (polyScale c (polyMulX f)) (αs.length + 1) h3]
        have hcf_lt : αs.length + 1 < (polyScale c (polyMulX f)).length := by
          rw [polyScale_len]; simp [polyMulX, hf.len]
        have hcf_val : (polyScale c (polyMulX f))[αs.length + 1]'hcf_lt = c * lcf := by
          simp [polyScale, polyMulX, lcf]
        simp only [hcf_lt, dite_true, hcf_val]
        by_cases hdeg : βs.length = αs.length + 1
        · have hg_lt : αs.length + 1 < g.length := by have := hg.len; omega
          simp only [hg_lt, dite_true, c, hdeg, ite_true]
          have hg_val : g[αs.length + 1]'hg_lt = lcg := by simp [lcg, hdeg]
          rw [hg_val, RealField.mul_assoc, RealField.mul_comm (RealField.inv lcf) lcf,
              RealField.mul_inv_cancel lcf hlcf_ne, mul_one_r, sub_self_r]
        · have hg_nlt : ¬ (αs.length + 1 < g.length) := by
            have := hg.len; rcases hord with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
          simp only [hg_nlt, dite_false, c, hdeg, ite_false, zero_mul_r, sub_self_r]
      intro y
      have hsplit : remRaw = rem ++ remRaw.drop (αs.length + 1) := (List.take_append_drop _ _).symm
      have hdrop : remRaw.drop (αs.length + 1) = [] ∨ remRaw.drop (αs.length + 1) = [0] := by
        by_cases hlt : αs.length + 1 < remRaw.length
        · right
          have hdlen : (remRaw.drop (αs.length + 1)).length = 1 := by simp; omega
          cases hdl : remRaw.drop (αs.length + 1) with
          | nil => simp [hdl] at hdlen
          | cons z zs =>
            cases zs with
            | cons _ _ => simp [hdl] at hdlen
            | nil =>
              have h0 : (remRaw.drop (αs.length + 1))[0]'(by simp; omega) = remRaw[αs.length + 1 + 0]'(by omega) :=
                List.getElem_drop
              simp [hdl] at h0
              rw [h0, hlast0 hlt]
        · left; exact List.drop_eq_nil_of_le (by omega)
      rcases hdrop with hd | hd
      · rw [hsplit, hd, List.append_nil]
      · have h_app0 : ∀ (l : List R), evalPoly (l ++ [0]) y = evalPoly l y := by
          intro l; induction l with
          | nil => simp [evalPoly_cons, evalPoly_nil, mul_zero_r, add_zero_r]
          | cons u us ih => simp [evalPoly_cons, ih]
        rw [← h_app0 rem, ← hd, ← hsplit]
    -- rem vanishes at every root of f, and rem.length ≤ αs.length + 1 => rem(x) = c0 * f(x)!
    have hrem_roots : ∀ r ∈ αs, evalPoly rem r = 0 := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      rw [hrem_eq, evalPoly_sub, evalPoly_sub, evalPoly_scale, evalPoly_mulX,
          hf.roots _ hr, mul_zero_r, mul_zero_r, sub_zero_r, hlag_at_α j hj, sub_self_r]
    have hα_ne : αs.Pairwise (· ≠ ·) :=
      hf.inc.imp (fun {a b} hab (heq : a = b) => RealField.lt_irrefl a (heq ▸ hab))
    obtain ⟨c0_raw, hc0⟩ := poly_factor_of_roots αs rem (by simp [rem]; omega) hrem_roots hα_ne
    let c0 := c0_raw * RealField.inv lcf
    -- Express g(y) = c * y * f(y) + c0 * f(y) + lagPoly(y) for all y!
    let gRep := polyAdd (polyAdd (polyScale c (polyMulX f)) (polyScale c0 f)) lagPoly
    have hg_eq : ∀ y : R, evalPoly g y = evalPoly gRep y := by
      intro y
      have hr := hrem_eq y
      rw [hc0 y] at hr
      have hc0f : c0_raw * prodLinear αs y = c0 * evalPoly f y := by
        rw [hf.factor y]
        change c0_raw * prodLinear αs y = (c0_raw * RealField.inv lcf) * (lcf * prodLinear αs y)
        rw [RealField.mul_assoc c0_raw (RealField.inv lcf), ← RealField.mul_assoc (RealField.inv lcf) lcf,
            RealField.mul_comm (RealField.inv lcf) lcf, RealField.mul_inv_cancel lcf hlcf_ne, RealField.one_mul]
      rw [hc0f] at hr
      simp only [remRaw, evalPoly_sub] at hr
      -- hr : c0 * f(y) = (g(y) - c * y * f(y)) - lagPoly(y)
      simp only [gRep, evalPoly_add, evalPoly_scale, evalPoly_mulX]
      -- Goal: g(y) = (c * (y * f(y)) + c0 * f(y)) + lagPoly(y)
      have h1 := congrArg (fun z => z + evalPoly lagPoly y) hr
      rw [sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r] at h1
      have h2 := congrArg (fun z => z + evalPoly (polyScale c (polyMulX f)) y) h1
      rw [sub_eq_add_neg, RealField.add_assoc (evalPoly g y), RealField.add_left_neg, add_zero_r] at h2
      rw [evalPoly_scale, evalPoly_mulX] at h2
      rw [← h2, RealField.add_comm (c0 * evalPoly f y + evalPoly lagPoly y),
          ← RealField.add_assoc]
    -- Step 4: Compute W(g, f)(x) = W(gRep, f)(x) = c * f(x)^2 + sum_k (-rk k) * (fk k)(x)^2 > 0!
    intro x
    have hW_eq : evalPoly (polyWronskian g f) x = evalPoly (polyWronskian gRep f) x := by
      rw [evalPoly_wronskian, evalPoly_wronskian, hg_eq x,
          evalPoly_deriv_eq_of_eval_eq g gRep hg_eq x]
    rw [hW_eq]
    simp only [gRep]
    rw [wronskian_add_left, wronskian_add_left, wronskian_scale_left, wronskian_scale_left,
        wronskian_mulX_self, wronskian_self, mul_zero_r, add_zero_r, wronskian_polySum_left]
    -- Each term in lagTerms has W(rk k * fk k, f)(x) = (-rk k) * (fk k(x))^2 ≥ 0!
    have hterm_eq : ∀ (k : Nat) (hk : k < αs.length),
        evalPoly (polyWronskian (polyScale (rk k) (fk k)) f) x =
        (-rk k) * (evalPoly (fk k) x * evalPoly (fk k) x) := by
      intro k hk
      rw [wronskian_scale_left]
      have hf_eq_lin : ∀ y : R, evalPoly f y =
          evalPoly (polySub (polyMulX (fk k)) (polyScale (αs[k]'hk) (fk k))) y := fun y => by
        rw [hf.factor y, evalPoly_sub, evalPoly_mulX, evalPoly_scale (αs[k]'hk), ← sub_mul_r]
        simp only [fk, evalPoly_scale, evalPoly_prodLinearPoly]
        rw [← RealField.mul_assoc, RealField.mul_comm (y - αs[k]'hk) lcf,
            RealField.mul_assoc, prodLinear_eraseIdx αs k hk y]
      have hWf : evalPoly (polyWronskian (fk k) f) x =
          evalPoly (polyWronskian (fk k) (polySub (polyMulX (fk k)) (polyScale (αs[k]'hk) (fk k)))) x := by
        rw [evalPoly_wronskian, evalPoly_wronskian, hf_eq_lin x,
            evalPoly_deriv_eq_of_eval_eq f _ hf_eq_lin x]
      rw [hWf, wronskian_factor_linear, mul_neg_r, neg_mul_r]
    have hsq_nn : ∀ z : R, (0 : R) < z * z ∨ z * z = 0 := by
      intro z
      rcases RealField.lt_total z 0 with h | h | h
      · exact Or.inl (mul_pos_of_neg_of_neg h h)
      · rw [h, zero_mul_r]; exact Or.inr rfl
      · exact Or.inl (RealField.mul_pos z z h h)
    have hsum_pos : (0 : R) < (lagTerms.map (fun p => evalPoly (polyWronskian p f) x)).foldr (· + ·) 0 := by
      apply foldr_add_pos_of_mem_pos
      · intro y hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        have hk' : k < αs.length := List.mem_range.mp hk
        rw [hterm_eq k hk']
        have hpos_r : (0 : R) < -rk k := neg_pos_of_neg (hrk_neg k hk')
        rcases hsq_nn (evalPoly (fk k) x) with hs | hs
        · exact Or.inl (RealField.mul_pos _ _ hpos_r hs)
        · rw [hs, mul_zero_r]; exact Or.inr rfl
      · -- Find an index k where fk k (x) ≠ 0:
        -- If x = αs[k] for some k, then fk k (αs[k]) = f'(αs[k]) ≠ 0!
        -- Otherwise x ∉ αs, so for k = 0, fk 0 (x) = lcf * prodLinear (αs.eraseIdx 0) x ≠ 0!
        by_cases hmem : x ∈ αs
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
          refine ⟨evalPoly (polyWronskian (polyScale (rk k) (fk k)) f) (αs[k]'hk), ?_, ?_⟩
          · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, rfl⟩
          · rw [hterm_eq k hk]
            have hfk_ne : evalPoly (fk k) (αs[k]'hk) ≠ 0 := by
              rw [evalPoly_scale, evalPoly_prodLinearPoly, prodLinear_eraseIdx_at_root αs k hk]
              have hdf_eq : evalPoly (polyDeriv f) (αs[k]'hk) = lcf * prodLinearDeriv αs (αs[k]'hk) := by
                have hpeq : ∀ y : R, evalPoly f y = evalPoly (polyScale lcf (prodLinearPoly αs)) y := fun y => by
                  rw [hf.factor y, evalPoly_scale, evalPoly_prodLinearPoly]
                rw [evalPoly_deriv_eq_of_eval_eq f (polyScale lcf (prodLinearPoly αs)) hpeq (αs[k]'hk),
                    evalPoly_deriv_scale, evalPoly_deriv_prodLinearPoly]
              rw [← hdf_eq]; exact hf.deriv_ne_zero k hk
            have hsq_pos : (0 : R) < evalPoly (fk k) (αs[k]'hk) * evalPoly (fk k) (αs[k]'hk) := by
              rcases hsq_nn (evalPoly (fk k) (αs[k]'hk)) with hs | hs
              · exact hs
              · exfalso
                rcases RealField.lt_total (evalPoly (fk k) (αs[k]'hk)) 0 with h | h | h
                · exact RealField.lt_irrefl 0 (hs ▸ mul_pos_of_neg_of_neg h h)
                · exact hfk_ne h
                · exact RealField.lt_irrefl 0 (hs ▸ RealField.mul_pos _ _ h h)
            exact RealField.mul_pos _ _ (neg_pos_of_neg (hrk_neg k hk)) hsq_pos
        · refine ⟨evalPoly (polyWronskian (polyScale (rk 0) (fk 0)) f) x, ?_, ?_⟩
          · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr hα_pos, rfl⟩, rfl⟩
          · rw [hterm_eq 0 hα_pos]
            have hfk_ne : evalPoly (fk 0) x ≠ 0 := by
              rw [evalPoly_scale, evalPoly_prodLinearPoly]
              intro h0
              have hfx : evalPoly f x = 0 := by
                rw [hf.factor x, ← prodLinear_eraseIdx αs 0 hα_pos x, ← RealField.mul_assoc,
                    RealField.mul_comm lcf (x - αs[0]'hα_pos), RealField.mul_assoc, h0, mul_zero_r]
              have hprod_ne : prodLinear αs x ≠ 0 := by
                clear hf hg hord lcf lcg hlcf_pos hlcg_pos hlcf_ne hα hα_pos hg_at_α c hc_nn
                      fk rk hrk_neg lagTerms lagPoly hlag_at_α remRaw rem hlag_len hrem_eq hrem_roots
                      hα_ne c0_raw hc0 c0 gRep hg_eq hW_eq hterm_eq h0 hfx
                induction αs with
                | nil => exact RealField.zero_ne_one.symm
                | cons a as iha =>
                  have hxa : x ≠ a := fun h => hmem (h ▸ List.Mem.head _)
                  have hsub : x - a ≠ 0 := by
                    intro h; have h1 := congrArg (fun z => z + a) h
                    rw [sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r, RealField.zero_add] at h1
                    exact hxa h1
                  have hr := iha (fun h => hmem (List.Mem.tail _ h))
                  change (x - a) * prodLinear as x ≠ 0
                  intro hm; have h1 := congrArg (fun z => RealField.inv (x - a) * z) hm
                  rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv (x - a)) (x - a),
                      RealField.mul_inv_cancel _ hsub, RealField.one_mul, mul_zero_r] at h1
                  exact hr h1
              rw [hf.factor x] at hfx
              have h1 := congrArg (fun z => RealField.inv lcf * z) hfx
              rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv lcf) lcf,
                  RealField.mul_inv_cancel lcf hlcf_ne, RealField.one_mul, mul_zero_r] at h1
              exact hprod_ne h1
            have hsq_pos : (0 : R) < evalPoly (fk 0) x * evalPoly (fk 0) x := by
              rcases hsq_nn (evalPoly (fk 0) x) with hs | hs
              · exact hs
              · exfalso
                rcases RealField.lt_total (evalPoly (fk 0) x) 0 with h | h | h
                · exact RealField.lt_irrefl 0 (hs ▸ mul_pos_of_neg_of_neg h h)
                · exact hfk_ne h
                · exact RealField.lt_irrefl 0 (hs ▸ RealField.mul_pos _ _ h h)
            exact RealField.mul_pos _ _ (neg_pos_of_neg (hrk_neg 0 hα_pos)) hsq_pos
    rcases hc_nn with hc_p | hc_0
    · rcases hsq_nn (evalPoly f x) with hfs | hfs
      · exact add_pos_r (RealField.mul_pos c _ hc_p hfs) hsum_pos
      · rw [hfs, mul_zero_r, RealField.zero_add]; exact hsum_pos
    · rw [hc_0, zero_mul_r, RealField.zero_add]; exact hsum_pos

theorem wronskian_nonneg_of_strictInterlaces {f αs g βs : List R}
    (h : StrictInterlaces f αs g βs) (x : R) :
    (0 : R) < evalPoly (polyWronskian g f) x ∨ evalPoly (polyWronskian g f) x = 0 := by
  by_cases hb : 0 < βs.length
  · exact Or.inl (wronskian_pos_of_strictInterlaces h hb x)
  · right
    obtain ⟨hf, hg, hord⟩ := h
    have hb0 : βs.length = 0 := by omega
    have ha0 : αs.length = 0 := by rcases hord with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
    have hflen : f.length = 1 := by have := hf.len; omega
    have hglen : g.length = 1 := by have := hg.len; omega
    cases f with
    | nil => simp at hflen
    | cons _ fs =>
      cases fs with
      | cons _ _ => simp at hflen
      | nil =>
        cases g with
        | nil => simp at hglen
        | cons _ gs =>
          cases gs with
          | cons _ _ => simp at hglen
          | nil =>
            rw [evalPoly_wronskian]; change 0 * _ - _ * 0 = 0
            rw [zero_mul_r, mul_zero_r, sub_self_r]

/-! ### Lemma 1.1(2): Sufficiency via IVT -/

private theorem parity_flip (k : Nat) : ((k + 1) % 2 == 0) = !(k % 2 == 0) := by
  have hlt : k % 2 < 2 := Nat.mod_lt _ (by omega)
  cases hm : k % 2 with
  | zero =>
    have h1 : (k + 1) % 2 = 1 := by omega
    simp [h1]
  | succ m =>
    have hm' : m = 0 := by omega
    subst hm'
    have h1 : (k + 1) % 2 = 0 := by omega
    simp [h1]

private theorem ivt_gaps (g : List R) (pts : List R) (s0 : Bool)
    (hinc : pts.Pairwise (· < ·))
    (hsign : ∀ (i : Nat) (hi : i < pts.length),
      HasSign (if i % 2 == 0 then s0 else !s0) (evalPoly g (pts[i]'hi))) :
    ∃ (rs : List R) (hrs_len : rs.length = pts.length - 1),
      rs.Pairwise (· < ·) ∧
      (∀ r ∈ rs, evalPoly g r = 0) ∧
      (∀ (i : Nat) (hi : i + 1 < pts.length),
        pts[i]'(by omega) < rs[i]'(by omega) ∧ rs[i]'(by omega) < pts[i + 1]'hi) := by
  induction pts generalizing s0 with
  | nil =>
    refine ⟨[], rfl, List.Pairwise.nil, fun _ h => False.elim (by cases h), fun _ hi => by simp at hi⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨[], rfl, List.Pairwise.nil, fun _ h => False.elim (by cases h), fun _ hi => by simp at hi⟩
    | cons b rest2 =>
      have hab : a < b := (List.pairwise_cons.mp hinc).1 b (List.Mem.head _)
      have hrest_inc : (b :: rest2).Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
      have ha_s : HasSign s0 (evalPoly g a) := by have h0 := hsign 0 (Nat.succ_pos _); simpa using h0
      have hb_s : HasSign (!s0) (evalPoly g b) := by have h1 := hsign 1 (by simp); simpa using h1
      obtain ⟨r0, har0, hr0b, hr0_root⟩ := ivt_hasSign hab ha_s hb_s
      have hrest_sign : ∀ (i : Nat) (hi : i < (b :: rest2).length),
          HasSign (if i % 2 == 0 then !s0 else !(!s0)) (evalPoly g ((b :: rest2)[i]'hi)) := by
        intro i hi
        have hi' := hsign (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ, parity_flip] at hi'
        cases hm : (i % 2 == 0) <;> rw [hm] at hi' <;> simpa using hi'
      obtain ⟨rs_rest, hlen_r, hinc_r, hroots_r, hint_r⟩ := ih (!s0) hrest_inc hrest_sign
      refine ⟨r0 :: rs_rest, by simp [hlen_r], ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, hinc_r⟩
        intro r hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        have hj1 : j + 1 < (b :: rest2).length := by omega
        have hstep := (hint_r j hj1).1
        by_cases hj0 : j = 0
        · subst hj0; exact RealField.lt_trans r0 b _ hr0b hstep
        · have hb_lt := List.pairwise_iff_getElem.mp hrest_inc 0 j (Nat.succ_pos _) (by omega) (by omega)
          exact RealField.lt_trans r0 b _ hr0b (RealField.lt_trans b _ _ hb_lt hstep)
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hr0_root
        · exact hroots_r r hr'
      · intro i hi
        cases i with
        | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ]; exact ⟨har0, hr0b⟩
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hint_r i' (by simp only [List.length_cons] at hi ⊢; omega)

private theorem parity_sub_alt (m i : Nat) (hi : i ≤ m) :
    ((m - i) % 2 == 0) = (if i % 2 == 0 then (m % 2 == 0) else !(m % 2 == 0)) := by
  have hm : m % 2 < 2 := Nat.mod_lt _ (by omega)
  have hi2 : i % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h1 : m % 2 with
  | zero =>
    cases h2 : i % 2 with
    | zero =>
      have h3 : (m - i) % 2 = 0 := by omega
      simp [h3]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      have h3 : (m - i) % 2 = 1 := by omega
      simp [h3]
  | succ k1 =>
    have hk1 : k1 = 0 := by omega
    subst hk1
    cases h2 : i % 2 with
    | zero =>
      have h3 : (m - i) % 2 = 1 := by omega
      simp [h3]
    | succ k2 =>
      have hk2 : k2 = 0 := by omega
      subst hk2
      have h3 : (m - i) % 2 = 0 := by omega
      simp [h3]

/-- **Lemma 1.1(2) (Sufficiency):** If `f` has simple roots `αs`, `deg g ∈ {deg f, deg f + 1}` with
    positive leading coeff, and `W(g, f)(α) > 0` at every root `α ∈ αs`, then `g` has simple roots
    `βs` with `f <_{str} g`. -/
theorem strictInterlaces_of_wronskian_pos {f αs g : List R} (e : Nat)
    (hf : HasSimpleRoots f αs)
    (hge : e = αs.length ∨ e = αs.length + 1)
    (hg_len : g.length = e + 1)
    (hg_top : (0 : R) < g[e]'(by omega))
    (hW : ∀ r ∈ αs, (0 : R) < evalPoly (polyWronskian g f) r) :
    ∃ βs : List R, StrictInterlaces f αs g βs := by
  have hg_ne : g ≠ [] := by intro h0; rw [h0] at hg_len; simp at hg_len
  -- Case αs = []: e = 0 or e = 1
  by_cases hα : αs = []
  · subst hα
    rcases hge with he0 | he1
    · subst he0
      exact ⟨[], hf, ⟨hg_len, hg_top, List.Pairwise.nil, fun _ h => False.elim (by cases h)⟩,
             Or.inl ⟨rfl, fun _ hi => by simp at hi⟩⟩
    · subst he1
      -- deg g = 1, positive leading coeff => unique real root!
      obtain ⟨M_neg, _, hMn⟩ := exists_large_neg_sign g hg_ne (by simpa [hg_len] using hg_top) 0
      obtain ⟨M_pos, _, hMp⟩ := exists_large_pos_sign g hg_ne (by simpa [hg_len] using hg_top) 0
      have hMlt : M_neg < M_pos := RealField.lt_trans M_neg 0 M_pos (by assumption) (by assumption)
      have hMn' : HasSign false (evalPoly g M_neg) := by simpa [hg_len] using hMn
      obtain ⟨r, _, _, hr0⟩ := ivt_hasSign hMlt hMn' hMp
      refine ⟨[r], hf, ⟨hg_len, hg_top, List.pairwise_singleton _ _, ?_⟩,
              Or.inr ⟨rfl, fun _ hi => by simp at hi⟩⟩
      intro x hx; simp at hx; rw [hx]; exact hr0
  · have hα_pos : 0 < αs.length := List.length_pos_iff.mpr hα
    -- Step 1: At every αs[k], g(αs[k]) has sign (-1)^{d - k} = !((d - 1 - k) % 2 == 0)!
    have hg_sign_α : ∀ (k : Nat) (hk : k < αs.length),
        HasSign ((αs.length - k) % 2 == 0) (evalPoly g (αs[k]'hk)) := by
      intro k hk
      have hWk := hW (αs[k]'hk) (List.getElem_mem hk)
      rw [evalPoly_wronskian, hf.roots _ (List.getElem_mem hk), mul_zero_r, zero_sub_r] at hWk
      have hprod_neg : evalPoly g (αs[k]'hk) * evalPoly (polyDeriv f) (αs[k]'hk) < 0 := by
        have h := neg_neg_of_pos hWk; rw [neg_neg_r] at h; exact h
      have hdf_s := hf.deriv_sign k hk
      have hfl : ((αs.length - k) % 2 == 0) = !((αs.length - 1 - k) % 2 == 0) := by
        have hd : αs.length - k = (αs.length - 1 - k) + 1 := by omega
        rw [hd, parity_flip]
      rw [hfl]
      cases hm : ((αs.length - 1 - k) % 2 == 0) <;> rw [hm] at hdf_s
      · -- f'(α) < 0, g(α) * f'(α) < 0 => g(α) > 0
        rcases RealField.lt_total 0 (evalPoly g (αs[k]'hk)) with h | h | h
        · exact h
        · rw [← h, zero_mul_r] at hprod_neg; exact False.elim (RealField.lt_irrefl 0 hprod_neg)
        · exact False.elim (RealField.lt_irrefl 0 (RealField.lt_trans 0 _ 0 (mul_pos_of_neg_of_neg h hdf_s) hprod_neg))
      · -- f'(α) > 0, g(α) * f'(α) < 0 => g(α) < 0
        rcases RealField.lt_total (evalPoly g (αs[k]'hk)) 0 with h | h | h
        · exact h
        · rw [h, zero_mul_r] at hprod_neg; exact False.elim (RealField.lt_irrefl 0 hprod_neg)
        · exact False.elim (RealField.lt_irrefl 0 (RealField.lt_trans 0 _ 0 (RealField.mul_pos _ _ h hdf_s) hprod_neg))
    -- Step 2: Pick M_pos > αs[d - 1] with g(M_pos) > 0; apply ivt_gaps on αs ++ [M_pos]!
    let a_last := αs[αs.length - 1]'(by omega)
    obtain ⟨M_pos, hM_gt, hMp_pos⟩ := exists_large_pos_sign g hg_ne (by simpa [hg_len] using hg_top) a_last
    let pts := αs ++ [M_pos]
    have hpts_inc : pts.Pairwise (· < ·) := by
      rw [List.pairwise_append]; refine ⟨hf.inc, List.pairwise_singleton _ _, ?_⟩
      intro a ha z hz; simp at hz; rw [hz]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      by_cases hjl : j = αs.length - 1
      · subst hjl; exact hM_gt
      · exact RealField.lt_trans _ a_last M_pos
          (List.pairwise_iff_getElem.mp hf.inc j (αs.length - 1) hj (by omega) (by omega)) hM_gt
    have hpts_sign : ∀ (i : Nat) (hi : i < pts.length),
        HasSign (if i % 2 == 0 then (αs.length % 2 == 0) else !(αs.length % 2 == 0)) (evalPoly g (pts[i]'hi)) := by
      intro i hi
      rw [← parity_sub_alt αs.length i (by simp [pts] at hi; omega)]
      by_cases hlast : i = αs.length
      · subst hlast
        have hget : pts[αs.length]'hi = M_pos := by simp [pts]
        rw [hget, Nat.sub_self]; exact hMp_pos
      · have hilt : i < αs.length := by simp [pts] at hi; omega
        have hget : pts[i]'hi = αs[i]'hilt := by simp [pts, hilt]
        rw [hget]; exact hg_sign_α i hilt
    obtain ⟨βs0, hβ0_len, hβ0_inc, hβ0_r, hβ0_int⟩ := ivt_gaps g pts (αs.length % 2 == 0) hpts_inc hpts_sign
    have hβ0_len' : βs0.length = αs.length := by simp [pts] at hβ0_len; omega
    rcases hge with he_eq | he_succ
    · -- e = αs.length: βs0 already has all e roots!
      refine ⟨βs0, hf, ⟨by omega, by simpa [hβ0_len', he_eq] using hg_top, hβ0_inc, hβ0_r⟩, Or.inl ⟨hβ0_len', ?_⟩⟩
      intro i hi
      have h1 := (hβ0_int i (by simp [pts]; omega)).1
      have hget0 : pts[i]'(by simp [pts]; omega) = αs[i]'hi := by simp [pts, hi]
      rw [hget0] at h1
      refine ⟨h1, fun hi1 => ?_⟩
      have h2 := (hβ0_int i (by simp [pts]; omega)).2
      have hget1 : pts[i + 1]'(by simp [pts]; omega) = αs[i + 1]'hi1 := by simp [pts, hi1]
      rw [hget1] at h2; exact h2
    · -- e = αs.length + 1: find one more root β_left < αs[0]!
      obtain ⟨M_neg, hM_lt, hMn_s⟩ := exists_large_neg_sign g hg_ne (by simpa [hg_len] using hg_top) (αs[0]'hα_pos)
      have hMn_opp : HasSign (!(αs.length % 2 == 0)) (evalPoly g M_neg) := by
        have hlen_eq : g.length - 1 = αs.length + 1 := by omega
        rw [hlen_eq, parity_flip] at hMn_s; exact hMn_s
      have ha0_s : HasSign (!(!(αs.length % 2 == 0))) (evalPoly g (αs[0]'hα_pos)) := by
        have h := hg_sign_α 0 hα_pos; simpa [Bool.not_not] using h
      obtain ⟨β_left, _, hβl_lt, hβl_r⟩ := ivt_hasSign hM_lt hMn_opp ha0_s
      have hβl_lt_all : ∀ b ∈ βs0, β_left < b := by
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have h1 := (hβ0_int i (by simp [pts]; omega)).1
        have hget : pts[i]'(by simp [pts]; omega) = αs[i]'(by omega) := by simp [pts, show i < αs.length by omega]
        rw [hget] at h1
        by_cases hi0 : i = 0
        · subst hi0; exact RealField.lt_trans β_left (αs[0]'hα_pos) _ hβl_lt h1
        · exact RealField.lt_trans β_left (αs[0]'hα_pos) _ hβl_lt
            (RealField.lt_trans (αs[0]'hα_pos) _ _ (List.pairwise_iff_getElem.mp hf.inc 0 i hα_pos (by omega) (by omega)) h1)
      have hβ_inc : (β_left :: βs0).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨hβl_lt_all, hβ0_inc⟩
      have hβ_r : ∀ b ∈ β_left :: βs0, evalPoly g b = 0 := fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb'; exact hβl_r; exact hβ0_r b hb'
      refine ⟨β_left :: βs0, hf, ⟨by simp [hβ0_len', he_succ, hg_len], by simpa [hβ0_len', he_succ] using hg_top, hβ_inc, hβ_r⟩,
              Or.inr ⟨by simp [hβ0_len'], ?_⟩⟩
      intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        refine ⟨hβl_lt, ?_⟩
        have h1 := (hβ0_int 0 (by simp [pts]; omega)).1
        have hget : pts[0]'(by simp [pts]) = αs[0]'hi := by simp [pts, hi]
        rw [hget] at h1; exact h1
      | succ i' =>
        simp only [List.getElem_cons_succ]
        have h2 := (hβ0_int i' (by simp [pts]; omega)).2
        have hget2 : pts[i' + 1]'(by simp [pts]; omega) = αs[i' + 1]'hi := by simp [pts, hi]
        rw [hget2] at h2
        have h1 := (hβ0_int (i' + 1) (by simp [pts]; omega)).1
        have hget1 : pts[i' + 1]'(by simp [pts]; omega) = αs[i' + 1]'hi := by simp [pts, hi]
        rw [hget1] at h1
        exact ⟨h2, h1⟩

/-! ### Lemma 1.2 (Cone Lemmas), Lemma 1.3 (Shift), Lemma 1.4 (Sandwich) -/

/-- **Lemma 1.2(1) (Right cone):** If `f <_{str} g1` (with `deg g1 ≥ 1`) and `f <_{str} g2`
    (or `g2 = f`), and `deg(g1 + g2) ∈ {deg f, deg f + 1}`, then `f <_{str} g1 + g2`. -/
theorem right_cone {f αs g1 β1 g2 : List R} (e : Nat)
    (h1 : StrictInterlaces f αs g1 β1) (hβ1_pos : 0 < β1.length)
    (h2_W : ∀ x : R, (0 : R) < evalPoly (polyWronskian g2 f) x ∨ evalPoly (polyWronskian g2 f) x = 0)
    (he : e = αs.length ∨ e = αs.length + 1)
    (hsum_len : (polyAdd g1 g2).length = e + 1)
    (hsum_top : (0 : R) < (polyAdd g1 g2)[e]'(by omega)) :
    ∃ βs : List R, StrictInterlaces f αs (polyAdd g1 g2) βs := by
  apply strictInterlaces_of_wronskian_pos e h1.1 he hsum_len hsum_top
  intro r _
  rw [wronskian_add_left]
  have hp1 := wronskian_pos_of_strictInterlaces h1 hβ1_pos r
  rcases h2_W r with hp2 | hp2
  · exact add_pos_r hp1 hp2
  · rw [hp2, add_zero_r]; exact hp1

/-- **Lemma 1.2(2) (Left cone):** If `f1 <_{str} g` and `f2 <_{str} g` (or `f2 = g`),
    and `deg(f1 + f2) ∈ {deg g - 1, deg g}`, then `f1 + f2 <_{str} g`. -/
theorem left_cone {f1 α1 f2 g βs : List R} (d : Nat)
    (h1 : StrictInterlaces f1 α1 g βs) (hβ_pos : 0 < βs.length)
    (h2_W : ∀ x : R, (0 : R) < evalPoly (polyWronskian g f2) x ∨ evalPoly (polyWronskian g f2) x = 0)
    (hd : βs.length = d ∨ βs.length = d + 1)
    (hsum_len : (polyAdd f1 f2).length = d + 1)
    (hsum_top : (0 : R) < (polyAdd f1 f2)[d]'(by omega)) :
    ∃ αs : List R, StrictInterlaces (polyAdd f1 f2) αs g βs := by
  have hg := h1.2.1
  let f := polyAdd f1 f2
  have hf_len : f.length = d + 1 := hsum_len
  have hf_top : (0 : R) < f[d]'(by omega) := hsum_top
  have hf_ne : f ≠ [] := by intro h0; rw [h0] at hf_len; simp at hf_len
  -- At every root βs[k] of g, W(g, f)(βs[k]) = g'(βs[k]) * f(βs[k]) > 0, so f(βs[k]) has sign (-1)^{e - 1 - k}!
  have hf_sign_β : ∀ (k : Nat) (hk : k < βs.length),
      HasSign ((βs.length - 1 - k) % 2 == 0) (evalPoly f (βs[k]'hk)) := by
    intro k hk
    have hW1 := wronskian_pos_of_strictInterlaces h1 hβ_pos (βs[k]'hk)
    have hW : (0 : R) < evalPoly (polyWronskian g f) (βs[k]'hk) := by
      have hadd : evalPoly (polyWronskian g f) (βs[k]'hk) =
          evalPoly (polyWronskian g f1) (βs[k]'hk) + evalPoly (polyWronskian g f2) (βs[k]'hk) := by
        simp only [f, evalPoly_wronskian, evalPoly_add, evalPoly_deriv_add, RealField.left_distrib]
        let A1 := evalPoly (polyDeriv g) (βs[k]'hk) * evalPoly f1 (βs[k]'hk)
        let B1 := evalPoly (polyDeriv g) (βs[k]'hk) * evalPoly f2 (βs[k]'hk)
        let A2 := evalPoly g (βs[k]'hk) * evalPoly (polyDeriv f1) (βs[k]'hk)
        let B2 := evalPoly g (βs[k]'hk) * evalPoly (polyDeriv f2) (βs[k]'hk)
        change (A1 + B1) - (A2 + B2) = (A1 - A2) + (B1 - B2)
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_r,
            RealField.add_assoc A1 B1 ((-A2) + (-B2)), ← RealField.add_assoc B1 (-A2) (-B2),
            RealField.add_comm B1 (-A2), RealField.add_assoc (-A2) B1 (-B2),
            ← RealField.add_assoc A1 (-A2) (B1 + (-B2))]
      rw [hadd]
      rcases h2_W (βs[k]'hk) with h2p | h2z
      · exact add_pos_r hW1 h2p
      · rw [h2z, add_zero_r]; exact hW1
    rw [evalPoly_wronskian, hg.roots _ (List.getElem_mem hk), zero_mul_r, sub_zero_r] at hW
    have hdg_s := hg.deriv_sign k hk
    cases hm : ((βs.length - 1 - k) % 2 == 0) <;> rw [hm] at hdg_s
    · rcases RealField.lt_total (evalPoly f (βs[k]'hk)) 0 with h | h | h
      · exact h
      · rw [h, mul_zero_r] at hW; exact False.elim (RealField.lt_irrefl 0 hW)
      · exact False.elim (RealField.lt_irrefl 0 (RealField.lt_trans 0 _ 0 hW (mul_neg_of_neg_of_pos hdg_s h)))
    · rcases RealField.lt_total 0 (evalPoly f (βs[k]'hk)) with h | h | h
      · exact h
      · rw [← h, mul_zero_r] at hW; exact False.elim (RealField.lt_irrefl 0 hW)
      · exact False.elim (RealField.lt_irrefl 0 (RealField.lt_trans 0 _ 0 hW (mul_neg_of_pos_of_neg hdg_s h)))
  have hβ_alt : ∀ (k : Nat) (hk : k < βs.length),
      HasSign (if k % 2 == 0 then ((βs.length - 1) % 2 == 0) else !((βs.length - 1) % 2 == 0))
        (evalPoly f (βs[k]'hk)) := fun k hk => by
    rw [← parity_sub_alt (βs.length - 1) k (by omega)]
    exact hf_sign_β k hk
  obtain ⟨αs0, hα0_len, hα0_inc, hα0_r, hα0_int⟩ := ivt_gaps f βs ((βs.length - 1) % 2 == 0) hg.inc hβ_alt
  rcases hd with hd_eq | hd_sub
  · -- d = βs.length: find one more root α_left < βs[0]!
    obtain ⟨M_neg, hM_lt, hMn_s⟩ := exists_large_neg_sign f hf_ne (by simpa [hf_len] using hf_top) (βs[0]'hβ_pos)
    have hMn_opp : HasSign (!((βs.length - 1) % 2 == 0)) (evalPoly f M_neg) := by
      have hlen_eq : f.length - 1 = (βs.length - 1) + 1 := by omega
      rw [hlen_eq, parity_flip] at hMn_s; exact hMn_s
    have hβ0_s : HasSign (!(!((βs.length - 1) % 2 == 0))) (evalPoly f (βs[0]'hβ_pos)) := by
      have h := hf_sign_β 0 hβ_pos; simpa [Bool.not_not] using h
    obtain ⟨α_left, _, hαl_lt, hαl_r⟩ := ivt_hasSign hM_lt hMn_opp hβ0_s
    have hαl_lt_all : ∀ a ∈ αs0, α_left < a := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have h1 := (hα0_int i (by omega)).1
      by_cases hi0 : i = 0
      · subst hi0; exact RealField.lt_trans α_left (βs[0]'hβ_pos) _ hαl_lt h1
      · exact RealField.lt_trans α_left (βs[0]'hβ_pos) _ hαl_lt
          (RealField.lt_trans (βs[0]'hβ_pos) _ _ (List.pairwise_iff_getElem.mp hg.inc 0 i hβ_pos (by omega) (by omega)) h1)
    have hα_inc : (α_left :: αs0).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨hαl_lt_all, hα0_inc⟩
    have hα_r : ∀ a ∈ α_left :: αs0, evalPoly f a = 0 := fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha'; exact hαl_r; exact hα0_r a ha'
    have hα_len : (α_left :: αs0).length = d := by simp [hα0_len]; omega
    refine ⟨α_left :: αs0, ⟨by omega, by simpa [hα_len] using hsum_top, hα_inc, hα_r⟩, hg,
            Or.inl ⟨by omega, ?_⟩⟩
    intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      refine ⟨hαl_lt, fun hi1 => ?_⟩
      exact (hα0_int 0 (by omega)).1
    | succ i' =>
      simp only [List.getElem_cons_succ]
      refine ⟨(hα0_int i' (by omega)).2, fun hi1 => (hα0_int (i' + 1) (by omega)).1⟩
  · -- βs.length = d + 1: αs0 already has all d roots!
    have hα_len : αs0.length = d := by omega
    refine ⟨αs0, ⟨by omega, by simpa [hα_len] using hsum_top, hα0_inc, hα0_r⟩, hg,
            Or.inr ⟨by omega, fun i hi => hα0_int i (by omega)⟩⟩

/-- **Lemma 1.2(3) (Sum of an interlacing pair):** If `f <_{str} g` (with `deg g ≥ 1`), then
    `f + g` has simple roots with `f <_{str} f + g <_{str} g`. -/
theorem interlacing_sum {f αs g βs : List R}
    (h : StrictInterlaces f αs g βs) (hβ_pos : 0 < βs.length) :
    ∃ γs : List R, StrictInterlaces f αs (polyAdd f g) γs ∧ StrictInterlaces (polyAdd f g) γs g βs := by
  obtain ⟨hf, hg, hord⟩ := h
  have hsum_len : (polyAdd f g).length = βs.length + 1 := by
    rw [polyAdd_len_eq, hf.len, hg.len]
    rcases hord with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
  have hsum_top : (0 : R) < (polyAdd f g)[βs.length]'(by omega) := by
    rw [polyAdd_getElem f g βs.length (by rw [hf.len, hg.len]; rcases hord with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega)]
    have h2 : βs.length < g.length := by rw [hg.len]; omega
    simp only [h2, dite_true]
    by_cases h1 : βs.length < f.length
    · simp only [h1, dite_true]
      have heq : βs.length = αs.length := by rw [hf.len] at h1; rcases hord with ⟨he, _⟩ | ⟨he, _⟩ <;> omega
      exact add_pos_r (by simpa [heq] using hf.top_pos) hg.top_pos
    · simp only [h1, dite_false, RealField.zero_add]; exact hg.top_pos
  have he : βs.length = αs.length ∨ βs.length = αs.length + 1 := by
    rcases hord with ⟨heq, _⟩ | ⟨heq, _⟩; exact Or.inl heq; exact Or.inr heq
  -- Note: polyAdd f g = polyAdd g f pointwise, so W(f+g, f) = W(g, f) > 0 and W(g, f+g) = W(g, f) > 0!
  obtain ⟨γs, hγ_left⟩ := strictInterlaces_of_wronskian_pos βs.length hf he hsum_len hsum_top (fun r _ => by
    rw [wronskian_add_left, wronskian_self, RealField.zero_add]
    exact wronskian_pos_of_strictInterlaces ⟨hf, hg, hord⟩ hβ_pos r)
  -- Now prove StrictInterlaces (polyAdd f g) γs g βs directly from left_cone + uniqueness of roots (or directly)!
  -- Even cleaner: at every root γs[i] of (f + g), W(g, f + g)(γs[i]) = W(g, f)(γs[i]) > 0!
  -- Wait: left_cone gives ∃ γs', StrictInterlaces (f+g) γs' g βs; and since γs and γs' are BOTH
  -- strictly increasing root lists of the SAME degree-(βs.length) polynomial `polyAdd f g`, γs = γs'!
  obtain ⟨γs', hγ_right⟩ := left_cone βs.length ⟨hf, hg, hord⟩ hβ_pos
    (fun x => Or.inr (wronskian_self g x)) (Or.inl rfl) hsum_len hsum_top
  -- Prove γs = γs' (any two strictly increasing full root lists of the same polynomial are equal!):
  have huniq : ∀ (p r1 r2 : List R), HasSimpleRoots p r1 → HasSimpleRoots p r2 → r1 = r2 := by
    intro p r1 r2 hr1 hr2
    have hmem1 : ∀ x ∈ r1, x ∈ r2 := by
      intro x hx
      by_cases hmem : x ∈ r2
      · exact hmem
      · exfalso
        have hnot : x ∉ r2 := hmem
        have h0 : evalPoly p x = 0 := hr1.roots x hx
        rw [hr2.factor x] at h0
        have hprod_ne : prodLinear r2 x ≠ 0 := by
          clear hr1 hr2 h0 hx hmem
          induction r2 with
          | nil => exact RealField.zero_ne_one.symm
          | cons a as iha =>
            have hxa : x ≠ a := fun h => hnot (h ▸ List.Mem.head _)
            have hsub : x - a ≠ 0 := by
              intro h; have h1 := congrArg (fun z => z + a) h
              rw [sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r, RealField.zero_add] at h1
              exact hxa h1
            have hr := iha (fun h => hnot (List.Mem.tail _ h))
            change (x - a) * prodLinear as x ≠ 0
            intro hm; have h1 := congrArg (fun z => RealField.inv (x - a) * z) hm
            rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv (x - a)) (x - a),
                RealField.mul_inv_cancel _ hsub, RealField.one_mul, mul_zero_r] at h1
            exact hr h1
        have hlc_ne := ne_zero_of_pos hr2.top_pos
        have h1 := congrArg (fun z => RealField.inv (p[r2.length]'(by have := hr2.len; omega)) * z) h0
        rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv _) _,
            RealField.mul_inv_cancel _ hlc_ne, RealField.one_mul, mul_zero_r] at h1
        exact hprod_ne h1
    have hmem2 : ∀ x ∈ r2, x ∈ r1 := by
      intro x hx
      by_cases hmem : x ∈ r1
      · exact hmem
      · exfalso
        have hnot : x ∉ r1 := hmem
        have h0 : evalPoly p x = 0 := hr2.roots x hx
        rw [hr1.factor x] at h0
        have hprod_ne : prodLinear r1 x ≠ 0 := by
          clear hr1 hr2 h0 hx hmem1 hmem
          induction r1 with
          | nil => exact RealField.zero_ne_one.symm
          | cons a as iha =>
            have hxa : x ≠ a := fun h => hnot (h ▸ List.Mem.head _)
            have hsub : x - a ≠ 0 := by
              intro h; have h1 := congrArg (fun z => z + a) h
              rw [sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r, RealField.zero_add] at h1
              exact hxa h1
            have hr := iha (fun h => hnot (List.Mem.tail _ h))
            change (x - a) * prodLinear as x ≠ 0
            intro hm; have h1 := congrArg (fun z => RealField.inv (x - a) * z) hm
            rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv (x - a)) (x - a),
                RealField.mul_inv_cancel _ hsub, RealField.one_mul, mul_zero_r] at h1
            exact hr h1
        have hlc_ne := ne_zero_of_pos hr1.top_pos
        have h1 := congrArg (fun z => RealField.inv (p[r1.length]'(by have := hr1.len; omega)) * z) h0
        rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv _) _,
            RealField.mul_inv_cancel _ hlc_ne, RealField.one_mul, mul_zero_r] at h1
        exact hprod_ne h1
    -- Two strictly increasing lists with the same elements are equal!
    suffices hsort : ∀ (l1 l2 : List R), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
        (∀ x ∈ l1, x ∈ l2) → (∀ x ∈ l2, x ∈ l1) → l1 = l2 by
      exact hsort r1 r2 hr1.inc hr2.inc hmem1 hmem2
    intro l1; induction l1 with
    | nil =>
      intro l2 _ _ _ h2
      cases l2 with
      | nil => rfl
      | cons b _ => exfalso; exact List.not_mem_nil (h2 b (List.Mem.head _))
    | cons a as iha =>
      intro l2 h1 h2 hm1 hm2
      cases l2 with
      | nil => exfalso; exact List.not_mem_nil (hm1 a (List.Mem.head _))
      | cons b bs =>
        have ha_lt := (List.pairwise_cons.mp h1).1
        have hb_lt := (List.pairwise_cons.mp h2).1
        have hab : a = b := by
          rcases List.mem_cons.mp (hm1 a (List.Mem.head _)) with h | ha_bs
          · exact h
          · rcases List.mem_cons.mp (hm2 b (List.Mem.head _)) with h | hb_as
            · exact h.symm
            · exact False.elim (RealField.lt_irrefl a (RealField.lt_trans a b a (ha_lt b hb_as) (hb_lt a ha_bs)))
        subst hab
        congr 1
        apply iha bs (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
        · intro x hx
          rcases List.mem_cons.mp (hm1 x (List.Mem.tail _ hx)) with rfl | hx'
          · exact False.elim (RealField.lt_irrefl x (ha_lt x hx))
          · exact hx'
        · intro x hx
          rcases List.mem_cons.mp (hm2 x (List.Mem.tail _ hx)) with rfl | hx'
          · exact False.elim (RealField.lt_irrefl x (hb_lt x hx))
          · exact hx'
  have hge_eq : γs = γs' := huniq (polyAdd f g) γs γs' hγ_left.2.1 hγ_right.1
  rw [← hge_eq] at hγ_right
  exact ⟨γs, hγ_left, hγ_right⟩

/-- **Lemma 1.3 (Shift / Multiplication by `t`):**
    For negative-rooted `f, g`, `f <_{str} g ↔ g <_{str} t * f`. -/
theorem shift_mulX_iff {f αs g βs : List R}
    (hf_neg : ∀ a ∈ αs, a < 0) (hg_neg : ∀ b ∈ βs, b < 0) :
    StrictInterlaces f αs g βs ↔ StrictInterlaces g βs (polyMulX f) (αs ++ [0]) := by
  have hmulX_roots : HasSimpleRoots f αs → HasSimpleRoots (polyMulX f) (αs ++ [0]) := by
    intro hf
    refine ⟨by simp [polyMulX, hf.len], ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, polyMulX, List.getElem_cons_succ]
      exact hf.top_pos
    · rw [List.pairwise_append]; refine ⟨hf.inc, List.pairwise_singleton _ _, ?_⟩
      intro a ha z hz; simp at hz; rw [hz]; exact hf_neg a ha
    · intro r hr; rw [evalPoly_mulX]
      rcases List.mem_append.mp hr with hr' | hr'
      · rw [hf.roots r hr', mul_zero_r]
      · simp at hr'; rw [hr', zero_mul_r]
  have hmulX_unroots : HasSimpleRoots (polyMulX f) (αs ++ [0]) → HasSimpleRoots f αs := by
    intro htf
    refine ⟨by have := htf.len; simp [polyMulX] at this; omega, ?_, ?_, ?_⟩
    · have htop := htf.top_pos
      simp only [List.length_append, List.length_singleton, polyMulX, List.getElem_cons_succ] at htop
      exact htop
    · exact (List.pairwise_append.mp htf.inc).1
    · intro r hr
      have h0 := htf.roots r (List.mem_append_left _ hr)
      rw [evalPoly_mulX] at h0
      have hr_ne := ne_zero_of_neg (hf_neg r hr)
      have h1 := congrArg (fun z => RealField.inv r * z) h0
      rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv r) r,
          RealField.mul_inv_cancel r hr_ne, RealField.one_mul, mul_zero_r] at h1
      exact h1
  constructor
  · rintro ⟨hf, hg, hord⟩
    refine ⟨hg, hmulX_roots hf, ?_⟩
    rcases hord with ⟨heq, hstep⟩ | ⟨heq, hstep⟩
    · right
      refine ⟨by simp [heq], fun i hi => ?_⟩
      have hget0 : (αs ++ [0])[i]'(by simp; omega) = αs[i]'(by omega) := by simp [show i < αs.length by omega]
      rw [hget0]
      refine ⟨(hstep i (by omega)).1, ?_⟩
      by_cases hlast : i + 1 = αs.length
      · have hget1 : (αs ++ [0])[i + 1]'(by simp; omega) = 0 := by simp [hlast]
        rw [hget1]; exact hg_neg _ (List.getElem_mem hi)
      · have hlt : i + 1 < αs.length := by omega
        have hget1 : (αs ++ [0])[i + 1]'(by simp; omega) = αs[i + 1]'hlt := by simp [hlt]
        rw [hget1]; exact (hstep i (by omega)).2 hlt
    · left
      refine ⟨by simp [heq], fun i hi => ?_⟩
      by_cases hlast : i = αs.length
      · subst hlast
        have hget : (αs ++ [0])[αs.length]'(by simp) = 0 := by simp
        rw [hget]
        exact ⟨hg_neg _ (List.getElem_mem hi), fun hi1 => by omega⟩
      · have hlt : i < αs.length := by omega
        have hget : (αs ++ [0])[i]'(by simp; omega) = αs[i]'hlt := by simp [hlt]
        exact ⟨by rw [hget]; exact (hstep i hlt).1, fun _ => by rw [hget]; exact (hstep i hlt).2⟩
  · rintro ⟨hg, htf, hord⟩
    refine ⟨hmulX_unroots htf, hg, ?_⟩
    rcases hord with ⟨heq, hstep⟩ | ⟨heq, hstep⟩
    · right
      have hlen : βs.length = αs.length + 1 := by simp at heq; omega
      refine ⟨hlen, fun i hi => ?_⟩
      have hget : (αs ++ [0])[i]'(by simp; omega) = αs[i]'hi := by simp [hi]
      have h1 := (hstep i (by omega)).1
      have h2 := (hstep i (by omega)).2 (by omega)
      rw [hget] at h1 h2
      exact ⟨h1, h2⟩
    · left
      have hlen : βs.length = αs.length := by simp at heq; omega
      refine ⟨hlen, fun i hi => ?_⟩
      have hget0 : (αs ++ [0])[i]'(by simp; omega) = αs[i]'hi := by simp [hi]
      have h1 := (hstep i (by omega)).1
      rw [hget0] at h1
      refine ⟨h1, fun hi1 => ?_⟩
      have h2 := (hstep i (by omega)).2
      have hget1 : (αs ++ [0])[i + 1]'(by simp; omega) = αs[i + 1]'hi1 := by simp [hi1]
      rw [hget1] at h2; exact h2

/-- **Lemma 1.4 (Sandwich Lemma):** If `f1 <_{str} f2 <_{str} f3` (all same degree `d`),
    `f1 <_{str} g`, and `f3 <_{str} g`, then `f2 <_{str} g`. -/
theorem sandwich_lemma {f1 α1 f2 α2 f3 α3 g βs : List R}
    (h12 : StrictInterlaces f1 α1 f2 α2)
    (h23 : StrictInterlaces f2 α2 f3 α3)
    (h1g : StrictInterlaces f1 α1 g βs)
    (h3g : StrictInterlaces f3 α3 g βs)
    (heq12 : α2.length = α1.length)
    (heq23 : α3.length = α2.length) :
    StrictInterlaces f2 α2 g βs := by
  have hle12 : ∀ (i : Nat) (hi : i < α1.length), α1[i]'hi < α2[i]'(by omega) := by
    intro i hi
    rcases h12.2.2 with ⟨_, hstep⟩ | ⟨heq, _⟩
    · exact (hstep i hi).1
    · omega
  have hle23 : ∀ (i : Nat) (hi : i < α2.length), α2[i]'hi < α3[i]'(by omega) := by
    intro i hi
    rcases h23.2.2 with ⟨_, hstep⟩ | ⟨heq, _⟩
    · exact (hstep i hi).1
    · omega
  refine ⟨h12.2.1, h1g.2.1, ?_⟩
  rcases h1g.2.2 with ⟨heq1, hstep1⟩ | ⟨heq1, hstep1⟩
  · left
    refine ⟨by omega, fun i hi => ?_⟩
    rcases h3g.2.2 with ⟨_, hstep3⟩ | ⟨heq3, _⟩
    · refine ⟨RealField.lt_trans _ (α3[i]'(by omega)) _ (hle23 i hi) (hstep3 i (by omega)).1, fun hi1 => ?_⟩
      exact RealField.lt_trans _ (α1[i + 1]'(by omega)) _ ((hstep1 i (by omega)).2 (by omega)) (hle12 (i + 1) (by omega))
    · omega
  · right
    refine ⟨by omega, fun i hi => ?_⟩
    rcases h3g.2.2 with ⟨heq3, _⟩ | ⟨_, hstep3⟩
    · omega
    · exact ⟨RealField.lt_trans _ (α1[i]'(by omega)) _ (hstep1 i (by omega)).1 (hle12 i (by omega)),
             RealField.lt_trans _ (α3[i]'(by omega)) _ (hle23 i hi) (hstep3 i (by omega)).2⟩

end Interlacing

end OrderedBigBlocks.J2
