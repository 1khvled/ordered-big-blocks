/-
  OrderedBigBlocks/Wronskian.lean
  Polynomial multiplication, Wronskian, derivative sign at simple roots,
  Rolle's theorem on `t * p`, Obreschkoff positive combinations, and
  Lemma S1 (`D_1` preserves strict interlacing).
-/
import OrderedBigBlocks.RealPoly

namespace OrderedBigBlocks.RealPoly

section Wronskian
variable {R : Type} [RealField R]

def polyNeg (p : List R) : List R := p.map (fun a => -a)
def polySub (a b : List R) : List R := polyAdd a (polyNeg b)

def polyMul : List R → List R → List R
  | [], _ => []
  | c :: cs, b => polyAdd (polyScale c b) (polyMulX (polyMul cs b))

def polyWronskian (f g : List R) : List R :=
  polySub (polyMul (polyDeriv f) g) (polyMul f (polyDeriv g))

def D1 (p : List R) : List R := polyDeriv (polyMulX p)
def D2 (p : List R) : List R := polyAdd p (D1 p)

theorem evalPoly_neg (p : List R) (x : R) : evalPoly (polyNeg p) x = -evalPoly p x := by
  induction p with
  | nil => simp [polyNeg, evalPoly_nil, neg_zero_r]
  | cons a as ih =>
    change (-a) + x * evalPoly (polyNeg as) x = -(a + x * evalPoly as x)
    rw [ih, mul_neg_r, ← neg_add_r]

theorem evalPoly_sub (a b : List R) (x : R) :
    evalPoly (polySub a b) x = evalPoly a x - evalPoly b x := by
  unfold polySub; rw [evalPoly_add, evalPoly_neg]; rfl

theorem evalPoly_mul (a b : List R) (x : R) :
    evalPoly (polyMul a b) x = evalPoly a x * evalPoly b x := by
  induction a with
  | nil => simp [polyMul, evalPoly_nil, zero_mul_r]
  | cons c cs ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly_mulX, evalPoly_cons, ih]
    rw [right_distrib_r, RealField.mul_assoc]

theorem evalPoly_wronskian (f g : List R) (x : R) :
    evalPoly (polyWronskian f g) x =
    evalPoly (polyDeriv f) x * evalPoly g x - evalPoly f x * evalPoly (polyDeriv g) x := by
  unfold polyWronskian; rw [evalPoly_sub, evalPoly_mul, evalPoly_mul]

theorem evalPoly_D1 (p : List R) (x : R) :
    evalPoly (D1 p) x = evalPoly p x + x * evalPoly (polyDeriv p) x :=
  evalPoly_deriv_mulX p x

theorem evalPoly_D2 (p : List R) (x : R) :
    evalPoly (D2 p) x = evalPoly p x + evalPoly (D1 p) x :=
  evalPoly_add p (D1 p) x

theorem D1_len (p : List R) : (D1 p).length = p.length := by
  simp [D1, polyDeriv_len, polyMulX]

theorem D2_len (p : List R) : (D2 p).length ≤ p.length := by
  unfold D2
  have h := polyAdd_len p (D1 p)
  rw [D1_len] at h
  omega

/-- Product rule for `(x - r) * q(x)`: `((x - r) * q)' = q + (x - r) * q'`. -/
theorem evalPoly_deriv_linear_mul (r : R) (q : List R) (x : R) :
    evalPoly (polyDeriv (polySub (polyMulX q) (polyScale r q))) x =
    evalPoly q x + (x - r) * evalPoly (polyDeriv q) x := by
  unfold polySub
  rw [evalPoly_deriv_add, evalPoly_deriv_mulX]
  have hneg : polyNeg (polyScale r q) = polyScale (-r) q := by
    induction q with
    | nil => rfl
    | cons a as ih =>
      change (-(r * a)) :: polyNeg (polyScale r as) = ((-r) * a) :: polyScale (-r) as
      rw [neg_mul_r, ih]
  rw [hneg, evalPoly_deriv_scale, sub_mul_r, neg_mul_r, sub_eq_add_neg, RealField.add_assoc]

def prodLinearDeriv (rs : List R) (x : R) : R :=
  match rs with
  | [] => 0
  | r :: rest => prodLinear rest x + (x - r) * prodLinearDeriv rest x

def prodLinearPoly : List R → List R
  | [] => [1]
  | r :: rest => polySub (polyMulX (prodLinearPoly rest)) (polyScale r (prodLinearPoly rest))

theorem evalPoly_prodLinearPoly (rs : List R) (x : R) :
    evalPoly (prodLinearPoly rs) x = prodLinear rs x := by
  induction rs with
  | nil =>
    simp [prodLinearPoly, prodLinear, evalPoly_cons, evalPoly_nil, mul_zero_r, add_zero_r]
  | cons r rest ih =>
    simp only [prodLinearPoly, prodLinear, List.foldr_cons, evalPoly_sub, evalPoly_mulX,
               evalPoly_scale, ih, ← sub_mul_r]

theorem evalPoly_deriv_prodLinearPoly (rs : List R) (x : R) :
    evalPoly (polyDeriv (prodLinearPoly rs)) x = prodLinearDeriv rs x := by
  induction rs with
  | nil =>
    simp [prodLinearPoly, prodLinearDeriv, polyDeriv, polyDerivAux, evalPoly_nil]
  | cons r rest ih =>
    simp only [prodLinearPoly, prodLinearDeriv]
    rw [evalPoly_deriv_linear_mul, evalPoly_prodLinearPoly, ih]

theorem ofNatR_lt_ofNatR {m n : Nat} (h : m < n) : (ofNatR m : R) < ofNatR n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [ofNatR_succ]
    by_cases hmk : m = k
    · subst hmk
      have h1 := RealField.add_lt_add_left (0 : R) 1 (ofNatR m) zero_lt_one_r
      rw [add_zero_r] at h1; exact h1
    · have hlt := ih (by omega)
      have h1 := RealField.add_lt_add_left (0 : R) 1 (ofNatR k) zero_lt_one_r
      rw [add_zero_r] at h1
      exact RealField.lt_trans _ (ofNatR k) _ hlt h1

/-- If a polynomial vanishes at all nonzero `x : R`, then it vanishes at `0` too (hence everywhere). -/
theorem evalPoly_zero_of_eval_nonzero_zero (p : List R) (h : ∀ x : R, x ≠ 0 → evalPoly p x = 0) :
    evalPoly p 0 = 0 := by
  let rs : List R := (List.range p.length).map (fun k => ofNatR (k + 1))
  have hrs_len : rs.length = p.length := by simp [rs]
  have hrs_inc : rs.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [rs, List.getElem_map, List.getElem_range]
    exact ofNatR_lt_ofNatR (by omega)
  have hrs_ne : rs.Pairwise (· ≠ ·) :=
    hrs_inc.imp (fun {a b} hab (heq : a = b) => RealField.lt_irrefl a (heq ▸ hab))
  have hrs_roots : ∀ r ∈ rs, evalPoly p r = 0 := by
    intro r hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
    exact h _ (ne_zero_of_pos (ofNatR_pos (k + 1) (Nat.succ_pos k)))
  obtain ⟨c, hc⟩ := poly_factor_of_roots rs p (by omega) hrs_roots hrs_ne
  let big : R := ofNatR (p.length + 1)
  have hbig0 : evalPoly p big = 0 := h big (ne_zero_of_pos (ofNatR_pos _ (Nat.succ_pos _)))
  have hprod_pos : (0 : R) < prodLinear rs big := by
    have h1 := prodLinear_sign rs big rs.length (fun i => by
      simp only [i.2, ite_true]
      have hget : rs[i] = ofNatR (R := R) (i.1 + 1) := by
        simp [rs]
      rw [hget]
      exact ofNatR_lt_ofNatR (R := R) (by have := i.2; simp [rs] at this; omega))
    simp only [Nat.sub_self, Nat.zero_mod, beq_self_eq_true, HasSign, ite_true] at h1
    exact h1
  rw [hc big] at hbig0
  have hc0 : c = 0 := by
    rcases RealField.lt_total c (0 : R) with hlt | heq | hgt
    · exfalso; have hneg := mul_neg_of_neg_of_pos hlt hprod_pos; rw [hbig0] at hneg; exact RealField.lt_irrefl 0 hneg
    · exact heq
    · exfalso; have hpos := RealField.mul_pos c _ hgt hprod_pos; rw [hbig0] at hpos; exact RealField.lt_irrefl 0 hpos
  rw [hc 0, hc0, zero_mul_r]

theorem poly_all_zero_of_eval_zero :
    ∀ (p : List R), (∀ x : R, evalPoly p x = 0) → ∀ c ∈ p, c = 0 := by
  intro p
  induction p with
  | nil => intro _ _ hc; cases hc
  | cons a as ih =>
    intro h c hc
    have ha0 : a = 0 := by
      have h0 := h 0; rw [evalPoly_cons, zero_mul_r, add_zero_r] at h0; exact h0
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ha0
    · apply ih _ c hc'
      have hnz : ∀ x : R, x ≠ 0 → evalPoly as x = 0 := by
        intro x hx
        have h1 := h x; rw [evalPoly_cons, ha0, RealField.zero_add] at h1
        have h2 := congrArg (fun z => RealField.inv x * z) h1
        rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv x) x,
            RealField.mul_inv_cancel x hx, RealField.one_mul, mul_zero_r] at h2
        exact h2
      intro x
      by_cases hx : x = 0
      · subst hx; exact evalPoly_zero_of_eval_nonzero_zero as hnz
      · exact hnz x hx

theorem evalPoly_deriv_eq_zero_of_all_zero (p : List R) (h : ∀ c ∈ p, c = 0) (x : R) :
    evalPoly (polyDeriv p) x = 0 := by
  suffices haux : ∀ (k : Nat) (q : List R), (∀ c ∈ q, c = 0) → evalPoly (polyDerivAux k q) x = 0 by
    cases p with
    | nil => rfl
    | cons _ cs => exact haux 1 cs (fun c hc => h c (List.Mem.tail _ hc))
  intro k q
  induction q generalizing k with
  | nil => intro _; rfl
  | cons q0 qs ih =>
    intro hq
    have hq0 : q0 = 0 := hq q0 (List.Mem.head _)
    have hqs : ∀ c ∈ qs, c = 0 := fun c hc => hq c (List.Mem.tail _ hc)
    change polyDerivAux.ofNatAux (R := R) k * q0 + x * evalPoly (polyDerivAux (k + 1) qs) x = 0
    rw [hq0, ih (k + 1) hqs, mul_zero_r, mul_zero_r, RealField.zero_add]

/-- Two polynomials that agree pointwise everywhere have identical derivatives everywhere. -/
theorem evalPoly_deriv_eq_of_eval_eq (p q : List R) (h : ∀ x : R, evalPoly p x = evalPoly q x) (x : R) :
    evalPoly (polyDeriv p) x = evalPoly (polyDeriv q) x := by
  have hsub0 : ∀ y : R, evalPoly (polySub p q) y = 0 := fun y => by
    rw [evalPoly_sub, h y, sub_self_r]
  have hall := poly_all_zero_of_eval_zero (polySub p q) hsub0
  have hd0 := evalPoly_deriv_eq_zero_of_all_zero (polySub p q) hall x
  have hlin : evalPoly (polyDeriv (polySub p q)) x =
              evalPoly (polyDeriv p) x - evalPoly (polyDeriv q) x := by
    unfold polySub
    rw [evalPoly_deriv_add]
    have hneg : polyNeg q = polyScale (-(1 : R)) q := by
      clear h hsub0 hall hd0
      induction q with
      | nil => rfl
      | cons a as ih =>
        change (-a) :: polyNeg as = ((-(1 : R)) * a) :: polyScale (-(1 : R)) as
        rw [neg_mul_r, RealField.one_mul, ih]
    rw [hneg, evalPoly_deriv_scale, neg_mul_r, RealField.one_mul]
    rfl
  rw [hlin] at hd0
  have h1 := congrArg (fun z => z + evalPoly (polyDeriv q) x) hd0
  rw [sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r,
      RealField.zero_add] at h1
  exact h1

/-- Sign of `prodLinearDeriv rs (rs[i])` when `rs` is strictly increasing: `(-1)^{rs.length - 1 - i}`. -/
theorem prodLinearDeriv_sign (rs : List R) (hinc : rs.Pairwise (· < ·)) :
    ∀ (i : Nat) (hi : i < rs.length),
      HasSign ((rs.length - 1 - i) % 2 == 0) (prodLinearDeriv rs (rs[i]'hi)) := by
  induction rs with
  | nil => intro i hi; cases hi
  | cons r rest ih =>
    intro i hi
    have hr_lt : ∀ r' ∈ rest, r < r' := (List.pairwise_cons.mp hinc).1
    have hrest_inc : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, prodLinearDeriv, sub_self_r, zero_mul_r, add_zero_r,
                 List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
      have hord : ∀ j : Fin rest.length, if j.1 < 0 then rest[j] < r else r < rest[j] := fun j => by
        simp only [Nat.not_lt_zero, ite_false]
        exact hr_lt rest[j] (List.getElem_mem j.2)
      have h := prodLinear_sign rest r 0 hord
      simpa using h
    | succ i' =>
      simp only [List.getElem_cons_succ, prodLinearDeriv, List.length_cons, Nat.add_sub_cancel]
      have hi' : i' < rest.length := by simp at hi; omega
      have hprod0 : prodLinear rest (rest[i']'hi') = 0 := by
        -- prodLinear vanishes at any element of rest
        suffices hz : ∀ (ls : List R) (x : R), x ∈ ls → prodLinear ls x = 0 from
          hz rest (rest[i']'hi') (List.getElem_mem hi')
        intro ls x hx
        induction ls with
        | nil => cases hx
        | cons a as ihl =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · change (x - x) * prodLinear as x = 0; rw [sub_self_r, zero_mul_r]
          · change (x - a) * prodLinear as x = 0; rw [ihl hx', mul_zero_r]
      rw [hprod0, RealField.zero_add]
      have hdiff_pos : (0 : R) < rest[i']'hi' - r := sub_pos_of_lt (hr_lt _ (List.getElem_mem hi'))
      have hih := ih hrest_inc i' hi'
      have hidx : rest.length - (i' + 1) = rest.length - 1 - i' := by omega
      rw [hidx]
      exact hasSign_mul_pos hdiff_pos hih

/-- Derivative sign at every root `rs[i]` of a polynomial `p` with `p.length ≤ rs.length + 1`,
    strictly increasing negative roots `rs`, and `p(0) > 0`. -/
theorem poly_deriv_sign_at_neg_root (p : List R) (rs : List R)
    (hlen : p.length ≤ rs.length + 1)
    (hroots : ∀ r ∈ rs, evalPoly p r = 0)
    (hinc : rs.Pairwise (· < ·))
    (hneg : ∀ r ∈ rs, r < 0)
    (hp0 : (0 : R) < evalPoly p 0)
    (i : Nat) (hi : i < rs.length) :
    HasSign ((rs.length - 1 - i) % 2 == 0) (evalPoly (polyDeriv p) (rs[i]'hi)) := by
  have hpair_ne : rs.Pairwise (· ≠ ·) :=
    hinc.imp (fun {a b} hab (h : a = b) => RealField.lt_irrefl a (h ▸ hab))
  obtain ⟨c, hc⟩ := poly_factor_of_roots rs p hlen hroots hpair_ne
  have hprod0 : (0 : R) < prodLinear rs 0 := by
    have h1 := prodLinear_sign rs 0 rs.length (fun j => by
      simp only [j.2, ite_true]; exact hneg rs[j] (List.getElem_mem j.2))
    simp only [Nat.sub_self, Nat.zero_mod, beq_self_eq_true, HasSign, ite_true] at h1
    exact h1
  have hc_pos : (0 : R) < c := by
    rw [hc 0] at hp0
    rcases RealField.lt_total (0 : R) c with h | h | h
    · exact h
    · rw [← h, zero_mul_r] at hp0; exact False.elim (RealField.lt_irrefl 0 hp0)
    · have hng := mul_neg_of_neg_of_pos h hprod0
      exact False.elim (RealField.lt_irrefl 0 (RealField.lt_trans 0 (c * prodLinear rs 0) 0 hp0 hng))
  have hpeq : ∀ x : R, evalPoly p x = evalPoly (polyScale c (prodLinearPoly rs)) x := fun x => by
    rw [hc x, evalPoly_scale, evalPoly_prodLinearPoly]
  rw [evalPoly_deriv_eq_of_eval_eq p (polyScale c (prodLinearPoly rs)) hpeq (rs[i]'hi),
      evalPoly_deriv_scale, evalPoly_deriv_prodLinearPoly]
  exact hasSign_mul_pos hc_pos (prodLinearDeriv_sign rs hinc i hi)

/-- A nonzero polynomial of length `≤ rs.length + 1` with `rs.length` distinct roots has NO multiple roots. -/
theorem poly_no_double_root (p : List R) (rs : List R)
    (hlen : p.length ≤ rs.length + 1)
    (hroots : ∀ r ∈ rs, evalPoly p r = 0)
    (hinc : rs.Pairwise (· < ·))
    (hne : ∃ x : R, evalPoly p x ≠ 0) :
    ∀ x : R, ¬ (evalPoly p x = 0 ∧ evalPoly (polyDeriv p) x = 0) := by
  have hpair_ne : rs.Pairwise (· ≠ ·) :=
    hinc.imp (fun {a b} hab (h : a = b) => RealField.lt_irrefl a (h ▸ hab))
  obtain ⟨c, hc⟩ := poly_factor_of_roots rs p hlen hroots hpair_ne
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨x0, hx0⟩ := hne
    rw [hc x0, hc0, zero_mul_r] at hx0
    exact hx0 rfl
  intro x ⟨hpx, hdpx⟩
  -- x must be in rs (otherwise prodLinear rs x ≠ 0, so c * prodLinear rs x ≠ 0)
  have hmem : x ∈ rs := by
    by_cases hm : x ∈ rs
    · exact hm
    · exfalso
      have hprod_ne : prodLinear rs x ≠ 0 := by
        clear hlen hroots hinc hpair_ne hc hc_ne hpx hdpx
        induction rs with
        | nil => exact RealField.zero_ne_one.symm
        | cons r rest ih =>
          have hxr : x ≠ r := fun h => hm (h ▸ List.Mem.head _)
          have hsub : x - r ≠ 0 := by
            intro h
            have h1 := congrArg (fun z => z + r) h
            rw [sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r,
                RealField.zero_add] at h1
            exact hxr h1
          have hrest : prodLinear rest x ≠ 0 := ih (fun h => hm (List.Mem.tail _ h))
          change (x - r) * prodLinear rest x ≠ 0
          intro hmul
          have h1 := congrArg (fun z => RealField.inv (x - r) * z) hmul
          rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv (x - r)) (x - r),
              RealField.mul_inv_cancel _ hsub, RealField.one_mul, mul_zero_r] at h1
          exact hrest h1
      rw [hc x] at hpx
      have h1 := congrArg (fun z => RealField.inv c * z) hpx
      rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv c) c,
          RealField.mul_inv_cancel _ hc_ne, RealField.one_mul, mul_zero_r] at h1
      exact hprod_ne h1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hpeq : ∀ y : R, evalPoly p y = evalPoly (polyScale c (prodLinearPoly rs)) y := fun y => by
    rw [hc y, evalPoly_scale, evalPoly_prodLinearPoly]
  rw [evalPoly_deriv_eq_of_eval_eq p (polyScale c (prodLinearPoly rs)) hpeq (rs[i]'hi),
      evalPoly_deriv_scale, evalPoly_deriv_prodLinearPoly] at hdpx
  have hsign := prodLinearDeriv_sign rs hinc i hi
  have hd_ne : prodLinearDeriv rs (rs[i]'hi) ≠ 0 := by
    cases h : ((rs.length - 1 - i) % 2 == 0) <;> rw [h] at hsign
    · exact ne_zero_of_neg hsign
    · exact ne_zero_of_pos hsign
  have h1 := congrArg (fun z => RealField.inv c * z) hdpx
  rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv c) c,
      RealField.mul_inv_cancel _ hc_ne, RealField.one_mul, mul_zero_r] at h1
  exact hd_ne h1

/-- Rolle's theorem on a strictly increasing list of roots `rs` of `p`:
    produces `rs.length - 1` strictly increasing roots of `polyDeriv p` interlacing `rs`. -/
theorem rolle_list (p : List R) (rs : List R)
    (hinc : rs.Pairwise (· < ·))
    (hroots : ∀ r ∈ rs, evalPoly p r = 0) :
    ∃ (vs : List R) (hvs_len : vs.length = rs.length - 1),
      vs.Pairwise (· < ·) ∧
      (∀ v ∈ vs, evalPoly (polyDeriv p) v = 0) ∧
      (∀ (i : Nat) (hi : i + 1 < rs.length),
        rs[i]'(by omega) < vs[i]'(by omega) ∧ vs[i]'(by omega) < rs[i + 1]'hi) := by
  induction rs with
  | nil =>
    refine ⟨[], rfl, List.Pairwise.nil, fun _ h => False.elim (by cases h), fun _ hi => by simp at hi⟩
  | cons r rest ih =>
    cases rest with
    | nil =>
      refine ⟨[], rfl, List.Pairwise.nil, fun _ h => False.elim (by cases h), fun _ hi => by simp at hi⟩
    | cons r2 rest2 =>
      have hr12 : r < r2 := (List.pairwise_cons.mp hinc).1 r2 (List.Mem.head _)
      have hrest_inc : (r2 :: rest2).Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
      have hrest_r : ∀ x ∈ r2 :: rest2, evalPoly p x = 0 := fun x hx => hroots x (List.Mem.tail _ hx)
      obtain ⟨v0, hrv0, hv0r2, hv0_root⟩ :=
        RealField.rolle_poly p r r2 hr12 (hroots r (List.Mem.head _)) (hroots r2 (List.Mem.tail _ (List.Mem.head _)))
      obtain ⟨vs_rest, hlen_r, hinc_r, hroots_r, hint_r⟩ := ih hrest_inc hrest_r
      refine ⟨v0 :: vs_rest, by simp [hlen_r], ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, hinc_r⟩
        intro v hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        have hj1 : j + 1 < (r2 :: rest2).length := by omega
        have hstep := (hint_r j hj1).1
        by_cases hj0 : j = 0
        · subst hj0; exact RealField.lt_trans v0 r2 _ hv0r2 hstep
        · have hr2_lt : r2 < (r2 :: rest2)[j]'(by omega) :=
            List.pairwise_iff_getElem.mp hrest_inc 0 j (Nat.succ_pos _) (by omega) (by omega)
          exact RealField.lt_trans v0 r2 _ hv0r2 (RealField.lt_trans r2 _ _ hr2_lt hstep)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hv0_root
        · exact hroots_r v hv'
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact ⟨hrv0, hv0r2⟩
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hint_r i' (by simp only [List.length_cons] at hi ⊢; omega)

end Wronskian

end OrderedBigBlocks.RealPoly
