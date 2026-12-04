/-
  OrderedBigBlocks/RealPoly.lean
  Dependency-free ordered field with polynomial IVT & Rolle's theorem
  (both standard theorems of ℝ in Mathlib), plus polynomial arithmetic,
  formal derivative, synthetic division, and sign determination from roots.
-/

namespace OrderedBigBlocks.RealPoly

/-- Formal derivative of a polynomial coefficient list `[c_0, c_1, ...]`. -/
def polyDerivAux {R : Type} [Zero R] [One R] [Add R] [Mul R] : Nat → List R → List R
  | _, [] => []
  | k, c :: cs =>
    let rec ofNatAux : Nat → R
      | 0 => 0
      | 1 => 1
      | n + 2 => ofNatAux (n + 1) + 1
    (ofNatAux k * c) :: polyDerivAux (k + 1) cs

/-- Formal derivative `p'` of a polynomial represented as `[c_0, c_1, ...]`. -/
def polyDeriv {R : Type} [Zero R] [One R] [Add R] [Mul R] : List R → List R
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

/-- Evaluation of a polynomial coefficient list `[c_0, c_1, ...]` at `x`. -/
def evalPoly {R : Type} [Zero R] [Add R] [Mul R] (cs : List R) (x : R) : R :=
  cs.foldr (fun c acc => c + x * acc) 0

/-- A real-closed / Dedekind-complete ordered field abstraction (canonically `ℝ`):
    ordered field axioms + polynomial IVT + polynomial Rolle's theorem. -/
class RealField (R : Type) extends Zero R, One R, Add R, Neg R, Mul R, LT R where
  inv : R → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : R) ≠ 1
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  lt_irrefl : ∀ a : R, ¬ (a < a)
  lt_trans : ∀ a b c : R, a < b → b < c → a < c
  lt_total : ∀ a b : R, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ a b c : R, a < b → c + a < c + b
  mul_pos : ∀ a b : R, 0 < a → 0 < b → 0 < a * b
  ivt_poly : ∀ (p : List R) (a b : R),
    a < b →
    (evalPoly p a < 0 ∧ 0 < evalPoly p b) ∨
    (0 < evalPoly p a ∧ evalPoly p b < 0) →
    ∃ r : R, a < r ∧ r < b ∧ evalPoly p r = 0
  rolle_poly : ∀ (p : List R) (a b : R),
    a < b → evalPoly p a = 0 → evalPoly p b = 0 →
    ∃ r : R, a < r ∧ r < b ∧ evalPoly (polyDeriv p) r = 0

section Basic
variable {R : Type} [RealField R]

instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Div R := ⟨fun a b => a * RealField.inv b⟩
instance : LE R := ⟨fun a b => a < b ∨ a = b⟩

def ofNatR : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 2 => ofNatR (n + 1) + 1

theorem add_zero_r (a : R) : a + 0 = a := by rw [RealField.add_comm, RealField.zero_add]
theorem add_right_neg_r (a : R) : a + (-a) = 0 := by rw [RealField.add_comm, RealField.add_left_neg]
theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem mul_one_r (a : R) : a * 1 = a := by rw [RealField.mul_comm, RealField.one_mul]
theorem right_distrib_r (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [RealField.mul_comm, RealField.left_distrib, RealField.mul_comm c a, RealField.mul_comm c b]

theorem zero_mul_r (a : R) : (0 : R) * a = 0 := by
  have h : (0 : R) * a + (0 : R) * a = (0 : R) * a := by
    rw [← right_distrib_r, RealField.zero_add]
  have h2 := congrArg (fun z => z + (-((0 : R) * a))) h
  rw [RealField.add_assoc, add_right_neg_r, add_zero_r] at h2
  exact h2

theorem mul_zero_r (a : R) : a * (0 : R) = 0 := by rw [RealField.mul_comm]; exact zero_mul_r a

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : b = -a := by
  have h1 := congrArg (fun z => (-a) + z) h
  rw [← RealField.add_assoc, RealField.add_left_neg, RealField.zero_add, add_zero_r] at h1
  exact h1

theorem neg_neg_r (a : R) : -(-a) = a := by symm; exact neg_eq_of_add_eq_zero (RealField.add_left_neg a)
theorem neg_zero_r : -(0 : R) = 0 := by symm; exact neg_eq_of_add_eq_zero (RealField.zero_add 0)

theorem neg_mul_r (a b : R) : (-a) * b = -(a * b) := by
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib_r, add_right_neg_r, zero_mul_r]

theorem mul_neg_r (a b : R) : a * (-b) = -(a * b) := by
  rw [RealField.mul_comm, RealField.mul_comm a b]; exact neg_mul_r b a

theorem neg_add_r (a b : R) : -(a + b) = (-a) + (-b) := by
  symm; apply neg_eq_of_add_eq_zero
  have h : (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by
    rw [RealField.add_assoc a b, ← RealField.add_assoc b (-a), RealField.add_comm b (-a),
        RealField.add_assoc (-a) b, ← RealField.add_assoc a (-a)]
  rw [h, add_right_neg_r, add_right_neg_r, RealField.zero_add]

theorem sub_self_r (a : R) : a - a = 0 := add_right_neg_r a
theorem neg_sub_r (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add_r, neg_neg_r, RealField.add_comm]; rfl
theorem sub_zero_r (a : R) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero_r, add_zero_r]
theorem zero_sub_r (a : R) : 0 - a = -a := by rw [sub_eq_add_neg, RealField.zero_add]
theorem mul_sub_r (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, RealField.left_distrib, mul_neg_r, ← sub_eq_add_neg]
theorem sub_mul_r (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib_r, neg_mul_r, ← sub_eq_add_neg]

theorem zero_lt_one_r : (0 : R) < 1 := by
  rcases RealField.lt_total (0 : R) 1 with h | h | h
  · exact h
  · exact False.elim (RealField.zero_ne_one h)
  · have hneg : (0 : R) < -(1 : R) := by
      have h1 := RealField.add_lt_add_left (1 : R) 0 (-(1 : R)) h
      rw [RealField.add_left_neg, add_zero_r] at h1; exact h1
    have hsq := RealField.mul_pos _ _ hneg hneg
    rw [neg_mul_r, mul_neg_r, neg_neg_r, RealField.one_mul] at hsq
    exact hsq

theorem add_lt_add_right_r {a b : R} (c : R) (h : a < b) : a + c < b + c := by
  rw [RealField.add_comm a c, RealField.add_comm b c]
  exact RealField.add_lt_add_left a b c h

theorem add_pos_r {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  have h := RealField.add_lt_add_left (0 : R) b a hb
  rw [add_zero_r] at h
  exact RealField.lt_trans 0 a (a + b) ha h

theorem neg_lt_neg_r {a b : R} (h : a < b) : -b < -a := by
  have h1 := add_lt_add_right_r (-a) h
  rw [add_right_neg_r] at h1
  have h2 := RealField.add_lt_add_left (0 : R) (b + (-a)) (-b) h1
  rw [add_zero_r, ← RealField.add_assoc, RealField.add_left_neg, RealField.zero_add] at h2
  exact h2

theorem neg_pos_of_neg {a : R} (h : a < 0) : (0 : R) < -a := by
  have h1 := neg_lt_neg_r h; rw [neg_zero_r] at h1; exact h1

theorem neg_neg_of_pos {a : R} (h : (0 : R) < a) : -a < 0 := by
  have h1 := neg_lt_neg_r h; rw [neg_zero_r] at h1; exact h1

theorem sub_pos_of_lt {a b : R} (h : a < b) : (0 : R) < b - a := by
  have h1 := add_lt_add_right_r (-a) h; rw [add_right_neg_r] at h1; exact h1

theorem mul_neg_of_pos_of_neg {a b : R} (ha : (0 : R) < a) (hb : b < 0) : a * b < 0 := by
  have h := RealField.mul_pos a (-b) ha (neg_pos_of_neg hb)
  rw [mul_neg_r] at h
  have h2 := neg_lt_neg_r h; rw [neg_neg_r, neg_zero_r] at h2; exact h2

theorem mul_neg_of_neg_of_pos {a b : R} (ha : a < 0) (hb : (0 : R) < b) : a * b < 0 := by
  rw [RealField.mul_comm]; exact mul_neg_of_pos_of_neg hb ha

theorem mul_pos_of_neg_of_neg {a b : R} (ha : a < 0) (hb : b < 0) : (0 : R) < a * b := by
  have h := RealField.mul_pos (-a) (-b) (neg_pos_of_neg ha) (neg_pos_of_neg hb)
  rw [neg_mul_r, mul_neg_r, neg_neg_r] at h; exact h

theorem ne_zero_of_pos {a : R} (h : (0 : R) < a) : a ≠ 0 := by
  intro heq; rw [heq] at h; exact RealField.lt_irrefl 0 h

theorem ne_zero_of_neg {a : R} (h : a < 0) : a ≠ 0 := by
  intro heq; rw [heq] at h; exact RealField.lt_irrefl 0 h

theorem ofNatR_succ (n : Nat) : (ofNatR (n + 1) : R) = ofNatR n + (1 : R) := by
  cases n with
  | zero => change (1 : R) = 0 + 1; rw [RealField.zero_add]
  | succ _ => rfl

theorem ofNatR_pos (n : Nat) (hn : 0 < n) : (0 : R) < ofNatR n := by
  induction n with
  | zero => cases hn
  | succ k ih =>
    cases k with
    | zero => exact zero_lt_one_r
    | succ m =>
      rw [ofNatR_succ]
      exact add_pos_r (ih (Nat.succ_pos m)) zero_lt_one_r

theorem ofNatR_add (m n : Nat) : (ofNatR (m + n) : R) = ofNatR m + ofNatR n := by
  induction n with
  | zero => change (ofNatR m : R) = ofNatR m + 0; rw [add_zero_r]
  | succ k ih => rw [Nat.add_succ, ofNatR_succ, ofNatR_succ, ih, RealField.add_assoc]

/-- Sign predicate: `HasSign true x ↔ 0 < x`, `HasSign false x ↔ x < 0`. -/
def HasSign (s : Bool) (x : R) : Prop :=
  if s then (0 : R) < x else x < (0 : R)

theorem hasSign_neg {s : Bool} {x : R} (h : HasSign s x) : HasSign (!s) (-x) := by
  cases s with
  | true => exact neg_neg_of_pos h
  | false => exact neg_pos_of_neg h

theorem hasSign_mul_pos {s : Bool} {c x : R} (hc : (0 : R) < c) (hx : HasSign s x) :
    HasSign s (c * x) := by
  cases s with
  | true => exact RealField.mul_pos c x hc hx
  | false => exact mul_neg_of_pos_of_neg hc hx

theorem hasSign_mul_neg {s : Bool} {c x : R} (hc : c < 0) (hx : HasSign s x) :
    HasSign (!s) (c * x) := by
  cases s with
  | true => exact mul_neg_of_neg_of_pos hc hx
  | false => exact mul_pos_of_neg_of_neg hc hx

theorem hasSign_add {s : Bool} {x y : R} (hx : HasSign s x) (hy : HasSign s y) :
    HasSign s (x + y) := by
  cases s with
  | true => exact add_pos_r hx hy
  | false =>
    have h1 := RealField.add_lt_add_left y 0 x hy
    rw [add_zero_r] at h1
    exact RealField.lt_trans (x + y) x 0 h1 hx

theorem ivt_hasSign {p : List R} {a b : R} {s : Bool}
    (hab : a < b)
    (ha : HasSign s (evalPoly p a))
    (hb : HasSign (!s) (evalPoly p b)) :
    ∃ r : R, a < r ∧ r < b ∧ evalPoly p r = 0 := by
  apply RealField.ivt_poly p a b hab
  cases s with
  | true => exact Or.inr ⟨ha, hb⟩
  | false => exact Or.inl ⟨ha, hb⟩

/-! ### Polynomial operations -/

def polyAdd : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyScale (c : R) (p : List R) : List R := p.map (fun a => c * a)
def polyMulX (p : List R) : List R := (0 : R) :: p

theorem evalPoly_nil (x : R) : evalPoly ([] : List R) x = 0 := rfl
theorem evalPoly_cons (c : R) (cs : List R) (x : R) :
    evalPoly (c :: cs) x = c + x * evalPoly cs x := rfl

theorem evalPoly_add (a b : List R) (x : R) :
    evalPoly (polyAdd a b) x = evalPoly a x + evalPoly b x := by
  induction a generalizing b with
  | nil => simp only [polyAdd, evalPoly_nil]; symm; exact RealField.zero_add _
  | cons a as ih =>
    cases b with
    | nil => simp only [polyAdd, evalPoly_nil]; symm; exact add_zero_r _
    | cons b bs =>
      simp only [polyAdd, evalPoly_cons, ih]
      rw [RealField.left_distrib]
      rw [RealField.add_assoc a b, ← RealField.add_assoc b (x * evalPoly as x),
          RealField.add_comm b (x * evalPoly as x), RealField.add_assoc (x * evalPoly as x) b,
          ← RealField.add_assoc a (x * evalPoly as x)]

theorem evalPoly_scale (c : R) (p : List R) (x : R) :
    evalPoly (polyScale c p) x = c * evalPoly p x := by
  induction p with
  | nil => simp only [polyScale, List.map, evalPoly_nil]; symm; exact mul_zero_r c
  | cons a as ih =>
    change c * a + x * evalPoly (polyScale c as) x = c * (a + x * evalPoly as x)
    rw [ih, RealField.left_distrib]
    congr 1
    rw [← RealField.mul_assoc, RealField.mul_comm x c, RealField.mul_assoc]

theorem evalPoly_mulX (p : List R) (x : R) :
    evalPoly (polyMulX p) x = x * evalPoly p x := by
  simp only [polyMulX, evalPoly_cons]
  exact RealField.zero_add _

theorem polyAdd_len (a b : List R) : (polyAdd a b).length ≤ max a.length b.length := by
  induction a generalizing b with
  | nil => simp [polyAdd]
  | cons a as ih =>
    cases b with
    | nil => simp [polyAdd]
    | cons b bs => simp only [polyAdd, List.length_cons]; have h := ih bs; omega

theorem polyScale_len (c : R) (p : List R) : (polyScale c p).length = p.length := by
  simp [polyScale]

theorem polyDerivAux_len (k : Nat) (p : List R) : (polyDerivAux (R := R) k p).length = p.length := by
  induction p generalizing k with
  | nil => rfl
  | cons _ _ ih => simp [polyDerivAux, ih]

theorem polyDeriv_len (p : List R) : (polyDeriv (R := R) p).length = p.length - 1 := by
  cases p with
  | nil => rfl
  | cons _ cs => simp [polyDeriv, polyDerivAux_len]

/-- Product rule for `t * p(t)`: `(t * p)' = p + t * p'`. -/
theorem evalPoly_deriv_mulX (p : List R) (x : R) :
    evalPoly (polyDeriv (polyMulX p)) x = evalPoly p x + x * evalPoly (polyDeriv p) x := by
  suffices h : ∀ (k : Nat) (q : List R),
      evalPoly (polyDerivAux (k + 1) q) x =
      evalPoly q x + evalPoly (polyDerivAux k q) x by
    cases p with
    | nil =>
      change (0 : R) = 0 + x * 0
      rw [mul_zero_r, RealField.zero_add]
    | cons c cs =>
      change evalPoly (polyDerivAux 1 (c :: cs)) x =
        (c + x * evalPoly cs x) + x * evalPoly (polyDerivAux 1 cs) x
      change (1 : R) * c + x * evalPoly (polyDerivAux 2 cs) x =
        (c + x * evalPoly cs x) + x * evalPoly (polyDerivAux 1 cs) x
      rw [RealField.one_mul, h 1 cs, RealField.left_distrib, RealField.add_assoc]
  intro k q
  induction q generalizing k with
  | nil =>
    change (0 : R) = 0 + 0
    rw [RealField.zero_add]
  | cons c cs ih =>
    change (polyDerivAux.ofNatAux (R := R) (k + 1) * c + x * evalPoly (polyDerivAux (k + 2) cs) x) =
      (c + x * evalPoly cs x) + (polyDerivAux.ofNatAux (R := R) k * c + x * evalPoly (polyDerivAux (k + 1) cs) x)
    have hof : polyDerivAux.ofNatAux (R := R) (k + 1) = (1 : R) + polyDerivAux.ofNatAux (R := R) k := by
      cases k with
      | zero => change (1 : R) = 1 + 0; rw [add_zero_r]
      | succ m => change polyDerivAux.ofNatAux (R := R) (m + 1) + 1 = 1 + polyDerivAux.ofNatAux (R := R) (m + 1); rw [RealField.add_comm]
    rw [hof, right_distrib_r, RealField.one_mul, ih (k + 1), RealField.left_distrib]
    let A := c
    let B := polyDerivAux.ofNatAux (R := R) k * c
    let C := x * evalPoly cs x
    let D := x * evalPoly (polyDerivAux (k + 1) cs) x
    change (A + B) + (C + D) = (A + C) + (B + D)
    rw [RealField.add_assoc A B (C + D), ← RealField.add_assoc B C D,
        RealField.add_comm B C, RealField.add_assoc C B D, ← RealField.add_assoc A C (B + D)]

/-- Linearity of `polyDeriv` under addition. -/
theorem evalPoly_deriv_add (a b : List R) (x : R) :
    evalPoly (polyDeriv (polyAdd a b)) x = evalPoly (polyDeriv a) x + evalPoly (polyDeriv b) x := by
  suffices h : ∀ (k : Nat) (u v : List R),
      evalPoly (polyDerivAux k (polyAdd u v)) x =
      evalPoly (polyDerivAux k u) x + evalPoly (polyDerivAux k v) x by
    cases a with
    | nil => simp [polyAdd, polyDeriv, evalPoly_nil, RealField.zero_add]
    | cons a0 as =>
      cases b with
      | nil => simp [polyAdd, polyDeriv, evalPoly_nil, add_zero_r]
      | cons b0 bs => exact h 1 as bs
  intro k u
  induction u generalizing k with
  | nil => intro v; simp [polyAdd, polyDerivAux, evalPoly_nil, RealField.zero_add]
  | cons u0 us ih =>
    intro v
    cases v with
    | nil => simp [polyAdd, polyDerivAux, evalPoly_nil, add_zero_r]
    | cons v0 vs =>
      change (polyDerivAux.ofNatAux (R := R) k * (u0 + v0) + x * evalPoly (polyDerivAux (k + 1) (polyAdd us vs)) x) =
        (polyDerivAux.ofNatAux (R := R) k * u0 + x * evalPoly (polyDerivAux (k + 1) us) x) +
        (polyDerivAux.ofNatAux (R := R) k * v0 + x * evalPoly (polyDerivAux (k + 1) vs) x)
      rw [RealField.left_distrib, ih (k + 1) vs, RealField.left_distrib]
      let A := polyDerivAux.ofNatAux (R := R) k * u0
      let B := polyDerivAux.ofNatAux (R := R) k * v0
      let C := x * evalPoly (polyDerivAux (k + 1) us) x
      let D := x * evalPoly (polyDerivAux (k + 1) vs) x
      change (A + B) + (C + D) = (A + C) + (B + D)
      rw [RealField.add_assoc A B (C + D), ← RealField.add_assoc B C D,
          RealField.add_comm B C, RealField.add_assoc C B D, ← RealField.add_assoc A C (B + D)]

/-- Linearity of `polyDeriv` under scalar multiplication. -/
theorem evalPoly_deriv_scale (c : R) (p : List R) (x : R) :
    evalPoly (polyDeriv (polyScale c p)) x = c * evalPoly (polyDeriv p) x := by
  suffices h : ∀ (k : Nat) (q : List R),
      evalPoly (polyDerivAux k (polyScale c q)) x = c * evalPoly (polyDerivAux k q) x by
    cases p with
    | nil => simp [polyScale, polyDeriv, evalPoly_nil, mul_zero_r]
    | cons _ cs => exact h 1 cs
  intro k q
  induction q generalizing k with
  | nil => simp [polyScale, polyDerivAux, evalPoly_nil, mul_zero_r]
  | cons q0 qs ih =>
    change polyDerivAux.ofNatAux (R := R) k * (c * q0) + x * evalPoly (polyDerivAux (k + 1) (polyScale c qs)) x =
      c * (polyDerivAux.ofNatAux (R := R) k * q0 + x * evalPoly (polyDerivAux (k + 1) qs) x)
    rw [ih (k + 1), RealField.left_distrib]
    congr 1
    · rw [← RealField.mul_assoc, RealField.mul_comm (polyDerivAux.ofNatAux (R := R) k) c, RealField.mul_assoc]
    · rw [← RealField.mul_assoc, RealField.mul_comm x c, RealField.mul_assoc]

/-! ### Synthetic division and sign from roots -/

def divLinear (r : R) : List R → List R × R
  | [] => ([], 0)
  | [c] => ([], c)
  | c :: cs =>
    let (q, rem) := divLinear r cs
    (rem :: q, c + r * rem)

theorem divLinear_len (r : R) (p : List R) : (divLinear r p).1.length ≤ p.length - 1 := by
  induction p with
  | nil => simp [divLinear]
  | cons _ cs ih =>
    cases cs with
    | nil => simp [divLinear]
    | cons _ _ =>
      simp only [divLinear, List.length_cons]
      have h := ih; simp only [List.length_cons] at h; omega

theorem divLinear_eval (r : R) (p : List R) (x : R) :
    evalPoly p x = (x - r) * evalPoly (divLinear r p).1 x + (divLinear r p).2 := by
  induction p with
  | nil => simp only [divLinear, evalPoly_nil, mul_zero_r, RealField.zero_add]
  | cons c cs ih =>
    cases cs with
    | nil => simp only [divLinear, evalPoly_cons, evalPoly_nil, mul_zero_r, add_zero_r, RealField.zero_add]
    | cons c2 cs2 =>
      change c + x * evalPoly (c2 :: cs2) x =
        (x - r) * ((divLinear r (c2 :: cs2)).2 + x * evalPoly (divLinear r (c2 :: cs2)).1 x) +
        (c + r * (divLinear r (c2 :: cs2)).2)
      rw [ih]
      let q := evalPoly (divLinear r (c2 :: cs2)).1 x
      let rem := (divLinear r (c2 :: cs2)).2
      change c + x * ((x - r) * q + rem) = (x - r) * (rem + x * q) + (c + r * rem)
      rw [RealField.left_distrib x ((x - r) * q) rem, RealField.left_distrib (x - r) rem (x * q)]
      have h1 : x * ((x - r) * q) = (x - r) * (x * q) := by
        rw [← RealField.mul_assoc, RealField.mul_comm x (x - r), RealField.mul_assoc]
      have h2 : (x - r) * rem + r * rem = x * rem := by
        rw [← right_distrib_r, sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r]
      rw [h1, ← h2]
      rw [RealField.add_comm ((x - r) * rem) ((x - r) * (x * q)),
          RealField.add_assoc ((x - r) * (x * q)) ((x - r) * rem) (c + r * rem),
          RealField.add_comm ((x - r) * rem) (c + r * rem),
          RealField.add_assoc c (r * rem) ((x - r) * rem),
          RealField.add_comm (r * rem) ((x - r) * rem),
          RealField.add_comm ((x - r) * (x * q)) (c + ((x - r) * rem + r * rem)),
          RealField.add_assoc c ((x - r) * rem + r * rem) ((x - r) * (x * q)),
          RealField.add_comm ((x - r) * rem + r * rem) ((x - r) * (x * q))]

theorem divLinear_rem_eq_eval (r : R) (p : List R) : (divLinear r p).2 = evalPoly p r := by
  have h := divLinear_eval r p r
  rw [sub_self_r, zero_mul_r, RealField.zero_add] at h
  exact h.symm

def prodLinear (rs : List R) (x : R) : R :=
  rs.foldr (fun r acc => (x - r) * acc) 1

theorem poly_factor_of_roots (rs : List R) :
    ∀ (p : List R), p.length ≤ rs.length + 1 →
      (∀ r ∈ rs, evalPoly p r = 0) →
      rs.Pairwise (· ≠ ·) →
      ∃ c : R, ∀ x : R, evalPoly p x = c * prodLinear rs x := by
  induction rs with
  | nil =>
    intro p hlen _ _
    cases p with
    | nil => exact ⟨0, fun x => by simp [evalPoly, prodLinear, zero_mul_r]⟩
    | cons c cs =>
      cases cs with
      | nil => exact ⟨c, fun x => by simp [evalPoly, prodLinear, mul_zero_r, add_zero_r, mul_one_r]⟩
      | cons _ _ => simp at hlen
  | cons r rs ih =>
    intro p hlen hroots hpair
    have hrem : (divLinear r p).2 = 0 := by
      rw [divLinear_rem_eq_eval]; exact hroots r (List.Mem.head _)
    have hq_len : (divLinear r p).1.length ≤ rs.length + 1 := by
      have h1 := divLinear_len r p; simp only [List.length_cons] at hlen; omega
    have hpair_tail : rs.Pairwise (· ≠ ·) := (List.pairwise_cons.mp hpair).2
    have hr_ne : ∀ r' ∈ rs, r ≠ r' := (List.pairwise_cons.mp hpair).1
    have hq_roots : ∀ r' ∈ rs, evalPoly (divLinear r p).1 r' = 0 := by
      intro r' hr'
      have hp0 : evalPoly p r' = 0 := hroots r' (List.Mem.tail _ hr')
      rw [divLinear_eval r p r', hrem, add_zero_r] at hp0
      have hne : r' - r ≠ 0 := by
        intro heq
        have h1 := congrArg (fun z => z + r) heq
        rw [sub_eq_add_neg, RealField.add_assoc, RealField.add_left_neg, add_zero_r,
            RealField.zero_add] at h1
        exact hr_ne r' hr' h1.symm
      have hmul := congrArg (fun z => RealField.inv (r' - r) * z) hp0
      rw [← RealField.mul_assoc, RealField.mul_comm (RealField.inv (r' - r)) (r' - r),
          RealField.mul_inv_cancel _ hne, RealField.one_mul, mul_zero_r] at hmul
      exact hmul
    obtain ⟨c, hc⟩ := ih (divLinear r p).1 hq_len hq_roots hpair_tail
    refine ⟨c, fun x => ?_⟩
    rw [divLinear_eval r p x, hrem, add_zero_r, hc x]
    change (x - r) * (c * prodLinear rs x) = c * ((x - r) * prodLinear rs x)
    rw [← RealField.mul_assoc, RealField.mul_comm (x - r) c, RealField.mul_assoc]

theorem prodLinear_sign (rs : List R) (x : R) :
    ∀ (k : Nat),
      (∀ i : Fin rs.length, if i.1 < k then rs[i] < x else x < rs[i]) →
      HasSign ((rs.length - k) % 2 == 0) (prodLinear rs x) := by
  induction rs with
  | nil =>
    intro k _
    simp only [List.length_nil, Nat.zero_sub, Nat.zero_mod, beq_self_eq_true, prodLinear,
               List.foldr_nil, HasSign, ite_true]
    exact zero_lt_one_r
  | cons r rs ih =>
    intro k hord
    cases k with
    | zero =>
      have hr : x < r := by have h0 := hord ⟨0, Nat.succ_pos _⟩; simp at h0; exact h0
      have hsub_neg : x - r < 0 := by
        have hneg := neg_neg_of_pos (sub_pos_of_lt hr); rw [neg_sub_r] at hneg; exact hneg
      have htail : ∀ i : Fin rs.length, if i.1 < 0 then rs[i] < x else x < rs[i] := by
        intro i; have hi := hord ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩; simp at hi ⊢; exact hi
      have hih := ih 0 htail
      change HasSign ((rs.length + 1 - 0) % 2 == 0) ((x - r) * prodLinear rs x)
      simp only [Nat.sub_zero] at hih ⊢
      have hmod : ((rs.length + 1) % 2 == 0) = !(rs.length % 2 == 0) := by
        have hlt : rs.length % 2 < 2 := Nat.mod_lt _ (by omega)
        cases h : rs.length % 2 with
        | zero =>
          have h1 : (rs.length + 1) % 2 = 1 := by omega
          simp [h1]
        | succ m =>
          have hm : m = 0 := by omega
          subst hm
          have h1 : (rs.length + 1) % 2 = 0 := by omega
          simp [h1]
      rw [hmod]
      exact hasSign_mul_neg hsub_neg hih
    | succ k' =>
      have hr : r < x := by have h0 := hord ⟨0, Nat.succ_pos _⟩; simp at h0; exact h0
      have hsub_pos : (0 : R) < x - r := sub_pos_of_lt hr
      have htail : ∀ i : Fin rs.length, if i.1 < k' then rs[i] < x else x < rs[i] := by
        intro i; have hi := hord ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩; simp only [Nat.add_lt_add_iff_right] at hi; exact hi
      have hih := ih k' htail
      change HasSign ((rs.length + 1 - (k' + 1)) % 2 == 0) ((x - r) * prodLinear rs x)
      rw [Nat.add_sub_add_right]
      exact hasSign_mul_pos hsub_pos hih

/-- Sign of `evalPoly p x` from `rs` (all `< 0`) and `p(0) > 0`. -/
theorem poly_sign_from_neg_roots (p : List R) (rs : List R)
    (hlen : p.length ≤ rs.length + 1)
    (hroots : ∀ r ∈ rs, evalPoly p r = 0)
    (hinc : rs.Pairwise (· < ·))
    (hneg : ∀ r ∈ rs, r < 0)
    (hp0 : (0 : R) < evalPoly p 0)
    (x : R) (k : Nat)
    (hord : ∀ i : Fin rs.length, if i.1 < k then rs[i] < x else x < rs[i]) :
    HasSign ((rs.length - k) % 2 == 0) (evalPoly p x) := by
  have hpair_ne : rs.Pairwise (· ≠ ·) :=
    hinc.imp (fun {a b} hab (h : a = b) => RealField.lt_irrefl a (h ▸ hab))
  obtain ⟨c, hc⟩ := poly_factor_of_roots rs p hlen hroots hpair_ne
  have hprod0 : (0 : R) < prodLinear rs 0 := by
    have h1 := prodLinear_sign rs 0 rs.length (fun i => by
      simp only [i.2, ite_true]; exact hneg rs[i] (List.getElem_mem i.2))
    simp only [Nat.sub_self, Nat.zero_mod, beq_self_eq_true, HasSign, ite_true] at h1
    exact h1
  have hc_pos : (0 : R) < c := by
    rw [hc 0] at hp0
    rcases RealField.lt_total (0 : R) c with h | h | h
    · exact h
    · rw [← h, zero_mul_r] at hp0; exact False.elim (RealField.lt_irrefl 0 hp0)
    · have hng := mul_neg_of_neg_of_pos h hprod0
      exact False.elim (RealField.lt_irrefl 0 (RealField.lt_trans 0 (c * prodLinear rs 0) 0 hp0 hng))
  rw [hc x]
  exact hasSign_mul_pos hc_pos (prodLinear_sign rs x k hord)

end Basic

end OrderedBigBlocks.RealPoly
