/-
  OrderedBigBlocks/WronskianIdentity.lean

  Formalizes Proposition 2.1 (Last-Element Refinement) and Lemma 3.1
  (the Universal Wronskian Identity) over any `RealField R`, for all `n ≥ 2`.
  Zero `sorry`s, zero custom axioms.
-/
import OrderedBigBlocks.Interlacing

namespace OrderedBigBlocks.J2

open OrderedBigBlocks.RealPoly

section WronskianIdentity

variable {R : Type} [RealField R]

/-! ### Natural number embedding into `R` and 1-indexed sums -/

def natCastR : Nat → R
  | 0 => 0
  | n + 1 => natCastR n + 1

theorem natCastR_zero : (natCastR 0 : R) = 0 := rfl

theorem natCastR_one : (natCastR 1 : R) = 1 := RealField.zero_add 1

theorem natCastR_add (a b : Nat) : (natCastR (a + b) : R) = natCastR a + natCastR b := by
  induction b with
  | zero => simp [natCastR, add_zero_r]
  | succ b' ih =>
    rw [Nat.add_succ]
    change natCastR (a + b') + 1 = natCastR a + (natCastR b' + 1)
    rw [ih, RealField.add_assoc]

theorem natCastR_mul (a b : Nat) : (natCastR (a * b) : R) = natCastR a * natCastR b := by
  induction b with
  | zero => simp [natCastR, mul_zero_r]
  | succ b' ih =>
    rw [Nat.mul_succ, natCastR_add, ih]
    change natCastR a * natCastR b' + natCastR a = natCastR a * (natCastR b' + 1)
    rw [RealField.left_distrib, mul_one_r]

theorem natCastR_pos (n : Nat) (hn : 0 < n) : (0 : R) < natCastR n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [natCastR_one]; exact zero_lt_one_r
    | succ k' => exact add_pos_r (ih (Nat.succ_pos _)) zero_lt_one_r

theorem natCastR_nonneg (n : Nat) : (0 : R) < natCastR n ∨ (natCastR n : R) = 0 := by
  cases n with
  | zero => exact Or.inr rfl
  | succ k => exact Or.inl (natCastR_pos (k + 1) (Nat.succ_pos _))

theorem natCastR_sub (a b : Nat) (h : b ≤ a) : (natCastR (a - b) : R) = natCastR a - natCastR b := by
  have h1 : (natCastR (a - b) : R) + natCastR b = natCastR a := by
    rw [← natCastR_add, Nat.sub_add_cancel h]
  have h2 := congrArg (fun z => z - natCastR b) h1
  rw [sub_eq_add_neg, RealField.add_assoc, add_right_neg_r, add_zero_r] at h2
  exact h2

/-- 1-indexed sum of elements of `R`: `sum1R m f = f 1 + f 2 + ... + f m`. -/
def sum1R : Nat → (Nat → R) → R
  | 0, _ => 0
  | m + 1, f => sum1R m f + f (m + 1)

/-- 1-indexed sum of `Nat`: `sum1Nat m f = f 1 + ... + f m`. -/
def sum1Nat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sum1Nat m f + f (m + 1)

/-- 1-indexed sum of polynomials: `polySum1 m f = f 1 + ... + f m`. -/
def polySum1 : Nat → (Nat → List R) → List R
  | 0, _ => []
  | m + 1, f => polyAdd (polySum1 m f) (f (m + 1))

theorem natCastR_sum1Nat (m : Nat) (f : Nat → Nat) :
    (natCastR (sum1Nat m f) : R) = sum1R m (fun i => natCastR (f i)) := by
  induction m with
  | zero => rfl
  | succ m' ih => simp [sum1Nat, sum1R, natCastR_add, ih]

theorem sum1R_congr (m : Nat) (f g : Nat → R) (h : ∀ i, 1 ≤ i → i ≤ m → f i = g i) :
    sum1R m f = sum1R m g := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [sum1R]
    rw [ih (fun i hi1 hi2 => h i hi1 (by omega)), h (m' + 1) (by omega) (Nat.le_refl _)]

theorem sum1R_zero (m : Nat) : sum1R m (fun _ => (0 : R)) = 0 := by
  induction m with
  | zero => rfl
  | succ m' ih => simp [sum1R, ih, add_zero_r]

theorem sum1R_eq_zero (m : Nat) (f : Nat → R) (h : ∀ i, 1 ≤ i → i ≤ m → f i = 0) :
    sum1R m f = 0 :=
  Eq.trans (sum1R_congr m f (fun _ => (0 : R)) h) (sum1R_zero m)

theorem sum1R_add (m : Nat) (f g : Nat → R) :
    sum1R m (fun i => f i + g i) = sum1R m f + sum1R m g := by
  induction m with
  | zero => simp [sum1R, add_zero_r]
  | succ m' ih =>
    simp only [sum1R, ih]
    let A := sum1R m' f; let B := sum1R m' g; let C := f (m' + 1); let D := g (m' + 1)
    change (A + B) + (C + D) = (A + C) + (B + D)
    rw [RealField.add_assoc A B (C + D), ← RealField.add_assoc B C D,
        RealField.add_comm B C, RealField.add_assoc C B D, ← RealField.add_assoc A C (B + D)]

theorem sum1R_sub (m : Nat) (f g : Nat → R) :
    sum1R m (fun i => f i - g i) = sum1R m f - sum1R m g := by
  induction m with
  | zero => simp [sum1R, sub_self_r]
  | succ m' ih =>
    simp only [sum1R, ih]
    let A := sum1R m' f; let B := sum1R m' g; let C := f (m' + 1); let D := g (m' + 1)
    change (A - B) + (C - D) = (A + C) - (B + D)
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_r,
        RealField.add_assoc A (-B) (C + (-D)), ← RealField.add_assoc (-B) C (-D),
        RealField.add_comm (-B) C, RealField.add_assoc C (-B) (-D),
        ← RealField.add_assoc A C ((-B) + (-D))]

theorem sum1R_mul_left (m : Nat) (c : R) (f : Nat → R) :
    c * sum1R m f = sum1R m (fun i => c * f i) := by
  induction m with
  | zero => simp [sum1R, mul_zero_r]
  | succ m' ih => simp only [sum1R, RealField.left_distrib, ih]

theorem sum1R_mul_right (m : Nat) (f : Nat → R) (c : R) :
    sum1R m f * c = sum1R m (fun i => f i * c) := by
  induction m with
  | zero => simp [sum1R, zero_mul_r]
  | succ m' ih => simp only [sum1R, right_distrib_r, ih]

theorem sum1R_swap (m n : Nat) (f : Nat → Nat → R) :
    sum1R m (fun i => sum1R n (fun j => f i j)) =
    sum1R n (fun j => sum1R m (fun i => f i j)) := by
  induction m with
  | zero => simp [sum1R, sum1R_zero]
  | succ m' ih => simp only [sum1R, ih, ← sum1R_add]

theorem sum1R_nonneg (m : Nat) (f : Nat → R)
    (h : ∀ i, 1 ≤ i → i ≤ m → (0 : R) < f i ∨ f i = 0) :
    (0 : R) < sum1R m f ∨ sum1R m f = 0 := by
  induction m with
  | zero => exact Or.inr rfl
  | succ m' ih =>
    simp only [sum1R]
    rcases ih (fun i h1 h2 => h i h1 (by omega)) with h1 | h1 <;>
    rcases h (m' + 1) (by omega) (Nat.le_refl _) with h2 | h2
    · exact Or.inl (add_pos_r h1 h2)
    · rw [h2, add_zero_r]; exact Or.inl h1
    · rw [h1, RealField.zero_add]; exact Or.inl h2
    · rw [h1, h2, add_zero_r]; exact Or.inr rfl

theorem sum1R_pos_of_mem (m : Nat) (f : Nat → R)
    (hnn : ∀ i, 1 ≤ i → i ≤ m → (0 : R) < f i ∨ f i = 0)
    (k : Nat) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hpos : (0 : R) < f k) :
    (0 : R) < sum1R m f := by
  induction m with
  | zero => omega
  | succ m' ih =>
    simp only [sum1R]
    by_cases hkeq : k = m' + 1
    · subst hkeq
      rcases sum1R_nonneg m' f (fun i h1 h2 => hnn i h1 (by omega)) with h1 | h1
      · exact add_pos_r h1 hpos
      · rw [h1, RealField.zero_add]; exact hpos
    · have hp1 := ih (fun i h1 h2 => hnn i h1 (by omega)) (by omega)
      rcases hnn (m' + 1) (by omega) (Nat.le_refl _) with h2 | h2
      · exact add_pos_r hp1 h2
      · rw [h2, add_zero_r]; exact hp1

theorem evalPoly_polySum1 (m : Nat) (f : Nat → List R) (x : R) :
    evalPoly (polySum1 m f) x = sum1R m (fun i => evalPoly (f i) x) := by
  induction m with
  | zero => rfl
  | succ m' ih => simp [polySum1, sum1R, evalPoly_add, ih]

/-! ### Wronskian algebra helpers -/

theorem wronskian_antisymm (f g : List R) (x : R) :
    evalPoly (polyWronskian f g) x = -(evalPoly (polyWronskian g f) x) := by
  rw [evalPoly_wronskian, evalPoly_wronskian, sub_eq_add_neg, sub_eq_add_neg, neg_add_r, neg_neg_r,
      RealField.mul_comm (evalPoly (polyDeriv g) x), RealField.mul_comm (evalPoly g x),
      RealField.add_comm]

theorem wronskian_add_right (f a b : List R) (x : R) :
    evalPoly (polyWronskian f (polyAdd a b)) x =
    evalPoly (polyWronskian f a) x + evalPoly (polyWronskian f b) x := by
  rw [wronskian_antisymm f (polyAdd a b), wronskian_add_left, neg_add_r,
      ← wronskian_antisymm f a, ← wronskian_antisymm f b]

theorem wronskian_scale_right (c : R) (f a : List R) (x : R) :
    evalPoly (polyWronskian f (polyScale c a)) x = c * evalPoly (polyWronskian f a) x := by
  rw [wronskian_antisymm f (polyScale c a), wronskian_scale_left, ← mul_neg_r,
      ← wronskian_antisymm f a]

theorem wronskian_sum1_left (m : Nat) (f : Nat → List R) (g : List R) (x : R) :
    evalPoly (polyWronskian (polySum1 m f) g) x =
    sum1R m (fun i => evalPoly (polyWronskian (f i) g) x) := by
  induction m with
  | zero => simp [polySum1, sum1R, evalPoly_wronskian, polyDeriv, evalPoly_nil, zero_mul_r, sub_self_r]
  | succ m' ih => simp [polySum1, sum1R, wronskian_add_left, ih]

theorem wronskian_sum1_right (m : Nat) (f : List R) (g : Nat → List R) (x : R) :
    evalPoly (polyWronskian f (polySum1 m g)) x =
    sum1R m (fun i => evalPoly (polyWronskian f (g i)) x) := by
  induction m with
  | zero => simp [polySum1, sum1R, evalPoly_wronskian, polyDeriv, evalPoly_nil, mul_zero_r, sub_self_r]
  | succ m' ih => simp [polySum1, sum1R, wronskian_add_right, ih]

theorem wronskian_mulX_mulX (f g : List R) (x : R) :
    evalPoly (polyWronskian (polyMulX f) (polyMulX g)) x =
    (x * x) * evalPoly (polyWronskian f g) x := by
  rw [evalPoly_wronskian, evalPoly_wronskian, evalPoly_mulX, evalPoly_mulX,
      evalPoly_deriv_mulX, evalPoly_deriv_mulX, right_distrib_r, RealField.left_distrib, mul_sub_r]
  let F := evalPoly f x; let F' := evalPoly (polyDeriv f) x
  let G := evalPoly g x; let G' := evalPoly (polyDeriv g) x
  change (F * (x * G) + (x * F') * (x * G)) - ((x * F) * G + (x * F) * (x * G')) =
         (x * x) * (F' * G) - (x * x) * (F * G')
  have h1 : F * (x * G) = (x * F) * G := by
    rw [← RealField.mul_assoc F x G, RealField.mul_comm F x]
  have h2 : (x * F') * (x * G) = (x * x) * (F' * G) := by
    rw [RealField.mul_assoc x F' (x * G), ← RealField.mul_assoc F' x G, RealField.mul_comm F' x,
        RealField.mul_assoc x F' G, ← RealField.mul_assoc x x (F' * G)]
  have h3 : (x * F) * (x * G') = (x * x) * (F * G') := by
    rw [RealField.mul_assoc x F (x * G'), ← RealField.mul_assoc F x G', RealField.mul_comm F x,
        RealField.mul_assoc x F G', ← RealField.mul_assoc x x (F * G')]
  rw [h1, h2, h3, sub_eq_add_neg, neg_add_r]
  let T := (x * F) * G; let U := (x * x) * (F' * G); let V := (x * x) * (F * G')
  change (T + U) + (-T + -V) = U - V
  rw [RealField.add_comm T U, RealField.add_assoc U T (-T + -V), ← RealField.add_assoc T (-T) (-V),
      add_right_neg_r, RealField.zero_add, ← sub_eq_add_neg]

/-! ### Proposition 2.1: Definition of `OPoly`, `qtPoly`, `qPoly` over `[RealField R]` -/

/-- Simultaneously computes `(O_n, fun k => \tilde{q}_{n, k})` for `n ≥ 1`. -/
def levelPair : Nat → List R × (Nat → List R)
  | 0 => ([1], fun _ => [])
  | 1 => ([1], fun _ => [1])
  | n + 1 =>
    let (On, qtn) := levelPair n
    let qtNext : Nat → List R := fun k => polyAdd On (polySum1 (k - 1) qtn)
    let ONext : List R :=
      polyAdd (polyScale (natCastR (n + 1)) On)
              (polyMulX (polySum1 n (fun j => polyScale (natCastR (n + 1 - j)) (qtn j))))
    (ONext, qtNext)

def OPoly (n : Nat) : List R := (levelPair n).1
def qtPoly (n k : Nat) : List R := (levelPair n).2 k
def qPoly (n k : Nat) : List R := polyMulX (qtPoly n k)

theorem OPoly_one : (OPoly 1 : List R) = [1] := rfl
theorem qtPoly_one (k : Nat) : (qtPoly 1 k : List R) = [1] := rfl

theorem qtPoly_succ (n k : Nat) (hn : 1 ≤ n) :
    (qtPoly (n + 1) k : List R) = polyAdd (OPoly n) (polySum1 (k - 1) (qtPoly n)) := by
  cases n with
  | zero => omega
  | succ m => rfl

theorem OPoly_succ (n : Nat) (hn : 1 ≤ n) :
    (OPoly (n + 1) : List R) =
    polyAdd (polyScale (natCastR (n + 1)) (OPoly n))
            (polyMulX (polySum1 n (fun j => polyScale (natCastR (n + 1 - j)) (qtPoly n j)))) := by
  cases n with
  | zero => omega
  | succ m => rfl

theorem qtPoly_step (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∀ x : R, evalPoly (qtPoly (n + 1) (k + 1) : List R) x =
             evalPoly (polyAdd (qtPoly (n + 1) k) (qtPoly n k)) x := by
  intro x
  rw [qtPoly_succ n (k + 1) hn, qtPoly_succ n k hn, evalPoly_add, evalPoly_add, evalPoly_add,
      evalPoly_polySum1, evalPoly_polySum1]
  have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
  have hk2 : (k - 1) + 1 = k := by omega
  rw [hk1]; simp only [sum1R, hk2, RealField.add_assoc]

theorem evalPoly_qPoly_succ (n k : Nat) (hn : 1 ≤ n) (x : R) :
    evalPoly (qPoly (n + 1) k : List R) x =
    evalPoly (polyAdd (polyMulX (OPoly n)) (polySum1 (k - 1) (qPoly n))) x := by
  simp only [qPoly, qtPoly_succ n k hn, evalPoly_mulX, evalPoly_add, evalPoly_polySum1,
             RealField.left_distrib, sum1R_mul_left]

theorem evalPoly_OPoly_succ_q (n : Nat) (hn : 1 ≤ n) (x : R) :
    evalPoly (OPoly (n + 1) : List R) x =
    evalPoly (polyAdd (polyScale (natCastR (n + 1)) (OPoly n))
                      (polySum1 n (fun j => polyScale (natCastR (n + 1 - j)) (qPoly n j)))) x := by
  simp only [OPoly_succ n hn, qPoly, evalPoly_add, evalPoly_scale, evalPoly_mulX,
             evalPoly_polySum1, sum1R_mul_left]
  congr 1
  apply sum1R_congr
  intro j _ _
  rw [← RealField.mul_assoc, RealField.mul_comm x (natCastR (n + 1 - j)), RealField.mul_assoc]

/-! ### Exact lengths and strict positivity of all coefficients (Step 1) -/

theorem polyAdd_all_pos (a b : List R) (ha : ∀ c ∈ a, (0 : R) < c) (hb : ∀ c ∈ b, (0 : R) < c) :
    ∀ c ∈ polyAdd a b, (0 : R) < c := by
  induction a generalizing b with
  | nil => intro c hc; exact hb c hc
  | cons x xs ih =>
    cases b with
    | nil => intro c hc; exact ha c hc
    | cons y ys =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact add_pos_r (ha x (List.Mem.head _)) (hb y (List.Mem.head _))
      · exact ih ys (fun z hz => ha z (List.Mem.tail _ hz)) (fun z hz => hb z (List.Mem.tail _ hz)) c hc'

theorem polyScale_all_pos (s : R) (hs : (0 : R) < s) (a : List R) (ha : ∀ c ∈ a, (0 : R) < c) :
    ∀ c ∈ polyScale s a, (0 : R) < c := by
  intro c hc
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
  exact RealField.mul_pos s u hs (ha u hu)

theorem polySum1_len_le (m : Nat) (f : Nat → List R) (B : Nat)
    (h : ∀ j, 1 ≤ j → j ≤ m → (f j).length ≤ B) :
    (polySum1 m f).length ≤ B := by
  induction m with
  | zero => simp [polySum1]
  | succ m' ih =>
    simp only [polySum1, polyAdd_len_eq]
    have h1 := ih (fun j h1 h2 => h j h1 (by omega))
    have h2 := h (m' + 1) (by omega) (Nat.le_refl _)
    omega

theorem polySum1_len_eq (m : Nat) (hm : 1 ≤ m) (f : Nat → List R) (B : Nat)
    (h : ∀ j, 1 ≤ j → j ≤ m → (f j).length = B) :
    (polySum1 m f).length = B := by
  induction m with
  | zero => omega
  | succ m' ih =>
    simp only [polySum1, polyAdd_len_eq]
    cases m' with
    | zero => simp [polySum1, h 1 (Nat.le_refl _) (Nat.le_refl _)]
    | succ m'' =>
      rw [ih (Nat.succ_pos _) (fun j h1 h2 => h j h1 (by omega)), h (m'' + 2) (by omega) (Nat.le_refl _)]
      omega

theorem polySum1_all_pos (m : Nat) (f : Nat → List R)
    (h : ∀ j, 1 ≤ j → j ≤ m → ∀ c ∈ f j, (0 : R) < c) :
    ∀ c ∈ polySum1 m f, (0 : R) < c := by
  induction m with
  | zero => intro c hc; cases hc
  | succ m' ih =>
    exact polyAdd_all_pos _ _ (ih (fun j h1 h2 => h j h1 (by omega)))
      (h (m' + 1) (by omega) (Nat.le_refl _))

theorem OPoly_qtPoly_len_pos (n : Nat) (hn : 1 ≤ n) :
    (OPoly n : List R).length = n / 2 + 1 ∧
    (∀ c ∈ (OPoly n : List R), (0 : R) < c) ∧
    (∀ k, 1 ≤ k → k ≤ n → (qtPoly n k : List R).length = (n - 1) / 2 + 1 ∧
                           ∀ c ∈ (qtPoly n k : List R), (0 : R) < c) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨rfl, fun c hc => ?_, fun k _ _ => ⟨rfl, fun c hc => ?_⟩⟩
      · simp [OPoly_one] at hc; rw [hc]; exact zero_lt_one_r
      · simp [qtPoly_one] at hc; rw [hc]; exact zero_lt_one_r
    | succ m' =>
      obtain ⟨hO_len, hO_pos, hqt⟩ := ih (Nat.succ_pos _)
      have hsum_len : (polySum1 (m' + 1) (fun j => polyScale (natCastR (m' + 2 - j)) (qtPoly (m' + 1) j : List R))).length =
          m' / 2 + 1 := by
        apply polySum1_len_eq (m' + 1) (Nat.succ_pos _)
        intro j hj1 hjm
        rw [polyScale_len, (hqt j hj1 hjm).1]; simp
      have hO_next_len : (OPoly (m' + 2) : List R).length = (m' + 2) / 2 + 1 := by
        rw [OPoly_succ (m' + 1) (Nat.succ_pos _), polyAdd_len_eq, polyScale_len, hO_len]
        simp only [polyMulX, List.length_cons, hsum_len]
        omega
      have hO_next_pos : ∀ c ∈ (OPoly (m' + 2) : List R), (0 : R) < c := by
        rw [OPoly_succ (m' + 1) (Nat.succ_pos _)]
        have hscO : ∀ c ∈ polyScale (natCastR (m' + 2)) (OPoly (m' + 1)), (0 : R) < c :=
          polyScale_all_pos _ (natCastR_pos (m' + 2) (Nat.succ_pos _)) _ hO_pos
        have hsum_pos : ∀ c ∈ polySum1 (m' + 1) (fun j => polyScale (natCastR (m' + 2 - j)) (qtPoly (m' + 1) j : List R)), (0 : R) < c :=
          polySum1_all_pos _ _ (fun j hj1 hjm =>
            polyScale_all_pos _ (natCastR_pos _ (by omega)) _ (hqt j hj1 hjm).2)
        -- polyAdd (a0 :: as) (0 :: bs) = (a0 + 0) :: polyAdd as bs, all positive!
        cases hO_eq : (OPoly (m' + 1) : List R) with
        | nil => rw [hO_eq] at hO_len; simp at hO_len
        | cons o0 os =>
          intro c hc
          simp only [polyScale, List.map_cons, polyMulX, polyAdd, add_zero_r] at hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hscO _ (by rw [hO_eq]; simp [polyScale])
          · exact polyAdd_all_pos _ _ (fun z hz => hscO z (by rw [hO_eq]; exact List.Mem.tail _ hz)) hsum_pos c hc'
      refine ⟨hO_next_len, hO_next_pos, fun k hk1 hkm => ⟨?_, ?_⟩⟩
      · rw [qtPoly_succ (m' + 1) k (Nat.succ_pos _), polyAdd_len_eq, hO_len]
        have hle : (polySum1 (k - 1) (qtPoly (m' + 1) : Nat → List R)).length ≤ m' / 2 + 1 := by
          apply polySum1_len_le; intro j hj1 hjk
          rw [(hqt j hj1 (by omega)).1]; simp
        omega
      · rw [qtPoly_succ (m' + 1) k (Nat.succ_pos _)]
        exact polyAdd_all_pos _ _ hO_pos
          (polySum1_all_pos _ _ (fun j hj1 hjk => (hqt j hj1 (by omega)).2))

theorem OPoly_len (n : Nat) (hn : 1 ≤ n) : (OPoly n : List R).length = n / 2 + 1 :=
  (OPoly_qtPoly_len_pos n hn).1

theorem OPoly_all_pos (n : Nat) (hn : 1 ≤ n) : ∀ c ∈ (OPoly n : List R), (0 : R) < c :=
  (OPoly_qtPoly_len_pos n hn).2.1

theorem qtPoly_len (n k : Nat) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (qtPoly n k : List R).length = (n - 1) / 2 + 1 :=
  ((OPoly_qtPoly_len_pos n hn).2.2 k hk1 hkn).1

theorem qtPoly_all_pos (n k : Nat) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ c ∈ (qtPoly n k : List R), (0 : R) < c :=
  ((OPoly_qtPoly_len_pos n hn).2.2 k hk1 hkn).2

theorem root_neg_of_all_pos (p : List R) (hp : p ≠ []) (hpos : ∀ c ∈ p, (0 : R) < c)
    (r : R) (hr : evalPoly p r = 0) : r < 0 := by
  have hge0 : ∀ (q : List R), q ≠ [] → (∀ c ∈ q, (0 : R) < c) → ∀ x : R, ((0 : R) < x ∨ x = 0) → (0 : R) < evalPoly q x := by
    intro q; induction q with
    | nil => intro h; exact False.elim (h rfl)
    | cons c cs ih =>
      intro _ hc x hx
      cases cs with
      | nil =>
        simp only [evalPoly_cons, evalPoly_nil, mul_zero_r, add_zero_r]
        exact hc c (List.Mem.head _)
      | cons d ds =>
        rw [evalPoly_cons]
        have hcs_pos := ih (List.cons_ne_nil _ _) (fun z hz => hc z (List.Mem.tail _ hz)) x hx
        rcases hx with hx_p | rfl
        · exact add_pos_r (hc c (List.Mem.head _)) (RealField.mul_pos x _ hx_p hcs_pos)
        · rw [zero_mul_r, add_zero_r]; exact hc c (List.Mem.head _)
  rcases RealField.lt_total r 0 with h | h | h
  · exact h
  · exfalso; exact RealField.lt_irrefl 0 (hr ▸ hge0 p hp hpos r (Or.inr h))
  · exfalso; exact RealField.lt_irrefl 0 (hr ▸ hge0 p hp hpos r (Or.inl h))

/-! ### Combinatorial Nat identities for Lemma 3.1 -/

private theorem sum1Nat_lin (n : Nat) :
    2 * sum1Nat n (fun k => n + 2 - k) = n * (n + 3) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hsplit : sum1Nat (m + 1) (fun k => m + 3 - k) =
        sum1Nat m (fun k => m + 2 - k) + m + 2 := by
      have hshift : ∀ r, r ≤ m → sum1Nat r (fun k => m + 3 - k) = sum1Nat r (fun k => m + 2 - k) + r := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r' ihr =>
          intro hr
          simp only [sum1Nat, ihr (by omega)]
          omega
      simp only [sum1Nat, hshift m (Nat.le_refl _)]
      omega
    have h1 : 2 * sum1Nat (m + 1) (fun k => m + 1 + 2 - k) =
              2 * sum1Nat m (fun k => m + 2 - k) + 2 * m + 4 := by
      have : sum1Nat (m + 1) (fun k => m + 1 + 2 - k) = sum1Nat (m + 1) (fun k => m + 3 - k) := rfl
      rw [this, hsplit]; omega
    have hmul1 : (m + 1) * (m + 1 + 3) = m * (m + 3) + 2 * m + 4 := by
      have : m + 1 + 3 = (m + 3) + 1 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [h1, ih, hmul1]

private theorem sum1Nat_tail (a n : Nat) (ha : a ≤ n) :
    2 * sum1Nat n (fun k => if a < k then n + 2 - k else 0) = (n - a) * (n - a + 3) := by
  -- Shift by a: induction on d = n - a
  suffices h : ∀ d, 2 * sum1Nat (a + d) (fun k => if a < k then a + d + 2 - k else 0) = d * (d + 3) by
    have hEq := h (n - a)
    have hna : a + (n - a) = n := by omega
    rw [hna] at hEq; exact hEq
  intro d
  induction d with
  | zero =>
    have h0 : ∀ r, r ≤ a → sum1Nat r (fun k => if a < k then a + 0 + 2 - k else 0) = 0 := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r' ih =>
        intro hr; simp only [sum1Nat, ih (by omega)]
        have hnot : ¬ (a < r' + 1) := by omega
        simp [hnot]
    rw [Nat.add_zero, h0 a (Nat.le_refl _)]
  | succ d' ih =>
    have hshift : ∀ r, r ≤ a + d' →
        sum1Nat r (fun k => if a < k then a + (d' + 1) + 2 - k else 0) =
        sum1Nat r (fun k => if a < k then a + d' + 2 - k else 0) + (r - a) := by
      intro r; induction r with
      | zero => intro _; simp [sum1Nat]
      | succ r' ihr =>
        intro hr
        simp only [sum1Nat, ihr (by omega)]
        by_cases hgt : a < r' + 1
        · simp only [hgt, ite_true]; omega
        · simp only [hgt, ite_false]; omega
    have hstep : sum1Nat (a + (d' + 1)) (fun k => if a < k then a + (d' + 1) + 2 - k else 0) =
        sum1Nat (a + d') (fun k => if a < k then a + d' + 2 - k else 0) + d' + 2 := by
      rw [← Nat.add_assoc]; simp only [sum1Nat]
      have hsh := hshift (a + d') (Nat.le_refl _)
      have hcongr : sum1Nat (a + d') (fun k => if a < k then a + d' + 1 + 2 - k else 0) =
                    sum1Nat (a + d') (fun k => if a < k then a + (d' + 1) + 2 - k else 0) := rfl
      rw [hcongr, hsh]
      have hgt : a < a + d' + 1 := by omega
      simp only [hgt, ite_true]; omega
    have hmul : (d' + 1) * (d' + 1 + 3) = d' * (d' + 3) + 2 * d' + 4 := by
      have : d' + 1 + 3 = (d' + 3) + 1 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [hstep, Nat.mul_add, Nat.mul_add, ih, hmul]

private theorem sum1Nat_double_ji (b a n : Nat) (hba : b ≤ a) (han : a ≤ n) :
    2 * sum1Nat a (fun i => if b < i then sum1Nat n (fun j => if a < j then j - i else 0) else 0) =
    (a - b) * (n - a) * (n - b) := by
  -- Inner sum for fixed i ≤ a: ∑_{j=a+1}^n (j - i)
  have hinner : ∀ i, i ≤ a →
      2 * sum1Nat n (fun j => if a < j then j - i else 0) = (n - a) * (n + a + 1 - 2 * i) := by
    intro i hi
    suffices hd : ∀ d, 2 * sum1Nat (a + d) (fun j => if a < j then j - i else 0) = d * (2 * a + d + 1 - 2 * i) by
      have hEq := hd (n - a)
      have hna : a + (n - a) = n := by omega
      rw [hna] at hEq
      have hrhs : 2 * a + (n - a) + 1 - 2 * i = n + a + 1 - 2 * i := by omega
      rw [hrhs] at hEq; exact hEq
    intro d; induction d with
    | zero =>
      have h0 : ∀ r, r ≤ a → sum1Nat r (fun j => if a < j then j - i else 0) = 0 := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r' ih =>
          intro hr; simp only [sum1Nat, ih (by omega)]
          have hnot : ¬ (a < r' + 1) := by omega
          simp [hnot]
      rw [Nat.add_zero, h0 a (Nat.le_refl _)]; simp
    | succ d' ih =>
      rw [← Nat.add_assoc]; simp only [sum1Nat]
      have hgt : a < a + d' + 1 := by omega
      simp only [hgt, ite_true]
      have hmul : (d' + 1) * (2 * a + (d' + 1) + 1 - 2 * i) =
                  d' * (2 * a + d' + 1 - 2 * i) + 2 * (a + d' + 1 - i) := by
        have hsub : 2 * a + (d' + 1) + 1 - 2 * i = (2 * a + d' + 1 - 2 * i) + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      rw [Nat.mul_add, ih, hmul]
  -- Sum over i from b+1 to a using hinner!
  have houter : ∀ r, b ≤ r → r ≤ a →
      2 * sum1Nat r (fun i => if b < i then sum1Nat n (fun j => if a < j then j - i else 0) else 0) =
      (r - b) * (n - a) * (n + a - b - r) := by
    intro r hbr hra
    suffices hd : ∀ d, b + d ≤ a →
        2 * sum1Nat (b + d) (fun i => if b < i then sum1Nat n (fun j => if a < j then j - i else 0) else 0) =
        d * (n - a) * (n + a - 2 * b - d) by
      have hEq := hd (r - b) (by omega)
      have hrb : b + (r - b) = r := by omega
      rw [hrb] at hEq
      have hrhs : n + a - 2 * b - (r - b) = n + a - b - r := by omega
      rw [hrhs] at hEq; exact hEq
    intro d hbd; induction d with
    | zero =>
      have h0 : ∀ s, s ≤ b → sum1Nat s (fun i => if b < i then sum1Nat n (fun j => if a < j then j - i else 0) else 0) = 0 := by
        intro s; induction s with
        | zero => intro _; rfl
        | succ s' ih =>
          intro hs; simp only [sum1Nat, ih (by omega)]
          have hnot : ¬ (b < s' + 1) := by omega
          simp [hnot]
      rw [Nat.add_zero, h0 b (Nat.le_refl _)]; simp
    | succ d' ih =>
      rw [← Nat.add_assoc]; simp only [sum1Nat]
      have hgt : b < b + d' + 1 := by omega
      simp only [hgt, ite_true, Nat.mul_add]
      rw [ih (by omega), hinner (b + d' + 1) (by omega)]
      -- Goal: d'*(n-a)*(n+a-2b-d') + (n-a)*(n+a+1-2(b+d'+1)) = (d'+1)*(n-a)*(n+a-2b-(d'+1))
      let M := n - a
      let K := n + a - 2 * b - (d' + 1)
      have hK1 : n + a - 2 * b - d' = K + 1 := by omega
      have hK2 : n + a + 1 - 2 * (b + d' + 1) = K - d' := by omega
      rw [hK1, hK2]
      have hKge : d' ≤ K := by omega
      change d' * M * (K + 1) + M * (K - d') = (d' + 1) * M * K
      have h1 : d' * M * (K + 1) = d' * M * K + d' * M := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : M * (K - d') + d' * M = M * K := by
        rw [Nat.mul_comm d' M, ← Nat.mul_add, Nat.sub_add_cancel hKge]
      have h3 : (d' + 1) * M * K = d' * M * K + M * K := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      rw [h1, h3, Nat.add_assoc, Nat.add_comm (d' * M) (M * (K - d')), h2]
  have hres := houter a hba (Nat.le_refl _)
  have hna : n + a - b - a = n - b := by omega
  rw [hna] at hres; exact hres

private theorem even_mul_add3 (m : Nat) : 2 * (m * (m + 3) / 2) = m * (m + 3) := by
  have hev : (m * (m + 3)) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [Nat.mul_mod, hm]; simp
    · rw [Nat.mul_mod, hm]; omega
  omega

private theorem even_triple (a b n : Nat) (hba : b ≤ a) (han : a ≤ n) :
    2 * ((a - b) * (n - a) * (n - b) / 2) = (a - b) * (n - a) * (n - b) := by
  have hev : ((a - b) * (n - a) * (n - b)) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (a - b) with h1 | h1
    · rw [Nat.mul_mod ((a - b) * (n - a)), Nat.mul_mod (a - b), h1]; simp
    · rcases Nat.mod_two_eq_zero_or_one (n - a) with h2 | h2
      · rw [Nat.mul_mod ((a - b) * (n - a)), Nat.mul_mod (a - b), h2]; simp
      · have h3 : (n - b) % 2 = 0 := by omega
        rw [Nat.mul_mod ((a - b) * (n - a)), h3]; simp
  omega

/-! ### Lemma 3.1: The Universal Wronskian Identity -/

/-- **Lemma 3.1 (Universal Wronskian Identity):** Exact polynomial identity for all `n ≥ 2`. -/
theorem universal_wronskian_identity (n : Nat) (hn : 2 ≤ n) (x : R) :
    evalPoly (polyWronskian (qPoly (n + 1) (n + 1)) (OPoly (n + 1))) x =
      natCastR (n + 1) * (evalPoly (OPoly n) x * evalPoly (OPoly n) x)
      + sum1R n (fun j => natCastR (n + 1 - j) * evalPoly (polyWronskian (polyMulX (OPoly n)) (qPoly n j)) x)
      + sum1R n (fun k => natCastR (k - 1) * evalPoly (polyWronskian (qPoly n k) (OPoly n)) x)
      + natCastR (n * n * (n + 3) / 2) * (evalPoly (OPoly (n - 1)) x * evalPoly (OPoly (n - 1)) x)
      + sum1R (n - 1) (fun a =>
          natCastR (n * (n - a) * (n - a + 3) / 2) *
            (evalPoly (polyWronskian (qPoly (n - 1) a) (OPoly (n - 1))) x
             + evalPoly (polyWronskian (polyMulX (OPoly (n - 1))) (qPoly (n - 1) a)) x)) := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hnm1_succ : (n - 1) + 1 = n := by omega
  -- Helper: W(f, g) depends only on pointwise values of f and g!
  let W (f g : List R) : R := evalPoly (polyWronskian f g) x
  have hW_eq : ∀ f1 f2 g1 g2 : List R,
      (∀ y, evalPoly f1 y = evalPoly f2 y) → (∀ y, evalPoly g1 y = evalPoly g2 y) →
      W f1 g1 = W f2 g2 := fun f1 f2 g1 g2 hf hg => by
    simp only [W, evalPoly_wronskian, hf x, hg x,
               evalPoly_deriv_eq_of_eval_eq f1 f2 hf x,
               evalPoly_deriv_eq_of_eval_eq g1 g2 hg x]
  -- Step 1: Expand W(q_{n+1, n+1}, O_{n+1}) in terms of level n!
  have hstep1 : W (qPoly (n + 1) (n + 1)) (OPoly (n + 1)) =
      natCastR (n + 1) * (evalPoly (OPoly n) x * evalPoly (OPoly n) x)
      + sum1R n (fun j => natCastR (n + 1 - j) * W (polyMulX (OPoly n)) (qPoly n j))
      + sum1R n (fun k => natCastR (k - 1) * W (qPoly n k) (OPoly n))
      + (sum1R n (fun k => natCastR (n + 2 - k) * W (qPoly n k) (OPoly n))
         - sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (j - i) * W (qPoly n i) (qPoly n j) else 0))) := by
    have hq_exp : ∀ y, evalPoly (qPoly (n + 1) (n + 1) : List R) y =
        evalPoly (polyAdd (polyMulX (OPoly n)) (polySum1 n (qPoly n))) y := fun y => by
      simpa using evalPoly_qPoly_succ n (n + 1) hn1 y
    have hO_exp : ∀ y, evalPoly (OPoly (n + 1) : List R) y =
        evalPoly (polyAdd (polyScale (natCastR (n + 1)) (OPoly n))
                          (polySum1 n (fun j => polyScale (natCastR (n + 1 - j)) (qPoly n j)))) y :=
      evalPoly_OPoly_succ_q n hn1
    rw [hW_eq _ _ _ _ hq_exp hO_exp]
    simp only [W]
    rw [wronskian_add_left, wronskian_add_right, wronskian_add_right,
        wronskian_scale_right, wronskian_mulX_self,
        wronskian_sum1_right, wronskian_scale_right, wronskian_sum1_left,
        wronskian_sum1_left]
    -- Simplify the sum1_right + scale_right terms
    have hT2 : sum1R n (fun j => evalPoly (polyWronskian (polyMulX (OPoly n)) (polyScale (natCastR (n + 1 - j)) (qPoly n j))) x) =
        sum1R n (fun j => natCastR (n + 1 - j) * W (polyMulX (OPoly n)) (qPoly n j)) :=
      sum1R_congr n _ _ (fun j _ _ => wronskian_scale_right _ _ _ x)
    have hT3 : natCastR (n + 1) * sum1R n (fun k => W (qPoly n k) (OPoly n)) =
        sum1R n (fun k => natCastR (k - 1) * W (qPoly n k) (OPoly n)) +
        sum1R n (fun k => natCastR (n + 2 - k) * W (qPoly n k) (OPoly n)) := by
      rw [sum1R_mul_left, ← sum1R_add]
      apply sum1R_congr; intro k hk1 hkn
      rw [← right_distrib_r, ← natCastR_add]
      have hkn' : (k - 1) + (n + 2 - k) = n + 1 := by omega
      rw [hkn']
    -- Double sum: ∑_i ∑_j (n+1-j) W(q_i, q_j) = - ∑_{i<j} (j-i) W(q_i, q_j)!
    have hT4 : sum1R n (fun i => evalPoly (polyWronskian (qPoly n i) (polySum1 n (fun j => polyScale (natCastR (n + 1 - j)) (qPoly n j)))) x) =
        -(sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (j - i) * W (qPoly n i) (qPoly n j) else 0))) := by
      have h1 : sum1R n (fun i => evalPoly (polyWronskian (qPoly n i) (polySum1 n (fun j => polyScale (natCastR (n + 1 - j)) (qPoly n j)))) x) =
          sum1R n (fun i => sum1R n (fun j => natCastR (n + 1 - j) * W (qPoly n i) (qPoly n j))) := by
        apply sum1R_congr; intro i _ _
        rw [wronskian_sum1_right]
        apply sum1R_congr; intro j _ _
        exact wronskian_scale_right _ _ _ x
      rw [h1]
      -- Split each (i, j) into i < j, i = j (0), and j < i (swap via antisymmetry)!
      have hsplit : sum1R n (fun i => sum1R n (fun j => natCastR (n + 1 - j) * W (qPoly n i) (qPoly n j))) =
          sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (n + 1 - j) * W (qPoly n i) (qPoly n j) else 0)) +
          sum1R n (fun i => sum1R n (fun j => if j < i then natCastR (n + 1 - j) * W (qPoly n i) (qPoly n j) else 0)) := by
        rw [← sum1R_add]
        apply sum1R_congr; intro i _ _
        rw [← sum1R_add]
        apply sum1R_congr; intro j _ _
        rcases Nat.lt_trichotomy i j with hlt | heq | hgt
        · have hnot : ¬ (j < i) := by omega
          simp [hlt, hnot, add_zero_r]
        · subst heq
          have hnot : ¬ (i < i) := Nat.lt_irrefl i
          simp only [hnot, ite_false, add_zero_r, W, wronskian_self, mul_zero_r]
        · have hnot : ¬ (i < j) := by omega
          simp [hgt, hnot, RealField.zero_add]
      rw [hsplit]
      -- Swap i and j in the second sum and use W(q_j, q_i) = -W(q_i, q_j)!
      rw [sum1R_swap n n (fun i j => if j < i then natCastR (n + 1 - j) * W (qPoly n i) (qPoly n j) else 0)]
      -- Now second sum is ∑_i ∑_j (if i < j then (n+1-i) * W(q_j, q_i) else 0)
      have hcomb :
          sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (n + 1 - j) * W (qPoly n i) (qPoly n j) else 0)) +
          sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (n + 1 - i) * W (qPoly n j) (qPoly n i) else 0)) =
          -(sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (j - i) * W (qPoly n i) (qPoly n j) else 0))) := by
        -- Show LHS + RHS_pos = 0
        have hsum0 :
            (sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (n + 1 - j) * W (qPoly n i) (qPoly n j) else 0)) +
             sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (n + 1 - i) * W (qPoly n j) (qPoly n i) else 0))) +
            sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (j - i) * W (qPoly n i) (qPoly n j) else 0)) = 0 := by
          rw [← sum1R_add, ← sum1R_add]
          apply sum1R_eq_zero n; intro i hi1 hin
          rw [← sum1R_add, ← sum1R_add]
          apply sum1R_eq_zero n; intro j hj1 hjn
          by_cases hlt : i < j
          · simp only [hlt, ite_true]
            have hanti : W (qPoly n j) (qPoly n i) = -(W (qPoly n i) (qPoly n j)) := wronskian_antisymm _ _ x
            rw [hanti, mul_neg_r, RealField.add_assoc, RealField.add_comm (-(natCastR (n + 1 - i) * W (qPoly n i) (qPoly n j))),
                ← RealField.add_assoc, ← right_distrib_r, ← natCastR_add]
            have heq_n : (n + 1 - j) + (j - i) = n + 1 - i := by omega
            rw [heq_n, add_right_neg_r]
          · simp [hlt, add_zero_r]
        have h2 := congrArg (fun z => z - sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (j - i) * W (qPoly n i) (qPoly n j) else 0))) hsum0
        rw [sub_eq_add_neg, sub_eq_add_neg, RealField.add_assoc, add_right_neg_r, add_zero_r, RealField.zero_add] at h2
        exact h2
      exact hcomb
    rw [hT2, hT3, hT4]
    let A := natCastR (n + 1) * (evalPoly (OPoly n) x * evalPoly (OPoly n) x)
    let B := sum1R n (fun j => natCastR (n + 1 - j) * W (polyMulX (OPoly n)) (qPoly n j))
    let C := sum1R n (fun k => natCastR (k - 1) * W (qPoly n k) (OPoly n))
    let D := sum1R n (fun k => natCastR (n + 2 - k) * W (qPoly n k) (OPoly n))
    let E := sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (j - i) * W (qPoly n i) (qPoly n j) else 0))
    change (A + B) + ((C + D) + (-E)) = A + B + C + (D - E)
    rw [sub_eq_add_neg, RealField.add_assoc C D (-E), ← RealField.add_assoc (A + B) C (D + (-E))]
  -- Step 2: Expand the difference Δ_n = D - E in terms of level n - 1!
  have hstep2 :
      sum1R n (fun k => natCastR (n + 2 - k) * W (qPoly n k) (OPoly n))
      - sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (j - i) * W (qPoly n i) (qPoly n j) else 0)) =
      natCastR (n * n * (n + 3) / 2) * (evalPoly (OPoly (n - 1)) x * evalPoly (OPoly (n - 1)) x)
      + sum1R (n - 1) (fun a =>
          natCastR (n * (n - a) * (n - a + 3) / 2) *
            (W (qPoly (n - 1) a) (OPoly (n - 1)) + W (polyMulX (OPoly (n - 1))) (qPoly (n - 1) a))) := by
    let m := n - 1
    have hmn : m + 1 = n := hnm1_succ
    have hq_exp : ∀ k, ∀ y, evalPoly (qPoly n k : List R) y =
        evalPoly (polyAdd (polyMulX (OPoly m)) (polySum1 (k - 1) (qPoly m))) y := fun k y => by
      have h := evalPoly_qPoly_succ m k hnm1 y; rw [hmn] at h; exact h
    have hO_exp : ∀ y, evalPoly (OPoly n : List R) y =
        evalPoly (polyAdd (polyScale (natCastR n) (OPoly m))
                          (polySum1 m (fun b => polyScale (natCastR (n - b)) (qPoly m b)))) y := fun y => by
      have h := evalPoly_OPoly_succ_q m hnm1 y; rw [hmn] at h; exact h
    -- Part A: First sum = ∑_{k=1}^n (n+2-k) W(q_{n,k}, O_n)
    have hFirst :
        sum1R n (fun k => natCastR (n + 2 - k) * W (qPoly n k) (OPoly n)) =
        natCastR (n * n * (n + 3) / 2) * (evalPoly (OPoly m) x * evalPoly (OPoly m) x)
        + sum1R m (fun a => natCastR (n * (n - a) * (n - a + 3) / 2) * W (qPoly m a) (OPoly m))
        + sum1R m (fun a => natCastR (n * (n + 3) / 2 * (n - a)) * W (polyMulX (OPoly m)) (qPoly m a))
        + sum1R m (fun b => sum1R m (fun a => if b < a then
            natCastR ((a - b) * (n - a) * (n - b) / 2) * W (qPoly m b) (qPoly m a) else 0)) := by
      -- Expand each W(q_{n,k}, O_n) using hq_exp and hO_exp
      have hexp_k : ∀ k, 1 ≤ k → k ≤ n →
          W (qPoly n k) (OPoly n) =
          natCastR n * (evalPoly (OPoly m) x * evalPoly (OPoly m) x)
          + sum1R m (fun a => natCastR (n - a) * W (polyMulX (OPoly m)) (qPoly m a))
          + sum1R m (fun a => if a < k then natCastR n * W (qPoly m a) (OPoly m) else 0)
          + sum1R m (fun b => if b < k then sum1R m (fun a => natCastR (n - a) * W (qPoly m b) (qPoly m a)) else 0) := by
        intro k hk1 hkn
        rw [hW_eq _ _ _ _ (hq_exp k) hO_exp]
        simp only [W]
        rw [wronskian_add_left, wronskian_add_right, wronskian_add_right,
            wronskian_scale_right, wronskian_mulX_self, wronskian_sum1_right,
            wronskian_scale_right, wronskian_sum1_left, wronskian_sum1_left]
        have h1 : sum1R m (fun a => evalPoly (polyWronskian (polyMulX (OPoly m)) (polyScale (natCastR (n - a)) (qPoly m a))) x) =
            sum1R m (fun a => natCastR (n - a) * W (polyMulX (OPoly m)) (qPoly m a)) :=
          sum1R_congr m _ _ (fun a _ _ => wronskian_scale_right _ _ _ x)
        have hpad : ∀ (f : Nat → R), sum1R (k - 1) f = sum1R m (fun a => if a < k then f a else 0) := by
          intro f
          have hkm : k - 1 ≤ m := by omega
          suffices hp : ∀ r, k - 1 ≤ r → sum1R (k - 1) f = sum1R r (fun a => if a < k then f a else 0) from hp m hkm
          intro r hr; induction r with
          | zero =>
            have hk0 : k - 1 = 0 := by omega
            rw [hk0]; rfl
          | succ r' ihr =>
            by_cases hlt : r' + 1 < k
            · have heq : r' + 1 = k - 1 := by omega
              -- Wait: if r'+1 < k then r'+1 ≤ k-1, and k-1 ≤ r'+1 => r'+1 = k-1!
              rw [← heq]; simp only [sum1R, hlt, ite_true]
              congr 1
              -- need sum1R r' f = sum1R r' (fun a => if a < k then f a else 0)
              apply sum1R_congr; intro a _ har
              have ha : a < k := by omega
              simp [ha]
            · simp only [sum1R, hlt, ite_false, add_zero_r]
              exact ihr (by omega)
        have h2 : natCastR n * sum1R (k - 1) (fun a => W (qPoly m a) (OPoly m)) =
            sum1R m (fun a => if a < k then natCastR n * W (qPoly m a) (OPoly m) else 0) := by
          rw [sum1R_mul_left, hpad]
        have h3 : sum1R (k - 1) (fun b => evalPoly (polyWronskian (qPoly m b) (polySum1 m (fun a => polyScale (natCastR (n - a)) (qPoly m a)))) x) =
            sum1R m (fun b => if b < k then sum1R m (fun a => natCastR (n - a) * W (qPoly m b) (qPoly m a)) else 0) := by
          rw [hpad]
          apply sum1R_congr; intro b _ _
          by_cases hlt : b < k
          · simp only [hlt, ite_true]
            rw [wronskian_sum1_right]
            apply sum1R_congr; intro a _ _; exact wronskian_scale_right _ _ _ x
          · simp [hlt]
        rw [h1, h2, h3, ← RealField.add_assoc]
      -- Sum hexp_k over k = 1..n weighted by (n + 2 - k)!
      have hsum_all :
          sum1R n (fun k => natCastR (n + 2 - k) * W (qPoly n k) (OPoly n)) =
          sum1R n (fun k => natCastR (n + 2 - k) * (natCastR n * (evalPoly (OPoly m) x * evalPoly (OPoly m) x)))
          + sum1R n (fun k => natCastR (n + 2 - k) * sum1R m (fun a => natCastR (n - a) * W (polyMulX (OPoly m)) (qPoly m a)))
          + sum1R n (fun k => natCastR (n + 2 - k) * sum1R m (fun a => if a < k then natCastR n * W (qPoly m a) (OPoly m) else 0))
          + sum1R n (fun k => natCastR (n + 2 - k) * sum1R m (fun b => if b < k then sum1R m (fun a => natCastR (n - a) * W (qPoly m b) (qPoly m a)) else 0)) := by
        rw [← sum1R_add, ← sum1R_add, ← sum1R_add]
        apply sum1R_congr; intro k hk1 hkn
        rw [hexp_k k hk1 hkn, RealField.left_distrib, RealField.left_distrib, RealField.left_distrib]
      rw [hsum_all]
      -- Simplify each of the 4 sums!
      have hlin_val : sum1R n (fun k => (natCastR (n + 2 - k) : R)) = natCastR (n * (n + 3) / 2) := by
        rw [← natCastR_sum1Nat]; congr 1
        have h1 := sum1Nat_lin n; have h2 := even_mul_add3 n
        rw [← h2] at h1; exact Nat.eq_of_mul_eq_mul_left (by omega) h1
      have htail_val : ∀ a, a ≤ n →
          sum1R n (fun k => if a < k then (natCastR (n + 2 - k) : R) else 0) = natCastR ((n - a) * (n - a + 3) / 2) := by
        intro a ha
        have hif : sum1R n (fun k => if a < k then (natCastR (n + 2 - k) : R) else 0) =
                   sum1R n (fun k => natCastR (if a < k then n + 2 - k else 0)) :=
          sum1R_congr n _ _ (fun k _ _ => by by_cases h : a < k <;> simp [h, natCastR_zero])
        rw [hif, ← natCastR_sum1Nat]; congr 1
        have h1 := sum1Nat_tail a n ha; have h2 := even_mul_add3 (n - a)
        rw [← h2] at h1; exact Nat.eq_of_mul_eq_mul_left (by omega) h1
      -- Term 1: (n*(n+3)/2) * n * O_m^2 = (n*n*(n+3)/2) * O_m^2
      have hS1 : sum1R n (fun k => natCastR (n + 2 - k) * (natCastR n * (evalPoly (OPoly m) x * evalPoly (OPoly m) x))) =
          natCastR (n * n * (n + 3) / 2) * (evalPoly (OPoly m) x * evalPoly (OPoly m) x) := by
        rw [← sum1R_mul_right, hlin_val, ← RealField.mul_assoc, ← natCastR_mul]
        congr 2
        have h2 := even_mul_add3 n
        have h3 : n * n * (n + 3) = n * (n * (n + 3)) := Nat.mul_assoc n n (n + 3)
        have h4 : (n * (n + 3) / 2) * n = n * (n * (n + 3) / 2) := Nat.mul_comm _ _
        rw [h4, h3, ← h2, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      -- Term 2: (n*(n+3)/2) * ∑_a (n-a) W(t O_m, q_{m,a})
      have hS2 : sum1R n (fun k => natCastR (n + 2 - k) * sum1R m (fun a => natCastR (n - a) * W (polyMulX (OPoly m)) (qPoly m a))) =
          sum1R m (fun a => natCastR (n * (n + 3) / 2 * (n - a)) * W (polyMulX (OPoly m)) (qPoly m a)) := by
        rw [← sum1R_mul_right, hlin_val, sum1R_mul_left]
        apply sum1R_congr; intro a _ _
        rw [← RealField.mul_assoc, ← natCastR_mul]
      -- Term 3: ∑_a α_a * n * W(q_{m,a}, O_m)
      have hS3 : sum1R n (fun k => natCastR (n + 2 - k) * sum1R m (fun a => if a < k then natCastR n * W (qPoly m a) (OPoly m) else 0)) =
          sum1R m (fun a => natCastR (n * (n - a) * (n - a + 3) / 2) * W (qPoly m a) (OPoly m)) := by
        have hmv : sum1R n (fun k => natCastR (n + 2 - k) * sum1R m (fun a => if a < k then natCastR n * W (qPoly m a) (OPoly m) else 0)) =
            sum1R n (fun k => sum1R m (fun a => (if a < k then natCastR (n + 2 - k) else 0) * (natCastR n * W (qPoly m a) (OPoly m)))) := by
          apply sum1R_congr; intro k _ _
          rw [sum1R_mul_left]
          apply sum1R_congr; intro a _ _
          by_cases h : a < k <;> simp [h, mul_zero_r, zero_mul_r]
        rw [hmv, sum1R_swap]
        apply sum1R_congr; intro a _ ham
        rw [← sum1R_mul_right, htail_val a (by omega), ← RealField.mul_assoc, ← natCastR_mul]
        congr 2
        have h2 := even_mul_add3 (n - a)
        have h3 : n * (n - a) * (n - a + 3) = n * ((n - a) * (n - a + 3)) := Nat.mul_assoc _ _ _
        have h4 : ((n - a) * (n - a + 3) / 2) * n = n * ((n - a) * (n - a + 3) / 2) := Nat.mul_comm _ _
        rw [h4, h3, ← h2, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      -- Term 4: ∑_{b,a} α_b (n-a) W(q_b, q_a) = ∑_{b<a} (α_b(n-a) - α_a(n-b)) W(q_b, q_a)
      have hS4 : sum1R n (fun k => natCastR (n + 2 - k) * sum1R m (fun b => if b < k then sum1R m (fun a => natCastR (n - a) * W (qPoly m b) (qPoly m a)) else 0)) =
          sum1R m (fun b => sum1R m (fun a => if b < a then
            natCastR ((a - b) * (n - a) * (n - b) / 2) * W (qPoly m b) (qPoly m a) else 0)) := by
        have hmv : sum1R n (fun k => natCastR (n + 2 - k) * sum1R m (fun b => if b < k then sum1R m (fun a => natCastR (n - a) * W (qPoly m b) (qPoly m a)) else 0)) =
            sum1R m (fun b => sum1R m (fun a => natCastR (((n - b) * (n - b + 3) / 2) * (n - a)) * W (qPoly m b) (qPoly m a))) := by
          have h0 : sum1R n (fun k => natCastR (n + 2 - k) * sum1R m (fun b => if b < k then sum1R m (fun a => natCastR (n - a) * W (qPoly m b) (qPoly m a)) else 0)) =
              sum1R n (fun k => sum1R m (fun b => (if b < k then natCastR (n + 2 - k) else 0) * sum1R m (fun a => natCastR (n - a) * W (qPoly m b) (qPoly m a)))) := by
            apply sum1R_congr; intro k _ _
            rw [sum1R_mul_left]
            apply sum1R_congr; intro b _ _
            by_cases h : b < k <;> simp [h, mul_zero_r, zero_mul_r]
          rw [h0, sum1R_swap]
          apply sum1R_congr; intro b _ hbm
          rw [← sum1R_mul_right, htail_val b (by omega), sum1R_mul_left]
          apply sum1R_congr; intro a _ _
          rw [← RealField.mul_assoc, ← natCastR_mul]
        rw [hmv]
        -- Split into b < a and a < b (since b = a gives W = 0), swap and combine!
        have hsplit : sum1R m (fun b => sum1R m (fun a => natCastR (((n - b) * (n - b + 3) / 2) * (n - a)) * W (qPoly m b) (qPoly m a))) =
            sum1R m (fun b => sum1R m (fun a => if b < a then natCastR (((n - b) * (n - b + 3) / 2) * (n - a)) * W (qPoly m b) (qPoly m a) else 0)) +
            sum1R m (fun b => sum1R m (fun a => if a < b then natCastR (((n - b) * (n - b + 3) / 2) * (n - a)) * W (qPoly m b) (qPoly m a) else 0)) := by
          rw [← sum1R_add]
          apply sum1R_congr; intro b _ _
          rw [← sum1R_add]
          apply sum1R_congr; intro a _ _
          rcases Nat.lt_trichotomy b a with hlt | heq | hgt
          · have hnot : ¬ (a < b) := by omega
            simp [hlt, hnot, add_zero_r]
          · subst heq
            have hnot : ¬ (b < b) := Nat.lt_irrefl b
            simp only [hnot, ite_false, add_zero_r, W, wronskian_self, mul_zero_r]
          · have hnot : ¬ (b < a) := by omega
            simp [hgt, hnot, RealField.zero_add]
        rw [hsplit, sum1R_swap m m (fun b a => if a < b then natCastR (((n - b) * (n - b + 3) / 2) * (n - a)) * W (qPoly m b) (qPoly m a) else 0),
            ← sum1R_add]
        apply sum1R_congr; intro b hb1 hbm
        rw [← sum1R_add]
        apply sum1R_congr; intro a ha1 ham
        by_cases hlt : b < a
        · simp only [hlt, ite_true]
          have hanti : W (qPoly m a) (qPoly m b) = -(W (qPoly m b) (qPoly m a)) := wronskian_antisymm _ _ x
          rw [hanti, mul_neg_r, ← sub_eq_add_neg, ← sub_mul_r]
          have hdiff : ((n - a) * (n - a + 3) / 2) * (n - b) ≤ ((n - b) * (n - b + 3) / 2) * (n - a) ∧
              ((n - b) * (n - b + 3) / 2) * (n - a) - ((n - a) * (n - a + 3) / 2) * (n - b) =
              (a - b) * (n - a) * (n - b) / 2 := by
            have he1 := even_mul_add3 (n - b)
            have he2 := even_mul_add3 (n - a)
            have he3 := even_triple a b n (by omega) (by omega)
            let X := n - b
            let Y := n - a
            have hXY : X = Y + (a - b) := by omega
            -- 2 * (X*(X+3)/2 * Y) = X*(X+3)*Y, 2 * (Y*(Y+3)/2 * X) = Y*(Y+3)*X
            have hl : 2 * ((X * (X + 3) / 2) * Y) = X * (X + 3) * Y := by
              rw [← Nat.mul_assoc, he1]
            have hr : 2 * ((Y * (Y + 3) / 2) * X) = Y * (Y + 3) * X := by
              rw [← Nat.mul_assoc, he2]
            have halg : X * (X + 3) * Y = Y * (Y + 3) * X + (a - b) * Y * X := by
              have hA : X * (X + 3) * Y = X * Y * (X + 3) := by
                rw [Nat.mul_assoc X (X + 3) Y, Nat.mul_comm (X + 3) Y, ← Nat.mul_assoc]
              have hB : Y * (Y + 3) * X = X * Y * (Y + 3) := by
                rw [Nat.mul_assoc Y (Y + 3) X, Nat.mul_comm (Y + 3) X, ← Nat.mul_assoc, Nat.mul_comm Y X]
              have hC : (a - b) * Y * X = X * Y * (a - b) := by
                rw [Nat.mul_comm (a - b) Y, Nat.mul_assoc Y (a - b) X, Nat.mul_comm (a - b) X,
                    ← Nat.mul_assoc Y X (a - b), Nat.mul_comm Y X]
              rw [hA, hB, hC, ← Nat.mul_add]
              congr 1; omega
            have htot : 2 * ((X * (X + 3) / 2) * Y) = 2 * ((Y * (Y + 3) / 2) * X + (a - b) * Y * X / 2) := by
              rw [hl, Nat.mul_add 2, hr, he3]; exact halg
            have htot' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) htot
            dsimp only [X, Y] at htot'
            omega
          rw [← natCastR_sub _ _ hdiff.1, hdiff.2]
        · simp [hlt, add_zero_r]
      rw [hS1, hS2, hS3, hS4]
      -- Reorder S1 + S2 + S3 + S4 -> S1 + S3 + S2 + S4
      let T1 := natCastR (n * n * (n + 3) / 2) * (evalPoly (OPoly m) x * evalPoly (OPoly m) x)
      let T2 := sum1R m (fun a => natCastR (n * (n + 3) / 2 * (n - a)) * W (polyMulX (OPoly m)) (qPoly m a))
      let T3 := sum1R m (fun a => natCastR (n * (n - a) * (n - a + 3) / 2) * W (qPoly m a) (OPoly m))
      let T4 := sum1R m (fun b => sum1R m (fun a => if b < a then natCastR ((a - b) * (n - a) * (n - b) / 2) * W (qPoly m b) (qPoly m a) else 0))
      change T1 + T2 + T3 + T4 = T1 + T3 + T2 + T4
      rw [RealField.add_assoc T1 T2 T3, RealField.add_comm T2 T3, ← RealField.add_assoc T1 T3 T2]
    -- Part B: Second sum = ∑_{1 ≤ i < j ≤ n} (j - i) W(q_{n, i}, q_{n, j})
    have hSecond :
        sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (j - i) * W (qPoly n i) (qPoly n j) else 0)) =
        sum1R m (fun a => natCastR (a * n * (n - a) / 2) * W (polyMulX (OPoly m)) (qPoly m a))
        + sum1R m (fun b => sum1R m (fun a => if b < a then
            natCastR ((a - b) * (n - a) * (n - b) / 2) * W (qPoly m b) (qPoly m a) else 0)) := by
      -- For each 1 ≤ i < j ≤ n, expand W(q_{n,i}, q_{n,j})!
      -- q_{n,i} = t O_m + ∑_{b<i} q_{m,b}, q_{n,j} = t O_m + ∑_{a<j} q_{m,a}.
      -- Note: W(t O_m, t O_m) = 0; for a < i, W(t O_m, q_{m,a}) + W(q_{m,a}, t O_m) = 0;
      -- for b, a < i, W(q_{m,b}, q_{m,a}) sums to 0 by antisymmetry!
      -- So W(q_{n,i}, q_{n,j}) = ∑_{i ≤ a < j} W(t O_m, q_{m,a}) + ∑_{b < i ≤ a < j} W(q_{m,b}, q_{m,a})!
      have hexp_ij : ∀ i j, 1 ≤ i → i < j → j ≤ n →
          W (qPoly n i) (qPoly n j) =
          sum1R m (fun a => if i ≤ a ∧ a < j then W (polyMulX (OPoly m)) (qPoly m a) else 0)
          + sum1R m (fun b => sum1R m (fun a => if b < i ∧ i ≤ a ∧ a < j then W (qPoly m b) (qPoly m a) else 0)) := by
        intro i j hi1 hij hjn
        -- Write q_{n,j} = q_{n,i} + ∑_{a=i}^{j-1} q_{m,a}!
        have hqj_split : ∀ y, evalPoly (qPoly n j : List R) y =
            evalPoly (polyAdd (qPoly n i) (polySum1 m (fun a => if i ≤ a ∧ a < j then qPoly m a else []))) y := by
          intro y
          rw [hq_exp j y, evalPoly_add, evalPoly_add, hq_exp i y, evalPoly_add,
              evalPoly_polySum1, evalPoly_polySum1, evalPoly_polySum1, RealField.add_assoc]
          congr 1
          have hpad : ∀ (k : Nat) (hk : k ≤ m + 1),
              sum1R (k - 1) (fun a => evalPoly (qPoly m a) y) =
              sum1R m (fun a => if a < k then evalPoly (qPoly m a) y else 0) := by
            intro k hk
            suffices hp : ∀ r, k - 1 ≤ r →
                sum1R (k - 1) (fun a => evalPoly (qPoly m a) y) =
                sum1R r (fun a => if a < k then evalPoly (qPoly m a) y else 0) from hp m (by omega)
            intro r hr; induction r with
            | zero =>
              have hk0 : k - 1 = 0 := by omega
              rw [hk0]; rfl
            | succ r' ihr =>
              by_cases hlt : r' + 1 < k
              · have heq : r' + 1 = k - 1 := by omega
                rw [← heq]; simp only [sum1R, hlt, ite_true]; congr 1
                apply sum1R_congr; intro a _ har
                have ha : a < k := by omega
                simp [ha]
              · simp only [sum1R, hlt, ite_false, add_zero_r]; exact ihr (by omega)
          rw [hpad j (by omega), hpad i (by omega), ← sum1R_add]
          apply sum1R_congr; intro a _ _
          by_cases h1 : a < i
          · have h2 : a < j := by omega
            have h3 : ¬ (i ≤ a ∧ a < j) := by omega
            simp only [h3, ite_false]; simp only [h1, h2, ite_true, evalPoly_nil, add_zero_r]
          · by_cases h2 : a < j
            · have h3 : i ≤ a ∧ a < j := ⟨by omega, h2⟩
              simp only [if_pos h3, if_neg h1, if_pos h2, RealField.zero_add]
            · have h3 : ¬ (i ≤ a ∧ a < j) := by omega
              simp only [h3, ite_false]; simp only [h1, h2, ite_false, evalPoly_nil, add_zero_r]
        rw [hW_eq _ _ _ _ (fun _ => rfl) hqj_split]
        simp only [W]
        rw [wronskian_add_right, wronskian_self, RealField.zero_add]
        change W (qPoly n i) _ = _
        rw [hW_eq _ _ _ _ (hq_exp i) (fun _ => rfl)]
        simp only [W]
        rw [wronskian_add_left, wronskian_sum1_right, wronskian_sum1_left]
        congr 1
        · apply sum1R_congr; intro a _ _
          by_cases h : i ≤ a ∧ a < j
          · simp [h]
          · simp [h, evalPoly_wronskian, polyDeriv, evalPoly_nil, mul_zero_r, sub_self_r]
        · have hpad : ∀ (f : Nat → R), sum1R (i - 1) f = sum1R m (fun b => if b < i then f b else 0) := by
            intro f
            suffices hp : ∀ r, i - 1 ≤ r → sum1R (i - 1) f = sum1R r (fun b => if b < i then f b else 0) from hp m (by omega)
            intro r hr; induction r with
            | zero =>
              have hi0 : i - 1 = 0 := by omega
              rw [hi0]; rfl
            | succ r' ihr =>
              by_cases hlt : r' + 1 < i
              · have heq : r' + 1 = i - 1 := by omega
                rw [← heq]; simp only [sum1R, hlt, ite_true]; congr 1
                apply sum1R_congr; intro b _ hbr
                have hb : b < i := by omega
                simp [hb]
              · simp only [sum1R, hlt, ite_false, add_zero_r]; exact ihr (by omega)
          rw [hpad]
          apply sum1R_congr; intro b _ _
          by_cases hbi : b < i
          · simp only [hbi, ite_true, wronskian_sum1_right]
            apply sum1R_congr; intro a _ _
            by_cases h : i ≤ a ∧ a < j
            · simp [h]
            · simp [h, evalPoly_wronskian, polyDeriv, evalPoly_nil, mul_zero_r, sub_self_r]
          · simp only [hbi, ite_false]
            exact (sum1R_eq_zero m _ (fun a _ _ => by simp [hbi])).symm
      -- Substitute hexp_ij into the double sum over 1 ≤ i < j ≤ n!
      have hsub_ij :
          sum1R n (fun i => sum1R n (fun j => if i < j then natCastR (j - i) * W (qPoly n i) (qPoly n j) else 0)) =
          sum1R n (fun i => sum1R n (fun j => sum1R m (fun a =>
            if i ≤ a ∧ a < j then natCastR (j - i) * W (polyMulX (OPoly m)) (qPoly m a) else 0)))
          + sum1R n (fun i => sum1R n (fun j => sum1R m (fun b => sum1R m (fun a =>
            if b < i ∧ i ≤ a ∧ a < j then natCastR (j - i) * W (qPoly m b) (qPoly m a) else 0)))) := by
        rw [← sum1R_add]
        apply sum1R_congr; intro i hi1 hin
        rw [← sum1R_add]
        apply sum1R_congr; intro j hj1 hjn
        by_cases hij : i < j
        · simp only [hij, ite_true, hexp_ij i j hi1 hij hjn, RealField.left_distrib, sum1R_mul_left]
          congr 1
          · apply sum1R_congr; intro a _ _; by_cases h : i ≤ a ∧ a < j <;> simp [h, mul_zero_r]
          · apply sum1R_congr; intro b _ _
            apply sum1R_congr; intro a _ _; by_cases h : b < i ∧ i ≤ a ∧ a < j <;> simp [h, mul_zero_r]
        · simp only [hij, ite_false]
          have h0a : sum1R m (fun a => if i ≤ a ∧ a < j then natCastR (j - i) * W (polyMulX (OPoly m)) (qPoly m a) else 0) = 0 :=
            sum1R_eq_zero m _ (fun a _ _ => by have hnot : ¬ (i ≤ a ∧ a < j) := (by omega); simp [hnot])
          have h0b : sum1R m (fun b => sum1R m (fun a => if b < i ∧ i ≤ a ∧ a < j then natCastR (j - i) * W (qPoly m b) (qPoly m a) else 0)) = 0 :=
            sum1R_eq_zero m _ (fun b _ _ => sum1R_eq_zero m _ (fun a _ _ => by have hnot : ¬ (b < i ∧ i ≤ a ∧ a < j) := (by omega); simp [hnot]))
          rw [h0a, h0b, add_zero_r]
      rw [hsub_ij]
      congr 1
      · -- First part: swap (i, j, a) -> (a, i, j) and apply sum1Nat_double_ji with b = 0!
        have hsw1 : sum1R n (fun i => sum1R n (fun j => sum1R m (fun a =>
              if i ≤ a ∧ a < j then natCastR (j - i) * W (polyMulX (OPoly m)) (qPoly m a) else 0))) =
            sum1R m (fun a => sum1R n (fun i => sum1R n (fun j =>
              if i ≤ a ∧ a < j then natCastR (j - i) else 0)) * W (polyMulX (OPoly m)) (qPoly m a)) := by
          have hs1 : sum1R n (fun i => sum1R n (fun j => sum1R m (fun a =>
              if i ≤ a ∧ a < j then natCastR (j - i) * W (polyMulX (OPoly m)) (qPoly m a) else 0))) =
              sum1R n (fun i => sum1R m (fun a => sum1R n (fun j =>
              if i ≤ a ∧ a < j then natCastR (j - i) * W (polyMulX (OPoly m)) (qPoly m a) else 0))) :=
            sum1R_congr n _ _ (fun i _ _ => sum1R_swap n m _)
          rw [hs1, sum1R_swap]
          apply sum1R_congr; intro a _ _
          rw [sum1R_mul_right]
          apply sum1R_congr; intro i _ _
          rw [sum1R_mul_right]
          apply sum1R_congr; intro j _ _
          by_cases h : i ≤ a ∧ a < j <;> simp [h, zero_mul_r]
        rw [hsw1]
        apply sum1R_congr; intro a ha1 ham
        congr 1
        have hcoef : sum1R n (fun i => sum1R n (fun j => if i ≤ a ∧ a < j then (natCastR (j - i) : R) else 0)) =
            natCastR (sum1Nat a (fun i => if 0 < i then sum1Nat n (fun j => if a < j then j - i else 0) else 0)) := by
          rw [natCastR_sum1Nat]
          suffices hp : ∀ r, a ≤ r →
              sum1R r (fun i => sum1R n (fun j => if i ≤ a ∧ a < j then (natCastR (j - i) : R) else 0)) =
              sum1R a (fun i => natCastR (if 0 < i then sum1Nat n (fun j => if a < j then j - i else 0) else 0)) from hp n (by omega)
          intro r hr; induction r with
          | zero => omega
          | succ r' ihr =>
            by_cases hle : r' + 1 ≤ a
            · have heq : r' + 1 = a := by omega
              rw [heq]; apply sum1R_congr; intro i hi1 hia
              have h0i : 0 < i := by omega
              simp only [h0i, ite_true, natCastR_sum1Nat]
              apply sum1R_congr; intro j _ _
              by_cases hlt : a < j <;> simp [hia, hlt, natCastR_zero]
            · simp only [sum1R]
              have h0 : sum1R n (fun j => if r' + 1 ≤ a ∧ a < j then (natCastR (j - (r' + 1)) : R) else 0) = 0 :=
                sum1R_eq_zero n _ (fun j _ _ => by simp [hle])
              rw [h0, add_zero_r]; exact ihr (by omega)
        rw [hcoef]; congr 1
        have h1 := sum1Nat_double_ji 0 a n (Nat.zero_le _) (by omega)
        have h2 := even_triple a 0 n (Nat.zero_le _) (by omega)
        simp only [Nat.sub_zero] at h1 h2
        have hcomm : a * (n - a) * n = a * n * (n - a) := by
          rw [Nat.mul_assoc a (n - a) n, Nat.mul_comm (n - a) n, ← Nat.mul_assoc]
        omega
      · -- Second part: swap (i, j, b, a) -> (b, a, i, j) and apply sum1Nat_double_ji!
        have hsw2 : sum1R n (fun i => sum1R n (fun j => sum1R m (fun b => sum1R m (fun a =>
              if b < i ∧ i ≤ a ∧ a < j then natCastR (j - i) * W (qPoly m b) (qPoly m a) else 0)))) =
            sum1R m (fun b => sum1R m (fun a =>
              sum1R n (fun i => sum1R n (fun j =>
                if b < i ∧ i ≤ a ∧ a < j then natCastR (j - i) else 0)) * W (qPoly m b) (qPoly m a))) := by
          have hs1 : sum1R n (fun i => sum1R n (fun j => sum1R m (fun b => sum1R m (fun a =>
              if b < i ∧ i ≤ a ∧ a < j then natCastR (j - i) * W (qPoly m b) (qPoly m a) else 0)))) =
              sum1R n (fun i => sum1R m (fun b => sum1R n (fun j => sum1R m (fun a =>
              if b < i ∧ i ≤ a ∧ a < j then natCastR (j - i) * W (qPoly m b) (qPoly m a) else 0)))) :=
            sum1R_congr n _ _ (fun i _ _ => sum1R_swap n m _)
          rw [hs1, sum1R_swap]
          apply sum1R_congr; intro b _ _
          have hs2 : sum1R n (fun i => sum1R n (fun j => sum1R m (fun a =>
              if b < i ∧ i ≤ a ∧ a < j then natCastR (j - i) * W (qPoly m b) (qPoly m a) else 0))) =
              sum1R n (fun i => sum1R m (fun a => sum1R n (fun j =>
              if b < i ∧ i ≤ a ∧ a < j then natCastR (j - i) * W (qPoly m b) (qPoly m a) else 0))) :=
            sum1R_congr n _ _ (fun i _ _ => sum1R_swap n m _)
          rw [hs2, sum1R_swap]
          apply sum1R_congr; intro a _ _
          rw [sum1R_mul_right]
          apply sum1R_congr; intro i _ _
          rw [sum1R_mul_right]
          apply sum1R_congr; intro j _ _
          by_cases h : b < i ∧ i ≤ a ∧ a < j <;> simp [h, zero_mul_r]
        rw [hsw2]
        apply sum1R_congr; intro b hb1 hbm
        apply sum1R_congr; intro a ha1 ham
        by_cases hba : b < a
        · simp only [hba, ite_true]
          congr 1
          have hcoef : sum1R n (fun i => sum1R n (fun j => if b < i ∧ i ≤ a ∧ a < j then (natCastR (j - i) : R) else 0)) =
              natCastR (sum1Nat a (fun i => if b < i then sum1Nat n (fun j => if a < j then j - i else 0) else 0)) := by
            rw [natCastR_sum1Nat]
            suffices hp : ∀ r, a ≤ r →
                sum1R r (fun i => sum1R n (fun j => if b < i ∧ i ≤ a ∧ a < j then (natCastR (j - i) : R) else 0)) =
                sum1R a (fun i => natCastR (if b < i then sum1Nat n (fun j => if a < j then j - i else 0) else 0)) from hp n (by omega)
            intro r hr; induction r with
            | zero => omega
            | succ r' ihr =>
              by_cases hle : r' + 1 ≤ a
              · have heq : r' + 1 = a := by omega
                rw [heq]; apply sum1R_congr; intro i hi1 hia
                by_cases hbi : b < i
                · simp only [hbi, ite_true, natCastR_sum1Nat]
                  apply sum1R_congr; intro j _ _
                  by_cases hlt : a < j <;> simp [hbi, hia, hlt, natCastR_zero]
                · simp only [hbi, ite_false, natCastR_zero]
                  exact sum1R_eq_zero n _ (fun j _ _ => by simp [hbi])
              · simp only [sum1R]
                have h0 : sum1R n (fun j => if b < r' + 1 ∧ r' + 1 ≤ a ∧ a < j then (natCastR (j - (r' + 1)) : R) else 0) = 0 :=
                  sum1R_eq_zero n _ (fun j _ _ => by simp [hle])
                rw [h0, add_zero_r]; exact ihr (by omega)
          rw [hcoef]; congr 1
          have h1 := sum1Nat_double_ji b a n (by omega) (by omega)
          have h2 := even_triple a b n (by omega) (by omega)
          omega
        · simp only [hba, ite_false]
          have h0 : sum1R n (fun i => sum1R n (fun j => if b < i ∧ i ≤ a ∧ a < j then (natCastR (j - i) : R) else 0)) = 0 :=
            sum1R_eq_zero n _ (fun i _ _ => sum1R_eq_zero n _ (fun j _ _ => by have hnot : ¬ (b < i ∧ i ≤ a ∧ a < j) := (by omega); simp [hnot]))
          rw [h0, zero_mul_r]
    -- Part C: Subtract hSecond from hFirst — cross-terms cancel identically!
    rw [hFirst, hSecond]
    let T1 := natCastR (n * n * (n + 3) / 2) * (evalPoly (OPoly m) x * evalPoly (OPoly m) x)
    let T3 := sum1R m (fun a => natCastR (n * (n - a) * (n - a + 3) / 2) * W (qPoly m a) (OPoly m))
    let T2a := sum1R m (fun a => natCastR (n * (n + 3) / 2 * (n - a)) * W (polyMulX (OPoly m)) (qPoly m a))
    let T2b := sum1R m (fun a => natCastR (a * n * (n - a) / 2) * W (polyMulX (OPoly m)) (qPoly m a))
    let Cross := sum1R m (fun b => sum1R m (fun a => if b < a then natCastR ((a - b) * (n - a) * (n - b) / 2) * W (qPoly m b) (qPoly m a) else 0))
    change (T1 + T3 + T2a + Cross) - (T2b + Cross) =
           T1 + sum1R m (fun a => natCastR (n * (n - a) * (n - a + 3) / 2) * (W (qPoly m a) (OPoly m) + W (polyMulX (OPoly m)) (qPoly m a)))
    -- Cancel Cross: (A + Cross) - (B + Cross) = A - B
    have hcancel : (T1 + T3 + T2a + Cross) - (T2b + Cross) = T1 + (T3 + (T2a - T2b)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_r, RealField.add_comm (-T2b) (-Cross),
          RealField.add_assoc (T1 + T3 + T2a) Cross (-Cross + -T2b),
          ← RealField.add_assoc Cross (-Cross) (-T2b), add_right_neg_r, RealField.zero_add,
          RealField.add_assoc T1 T3 T2a, RealField.add_assoc T1 (T3 + T2a) (-T2b),
          RealField.add_assoc T3 T2a (-T2b)]
    rw [hcancel]
    congr 1
    -- Combine T3 + (T2a - T2b)!
    have hT2_sub : T2a - T2b = sum1R m (fun a => natCastR (n * (n - a) * (n - a + 3) / 2) * W (polyMulX (OPoly m)) (qPoly m a)) := by
      simp only [T2a, T2b, ← sum1R_sub]
      apply sum1R_congr; intro a ha1 ham
      rw [← sub_mul_r]
      have hdiff : a * n * (n - a) / 2 ≤ n * (n + 3) / 2 * (n - a) ∧
          n * (n + 3) / 2 * (n - a) - a * n * (n - a) / 2 = n * (n - a) * (n - a + 3) / 2 := by
        have he1 := even_mul_add3 n
        have he2 := even_triple a 0 n (Nat.zero_le _) (by omega)
        simp only [Nat.sub_zero] at he2
        have hcomm : a * (n - a) * n = a * n * (n - a) := by
          rw [Nat.mul_assoc a (n - a) n, Nat.mul_comm (n - a) n, ← Nat.mul_assoc]
        rw [hcomm] at he2
        have he3 : 2 * (n * (n - a) * (n - a + 3) / 2) = n * (n - a) * (n - a + 3) := by
          have h := even_mul_add3 (n - a)
          have h3 : n * (n - a) * (n - a + 3) = n * ((n - a) * (n - a + 3)) := Nat.mul_assoc _ _ _
          have hev : (n * (n - a) * (n - a + 3)) % 2 = 0 := by
            rw [h3, ← h, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
          omega
        have hl : 2 * (n * (n + 3) / 2 * (n - a)) = n * (n + 3) * (n - a) := by
          rw [← Nat.mul_assoc, he1]
        have halg : n * (n + 3) * (n - a) = a * n * (n - a) + n * (n - a) * (n - a + 3) := by
          have hA : n * (n + 3) * (n - a) = n * (n - a) * (n + 3) := by
            rw [Nat.mul_assoc n (n + 3) (n - a), Nat.mul_comm (n + 3) (n - a), ← Nat.mul_assoc]
          have hB : a * n * (n - a) = n * (n - a) * a := by
            rw [Nat.mul_comm a n, Nat.mul_assoc n a (n - a), Nat.mul_comm a (n - a), ← Nat.mul_assoc]
          rw [hA, hB, ← Nat.mul_add]
          congr 1; omega
        omega
      rw [← natCastR_sub _ _ hdiff.1, hdiff.2]
    rw [hT2_sub]
    simp only [T3, ← sum1R_add]
    apply sum1R_congr; intro a _ _
    rw [RealField.left_distrib]
  -- Combine Step 1 and Step 2!
  change W (qPoly (n + 1) (n + 1)) (OPoly (n + 1)) = _
  rw [hstep1, hstep2, ← RealField.add_assoc]

end WronskianIdentity

end OrderedBigBlocks.J2
