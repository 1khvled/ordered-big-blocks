/-
  OrderedBigBlocks/ExactBaseCases.lean
  Kernel-verified (`decide`) exact integer polynomial verification of:
    1. O_1 = 1, O_2 = 2 + t, O_3 = 6 + 7t, O_4 = 24 + 45t + 6t^2, O_5 = 120 + 311t + 110t^2.
    2. Exact agreement between Proposition 2.1's last-element recurrence and
       the first-block convolution recurrence for O_{n,2}(1, t) (1 <= n <= 8).
-/

namespace OrderedBigBlocks.Exact

abbrev ZPoly := List Int

def ZPoly.trim (p : ZPoly) : ZPoly :=
  (p.reverse.dropWhile (· == 0)).reverse

def ZPoly.addAux : ZPoly → ZPoly → ZPoly
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: ZPoly.addAux as bs

def ZPoly.add (a b : ZPoly) : ZPoly := ZPoly.trim (ZPoly.addAux a b)
def ZPoly.scale (c : Int) (p : ZPoly) : ZPoly := ZPoly.trim (p.map (c * ·))
def ZPoly.mulX (p : ZPoly) : ZPoly := if p.isEmpty then [] else 0 :: p

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- First-block convolution recurrence for O_{n,2}(1, t):
    O_0 = 1, O_n = n O_{n-1} + t * sum_{r=2}^n C(n, r) O_{n-r}. -/
def buildOConv : Nat → List ZPoly
  | 0 => [[1]]
  | n + 1 =>
    let prev := buildOConv n
    let deg := n + 1
    let t1 := ZPoly.scale (Int.ofNat deg) (prev.getD n [])
    let bigSum := (List.range (deg - 1)).foldl (fun acc i =>
      let r := i + 2
      ZPoly.add acc (ZPoly.scale (Int.ofNat (choose deg r)) (prev.getD (deg - r) []))) []
    prev ++ [ZPoly.add t1 (ZPoly.mulX bigSum)]

def O_conv (n : Nat) : ZPoly := (buildOConv n).getD n []

/-- Proposition 2.1 last-element recurrence: returns `(O_n, [qt_{n,1}, ..., qt_{n,n}])`. -/
def buildJ2Pair : Nat → ZPoly × List ZPoly
  | 0 => ([1], [])
  | 1 => ([1], [[1]])
  | n + 2 =>
    let (On, qts) := buildJ2Pair (n + 1)
    let m := n + 1
    -- qt_{m+1, k} = O_m + sum_{j=1}^{k-1} qt_{m, j} for k = 1 .. m+1
    let qtsNext := (List.range (m + 1)).map fun idx =>
      let pref := qts.take idx
      pref.foldl ZPoly.add On
    -- O_{m+1} = (m+1) O_m + t * sum_{j=1}^m (m + 1 - j) qt_{m, j}
    let wSum := (List.range m).foldl (fun acc idx =>
      ZPoly.add acc (ZPoly.scale (Int.ofNat (m - idx)) (qts.getD idx []))) []
    let On1 := ZPoly.add (ZPoly.scale (Int.ofNat (m + 1)) On) (ZPoly.mulX wSum)
    (On1, qtsNext)

def O_prop21 (n : Nat) : ZPoly := (buildJ2Pair n).1

theorem O_small_rows :
    O_prop21 1 = [1] ∧
    O_prop21 2 = [2, 1] ∧
    O_prop21 3 = [6, 7] ∧
    O_prop21 4 = [24, 45, 6] ∧
    O_prop21 5 = [120, 311, 110] := by
  decide

theorem prop21_matches_convolution_n1_to_n8 :
    O_prop21 1 = O_conv 1 ∧
    O_prop21 2 = O_conv 2 ∧
    O_prop21 3 = O_conv 3 ∧
    O_prop21 4 = O_conv 4 ∧
    O_prop21 5 = O_conv 5 ∧
    O_prop21 6 = O_conv 6 ∧
    O_prop21 7 = O_conv 7 ∧
    O_prop21 8 = O_conv 8 := by
  decide

end OrderedBigBlocks.Exact
