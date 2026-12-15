import Order67G11Check

/-! A clipped contact scan at order 67. The pointwise contact inequality
and the link profile filter the finite rows. No rank information is used. -/
namespace Erdos151.Order67.G11
open G12 Generalisation12.Luna

structure Top where
  deletion : Nat
  charge : Nat
  high : Nat
  incidence : Int
  balance : Int
  lo : Int
  hi : Int

/-- Twice the local correction for repeated high incidences. -/
def clipCost (b t : Nat) : Nat :=
  2 * (t * (t - 1 + if 6 ≤ b then 2 else 0))

def allCost (d b m : Nat) : Nat :=
  let h := d-b
  2 * ((d-1)*b + (h*(h-1)/2 - m))

def highCost (d b t : Nat) : Nat :=
  2 * (t * (b-1) + if 6 ≤ b then (d-b)*11 else 0)

def allContact (d b t m : Nat) : Int :=
  Int.ofNat (allCost d b m) - strongContactFloor d b - clipCost b t

def highContact (d b t : Nat) : Int :=
  Int.ofNat (highCost d b t) - Int.ofNat (if 6 ≤ b then strongContactFloor d b else 0) -
    clipCost b t

def topScore (p : Table) (a : Top) (d b k t m y : Nat) : Int :=
  let h := d-b
  a.deletion * deletionTerm 67 d h k (tailBound h k) y p.j (p.price (66-d+k)) +
    a.charge * allContact d b t m + a.high * highContact d b t +
    a.incidence * ((t : Int) - Int.ofNat (if 6 ≤ b then b else 0)) +
    a.balance * ((k : Int) - y)

def pointUpper (d b t : Nat) : Nat := 2 * (4*(b-t)+12*t+11*(d-b))

def topRow (p : Table) (a : Top) (d b k t : Nat) : Bool :=
  if p.supports (66-d+k) = true ∧ strongContactFloor d b ≤ pointUpper d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => (List.range (d-b+1)).all fun y =>
      decide (topScore p a d b k t m y ≤ if 6 ≤ b then a.hi else a.lo)
  else true

def scanTop (p : Table) (a : Top) : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => topRow p a d b k t

def topTotal (a : Top) (H : Nat) : Int :=
  67 * a.lo + H * (a.hi-a.lo) +
    4 * Int.ofNat (H*(H-1)) * ((a.charge : Int) + a.high)

def topValid (p : Table) (a : Top) (K : Nat) : Bool :=
  decide (p.j ≤ 100) && scanTop p a &&
    (List.range (K+1)).all fun H => decide (topTotal a H < 0)

theorem top_local {p : Table} {a : Top} {d b k t m w y : Nat}
    (scan : scanTop p a = true) (hd : d ≤ 13) (hb : b ≤ d) (hk : k ≤ d-b)
    (ht : t ≤ b) (hy : y ≤ d-b)
    (hq : p.supports (66-d+k) = true) (prof : linkProfile (d-b) k = some (m,w))
    (legal : strongContactFloor d b ≤ pointUpper d b t) :
    topScore p a d b k t m y ≤ if 6 ≤ b then a.hi else a.lo := by
  have get {z : Nat} {f : Nat → Bool} {i : Nat} (h : (List.range (z+1)).all f = true)
      (hi : i ≤ z) : f i = true :=
    List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h := get (get (get (get scan hd) hb) hk) ht
  simp only [topRow,if_pos (And.intro hq legal),prof] at h
  exact of_decide_eq_true (get h hy)

theorem top_global {p : Table} {a : Top} {K H : Nat}
    (ok : topValid p a K = true) (hc : H ≤ K) : topTotal a H < 0 :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 H
    (List.mem_range.mpr (Nat.lt_succ_of_le hc)))

end Erdos151.Order67.G11
