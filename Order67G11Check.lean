import Order67Generalisation12CompactCheck
import Order67G11TriangleValues

/-! An integer verifier for one weighted column at each safe cap.
Every score uses one maximum independent set in each saturated link.
The received incidence count appears linearly, so two endpoints suffice. -/

namespace Erdos151.Order67.Generalisation12.Luna

/-- Twice the local contribution in the weighted deletion sum. -/
def deletionTerm (n d h k w y u : Nat) (floor : Int) : Int :=
  ((n : Int) - 2*d + 2*y) * (100*(d : Int) - u*(h : Int)) -
    2*floor + 2*(100-(u : Int))*((w : Int)-k)

end Erdos151.Order67.Generalisation12.Luna

namespace Erdos151.Order67.G11
open G12 Generalisation12.Luna

/-- Consecutive floors for P_j = 100e − jM. A closed table also proves
impossibility at the next order. For an open table we can retain its last
floor at all larger orders by restriction. -/
structure Table where
  j : Nat
  first : Nat
  values : List Nat
  closed : Bool

def Table.stop (T : Table) : Nat := T.first + T.values.length
def Table.supports (T : Table) (n : Nat) : Bool := !T.closed || decide (n < T.stop)
def Table.price (T : Table) (n : Nat) : Int :=
  let q := min n (T.stop - 1)
  if q < T.first then 0 else ((T.values[q - T.first]?).getD 0 : Nat)

structure Dual where
  scale : Nat
  base : Int
  high : Nat
  core : Nat
  charge : Nat
  balance : Int
  deletion : Nat
  deriving Inhabited

def contactStage (s n : Nat) : Stage := { firstStage with s, n }

def chargeBound (s n d b m : Nat) : Int :=
  let h := d-b
  2 * (Int.ofNat ((d-1)*b + (h*(h-1)/2 - m))) - contactFloor (contactStage s n) d b

def tailBound (h k : Nat) : Nat :=
  (k*(h-k) - k*((h-2)/k+1))/2

def score (p : Table) (a : Dual) (s n d b k m y : Nat) : Int :=
  let h := d-b
  a.base - (if 6 ≤ b then (a.high : Int) else 0) +
    (if 8 ≤ h then (a.core : Int) else 0) +
    a.charge * chargeBound s n d b m + a.balance * ((k : Int)-y) +
    a.deletion * deletionTerm n d h k (tailBound h k) y p.j (p.price (n-1-d+k))

def rhs (a : Dual) (j d b : Nat) : Int :=
  a.scale * (100 * (d : Int) - j * (Int.ofNat (d-b)))

def checkAt (p : Table) (a : Dual) (s n j d b k : Nat) : Bool :=
  if p.supports (n-1-d+k) then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) =>
      decide (score p a s n d b k m 0 ≤ rhs a j d b ∧
        score p a s n d b k m (d-b) ≤ rhs a j d b)
  else true

def scanDual (p : Table) (a : Dual) (D s n j : Nat) : Bool :=
  (List.range (s+1)).all fun d =>
    (List.range (min d D+1)).all fun b =>
      (List.range (d-b+1)).all fun k => checkAt p a s n j d b k

def total (a : Dual) (H n : Nat) : Int :=
  n * a.base - (H : Int) * a.high + 15 * (a.core : Int)

/-- A zero scale can eliminate the noncolourable branch of a finite row,
as well as supply the terminal contradiction. -/
def checkTotal (a : Dual) (H n : Nat) (goal : Option Nat) : Bool :=
  match goal with
  | none => decide (a.scale = 0 ∧ 0 < total a H n)
  | some r => decide (2 * (a.scale : Int) * ((r : Int)-1) < total a H n)

def budget (H D s n : Nat) : Nat := (5*n + (min s D-5)*min n H)/2

def checkColour (H D s n j : Nat) (goal : Option Nat) : Bool :=
  match (triangleRow s)[n]? with
  | none => true
  | some t =>
    let B := budget H D s n
    decide (n*s/2+B < 2*t) ||
      match goal with
      | none => false
      | some r => decide ((r : Int) ≤ 100*(t : Int)+(100-2*(j : Int))*Int.ofNat (t-B))

def checkRow (p : Table) (a : Dual) (H D s n j : Nat) (goal : Option Nat) : Bool :=
  checkColour H D s n j goal &&
    (decide (s ≤ 8) || (checkTotal a H n goal && scanDual p a D s n j))

def checkTable (p T : Table) (H D s : Nat) (duals : List Dual) : Bool :=
  decide (p.j ≤ 100 ∧ T.j ≤ 50 ∧ s ≤ 13 ∧ 0 < T.values.length) &&
    (List.range (T.values.length + (if T.closed then 1 else 0))).all fun i =>
      checkRow p (duals[i]?.getD default) H D s (T.first+i) T.j T.values[i]?

theorem endpoints {p : Table} {a : Dual} {D s n j d b k m w : Nat}
    (scan : scanDual p a D s n j = true)
    (hd : d ≤ s) (hb : b ≤ d) (hD : b ≤ D) (hk : k ≤ d-b)
    (profile : linkProfile (d-b) k = some (m,w)) (hq : p.supports (n-1-d+k) = true) :
    score p a s n d b k m 0 ≤ rhs a j d b ∧
    score p a s n d b k m (d-b) ≤ rhs a j d b := by
  have get {z : Nat} {f : Nat → Bool} {i : Nat} (h : (List.range (z+1)).all f = true)
      (hi : i ≤ z) : f i = true :=
    List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h := get (get (get scan hd) (Nat.le_min.mpr ⟨hb,hD⟩)) hk
  simpa only [checkAt,hq,if_true,profile,decide_eq_true_eq] using h

theorem row_of_check {p T : Table} {H D s : Nat} {duals : List Dual}
    (ok : checkTable p T H D s duals = true)
    (i : Nat) (hi : i < T.values.length + (if T.closed then 1 else 0)) :
    ∃ a, checkRow p a H D s (T.first+i) T.j T.values[i]? = true :=
  ⟨_,List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr hi)⟩

end Erdos151.Order67.G11
