import Order67G11Check
import Order67G11TriangleLiftData

/-! The weighted row checker with the improved comparison floors. -/
namespace Erdos151.Order67.G11

def checkColourAt (entry : Option Nat) (H D s n j : Nat) (goal : Option Nat) : Bool :=
  match entry with
  | none => true
  | some t =>
    let B := budget H D s n
    decide (n*s/2+B < 2*t) ||
      match goal with
      | none => false
      | some r => decide ((r : Int) ≤ 100*(t : Int)+(100-2*(j : Int))*Int.ofNat (t-B))

def lifted_checkColour (H D s n j : Nat) (goal : Option Nat) : Bool :=
  checkColourAt (liftedTriangleRow s)[n]? H D s n j goal

def lifted_checkRow (p : Table) (a : Dual) (H D s n j : Nat) (goal : Option Nat) : Bool :=
  lifted_checkColour H D s n j goal &&
    (decide (s ≤ 8) || (checkTotal a H n goal && scanDual p a D s n j))

def lifted_checkTable (p T : Table) (H D s : Nat) (duals : List Dual) : Bool :=
  decide (p.j ≤ 100 ∧ T.j ≤ 50 ∧ s ≤ 13 ∧ 0 < T.values.length) &&
    (List.range (T.values.length + (if T.closed then 1 else 0))).all fun i =>
      lifted_checkRow p (duals[i]?.getD default) H D s (T.first+i) T.j T.values[i]?

theorem lifted_row_of_check {p T : Table} {H D s : Nat} {duals : List Dual}
    (ok : lifted_checkTable p T H D s duals = true)
    (i : Nat) (hi : i < T.values.length + (if T.closed then 1 else 0)) :
    ∃ a, lifted_checkRow p a H D s (T.first+i) T.j T.values[i]? = true :=
  ⟨_,List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr hi)⟩

end Erdos151.Order67.G11
