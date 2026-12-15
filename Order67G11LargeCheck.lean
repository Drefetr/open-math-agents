import Order67G11LiftRowsCheck

/-! Weighted row checks with a parameter for the minimum core order. -/
namespace Erdos151.Order67.G11

def largeTotal (m : Nat) (a : Dual) (H n : Nat) : Int :=
  n * a.base - (H : Int) * a.high + (m : Int) * (a.core : Int)

/-- A zero scale can eliminate the noncolourable branch of a finite row,
as well as supply the terminal contradiction. -/
def large_checkTotal (m : Nat) (a : Dual) (H n : Nat) (goal : Option Nat) : Bool :=
  match goal with
  | none => decide (a.scale = 0 ∧ 0 < largeTotal m a H n)
  | some r => decide (2 * (a.scale : Int) * ((r : Int)-1) < largeTotal m a H n)

def large_checkRow (m : Nat) (p : Table) (a : Dual) (H D s n j : Nat) (goal : Option Nat) : Bool :=
  lifted_checkColour H D s n j goal &&
    (decide (s ≤ 8) || (large_checkTotal m a H n goal && scanDual p a D s n j))

def large_checkTable (m : Nat) (p T : Table) (H D s : Nat) (duals : List Dual) : Bool :=
  decide (p.j ≤ 100 ∧ T.j ≤ 50 ∧ s ≤ 13 ∧ 0 < T.values.length) &&
    (List.range (T.values.length + (if T.closed then 1 else 0))).all fun i =>
      large_checkRow m p (duals[i]?.getD default) H D s (T.first+i) T.j T.values[i]?

theorem large_row_of_check {p T : Table} {m H D s : Nat} {duals : List Dual}
    (ok : large_checkTable m p T H D s duals = true)
    (i : Nat) (hi : i < T.values.length + (if T.closed then 1 else 0)) :
    ∃ a, large_checkRow m p a H D s (T.first+i) T.j T.values[i]? = true :=
  ⟨_,List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr hi)⟩

end Erdos151.Order67.G11
