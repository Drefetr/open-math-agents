import Order67G11CoreExcessCheck

/-! Additional tests on the same eight- and nine-position decision trees.
A bit in H marks a neighbour of degree at least nine. Among the other
vertices a link edge cannot meet two further light vertices in triangles
if every diamond contains a vertex of degree at least nine. -/
namespace Erdos151.Order67.G11Core.Excess
open Nine (atBit put)

variable {m : Nat}

def allowed8 : List Nat :=
  [1109223297410855649822, 1109151239816800944670, 443449409088627425822,
   814613713472350085646, 222012060104430739982, 222011778625159062030, 961901401333488181774]

def sparseAt (A : Fin m → Fin m → Bool) (H : Fin m → Bool) : Bool :=
  (List.finRange m).all fun i => H i || decide (count (fun j => A i j && !(H j)) ≤ 1)

def lightBudget (A : Fin m → Fin m → Bool) : Bool :=
  (List.range (2^m)).all fun s =>
    let H := fun i : Fin m => s.testBit i.val
    !(sparseAt A H) || decide (2 ≤ count H ∧ mass A ≤ 16 + 2*count H)

def studyRow (y : Nat) (A : Fin m → Fin m → Bool) : Bool :=
  if m == 8 then allowed8.contains y && lightBudget A else decide (mass A ≤ 32)

def study (y : Nat) : Tree m → Bool
  | .fork i j a b => study (put y i j) a && study y b
  | .profile => studyRow y (fun i j : Fin m => i != j && atBit y i j)
  | _ => true

end Erdos151.Order67.G11Core.Excess
