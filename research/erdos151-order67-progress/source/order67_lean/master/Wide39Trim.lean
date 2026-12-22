import order67_lean.master.Wide39Bill

/-! At 39 highs every low supports a witness, hence has at least
eight incident marks. Omit unrealizable low rows before checking. -/
namespace Erdos151.Order67.Master.Wide39
open Five36 (Prices Row)
open Five36.Sloped (Cell)
open Wide36 (tilt)
open Wide37 (pairOk)

def activeTags : List (Nat × Nat × Nat) :=
  Wide36.tags.filter fun i => decide (6 ≤ i.1 ∨ i.1 + 8 ≤ i.2.2)

def activeOk (ia m : Nat) (z : Int) (cap : Nat) (b : Nat → Int → Nat)
    (P : Prices) (k l u : Int) (cells : List Cell) : Bool :=
  decide (0 < pos m z P k l ∧ 0 < pos m z P k u) &&
  (cells.map (fun s => s.base.tag) == activeTags) &&
  cells.all (checkOne ia m z cap b (tilt P k l) l) &&
  cells.all (checkOne ia m z cap b (tilt P k u) u)

def ActiveBand (m : Nat) (z : Int) (cap : Nat) (l u : Int) : Prop :=
  ∃ (P : Prices) (b : Nat → Int → Nat) (k : Int) (cells : List Cell),
    activeOk 0 m z cap b P k l u cells = true ∧ pairOk b cells cells = true

end Erdos151.Order67.Master.Wide39
