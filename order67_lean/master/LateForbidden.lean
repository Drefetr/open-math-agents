import order67_lean.pathrank.Numbering

/-! At a nine, every opposite eight avoids the four forbidden labels.
The test uses the heavy mask before any requirement on forcing paths. -/
namespace Erdos151.Order67.Master.Joint
open Reduction Exterior41 PathRank

def denied (p j : Nat) := (p = 3 ∧ j = 0) ∨ (p = 4 ∧ j ≤ 2)

def test9 (g : Group) : Bool :=
  g.rows.length != 9 || g.masks.all fun m =>
    (List.finRange g.rows.length).all fun i =>
      let a := g.rows.get i
      let p := bits g.rows.length a
      let j := bits g.rows.length (a &&& m)
      m.testBit i.val || decide (¬ ((p = 3 ∧ j = 0) ∨ (p = 4 ∧ j ≤ 2)))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem checks9 : book.all test9 = true := by decide +kernel

end Erdos151.Order67.Master.Joint
