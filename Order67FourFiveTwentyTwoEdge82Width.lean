import Order67FourFiveWidth22D7Block0
import Order67FourFiveWidth22D7Block16
import Order67FourFiveWidth22D7Block32
import Order67FourFiveWidth22D7Block48
import Order67FourFiveWidth22D7Block64
import Order67FourFiveWidth22D7Block80
import Order67FourFiveWidth22D7Block96

/-! The degree-seven width check at 82 edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private abbrev twentyTwoDegreeSevenObstructions :=
  widthObstructions22_7_0 ++ widthObstructions22_7_16 ++ widthObstructions22_7_32 ++
    widthObstructions22_7_48 ++ widthObstructions22_7_64 ++ widthObstructions22_7_80 ++ widthObstructions22_7_96

private def twentyTwoEdge82Allowed (i : Nat) : Bool :=
  i == 57 || i == 70 || i == 71 || i == 88 || i == 103

private theorem twenty_two_edge82_seven_checks : ∀ i : Fin 107,
    let neighbors := atlasLevel7Rows[i.val]?.getD #[]
    (if twentyTwoEdge82Allowed i.val then
      decide ((atlasGraphOfRows (n := 7) neighbors).edgeFinset.card ≤ 9)
    else fourFiveWidthObstructionCheck 14 7 (fourFiveRootWidthBudget 7 41 82 neighbors) neighbors
      (twentyTwoDegreeSevenObstructions[i.val]?.getD (.independent ∅))) = true := by
  decide +kernel

theorem twenty_two_edge82_degree_seven_width (i : Fin 107) :
    let neighbors := atlasLevel7Rows[i.val]?.getD #[]
    (atlasGraphOfRows (n := 7) neighbors).edgeFinset.card ≤ 9 ∨
      ∃ o, fourFiveWidthObstructionCheck 14 7 (fourFiveRootWidthBudget 7 41 82 neighbors) neighbors o = true := by
  have h := twenty_two_edge82_seven_checks i
  dsimp only at h ⊢
  split at h
  · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr ⟨_, h⟩

end Erdos151.Order67
