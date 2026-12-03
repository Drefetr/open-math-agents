import Lean.Elab.Tactic.Omega

/-! Centered width-seven terminal budgets at six eight-spoke marks. -/

namespace Erdos151.Order67

/-- With at least three isolated marks, a full-width terminal from a
$(10,7)$ high has incompatible raw grade and marked packing bounds. -/
theorem ten_seven_spoke_terminal_impossible_at_six_marks
    {isolates leaves chosenIsolates chosenLeaves : Nat}
    (hMarks : isolates + leaves = 6) (hIsolates : 3 ≤ isolates)
    (hChosenIsolates : chosenIsolates ≤ isolates) (hChosenLeaves : chosenLeaves ≤ leaves)
    (hRaw : 2 * chosenIsolates + chosenLeaves ≤ 5)
    (hBudget : 7 - chosenIsolates - chosenLeaves +
      2 * (isolates - chosenIsolates) + (leaves - chosenLeaves) ≤ 6) :
    False := by
  omega

/-- A leaf terminal at six marks with at least three isolated marks
requires a chosen $(10,7)$ high. Absent that type, each grade-ten choice
costs an additional deficit unit beyond the one charged to every nonmark. -/
theorem leaf_terminal_requires_ten_seven_spoke_at_six_marks
    {isolates leaves chosenIsolates chosenLeaves tens : Nat}
    (hMarks : isolates + leaves = 6) (hIsolates : 3 ≤ isolates)
    (hChosenIsolates : chosenIsolates ≤ isolates) (hChosenLeaves : chosenLeaves + 1 ≤ leaves)
    (hRaw : chosenIsolates ≤ tens) (hTens : tens ≤ 7 - chosenIsolates - chosenLeaves)
    (hBudget : 7 - chosenIsolates - chosenLeaves + tens +
      2 * (isolates - chosenIsolates) + (leaves - 1 - chosenLeaves) ≤ 6) :
    False := by
  omega

/-- At two isolates a $(10,7)$ terminal selects one isolate and three leaves. -/
theorem ten_seven_spoke_terminal_rank_at_two_isolates {isolates leaves : Nat}
    (hIsolates : isolates ≤ 2) (hLeaves : leaves ≤ 4)
    (hRaw : 2 * isolates + leaves ≤ 5)
    (hBudget : 7 - isolates - leaves +
      2 * (2 - isolates) + (4 - leaves) ≤ 6) :
    isolates = 1 ∧ leaves = 3 := by
  omega

/-- With seven $(10,7)$ highs and one other nonmark, the degree and shortage
counts force one leaf attachment to the seven and three to the nonmark. -/
theorem leaf_attachments_at_seven_ten_seven_spoke
    {tenAttachments otherAttachments tenEdges leafPairs : Nat}
    (hTenDegree : tenAttachments + 2 * tenEdges = 21)
    (hLeafDegree : tenAttachments + otherAttachments + 2 * leafPairs = 4)
    (hOther : 2 ≤ otherAttachments) :
    tenAttachments = 1 ∧ otherAttachments = 3 ∧ leafPairs = 0 := by
  omega

end Erdos151.Order67
