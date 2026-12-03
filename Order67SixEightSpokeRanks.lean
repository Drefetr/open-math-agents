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

end Erdos151.Order67
