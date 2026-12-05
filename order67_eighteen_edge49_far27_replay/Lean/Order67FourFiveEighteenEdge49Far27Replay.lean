import Order67FourFiveEighteenEdge49Far27Replay000
import Order67FourFiveEighteenEdge49Far27Replay012
import Order67FourFiveEighteenEdge49Far27Replay024
import Order67FourFiveEighteenEdge49Far27Replay036
import Order67FourFiveEighteenEdge49Far27Replay048
import Order67FourFiveEighteenEdge49Far27Replay060
import Order67FourFiveEighteenEdge49Far27Replay072
import Order67FourFiveEighteenEdge49Far27Replay084
import Order67FourFiveEighteenEdge49Far27Replay096
import Order67FourFiveEighteenEdge49Far27Replay108
import Order67FourFiveEighteenEdge49Far27Replay120
import Order67FourFiveEighteenEdge49Far27Replay132
import Order67FourFiveEighteenEdge49Far27Replay144
import Order67FourFiveEighteenEdge49Far27Replay156
import Order67FourFiveEighteenEdge49Far27Replay168

/-! Checked crossing exits for all listed 27-edge exteriors. -/
namespace Erdos151.Order67

set_option maxRecDepth 20000 in
def eighteenEdge49Far27Cases : List EighteenEdge49Far27Case :=
  eighteenEdge49Far27Group000 ++
  eighteenEdge49Far27Group012 ++
  eighteenEdge49Far27Group024 ++
  eighteenEdge49Far27Group036 ++
  eighteenEdge49Far27Group048 ++
  eighteenEdge49Far27Group060 ++
  eighteenEdge49Far27Group072 ++
  eighteenEdge49Far27Group084 ++
  eighteenEdge49Far27Group096 ++
  eighteenEdge49Far27Group108 ++
  eighteenEdge49Far27Group120 ++
  eighteenEdge49Far27Group132 ++
  eighteenEdge49Far27Group144 ++
  eighteenEdge49Far27Group156 ++
  eighteenEdge49Far27Group168

def eighteenEdge49Far27Labels : List (Array Nat) := eighteenEdge49Far27Cases.map (·.rows)

set_option maxRecDepth 20000 in
theorem eighteen_edge49_far27_label_count : eighteenEdge49Far27Labels.length = 177 := rfl

theorem eighteen_edge49_far27_cases_checked :
    eighteenEdge49Far27Cases.all eighteenEdge49Far27CaseCheck = true := by
  simp only [eighteenEdge49Far27Cases, List.all_append, Bool.true_and,
    eighteenEdge49Far27Group000_checked,
    eighteenEdge49Far27Group012_checked,
    eighteenEdge49Far27Group024_checked,
    eighteenEdge49Far27Group036_checked,
    eighteenEdge49Far27Group048_checked,
    eighteenEdge49Far27Group060_checked,
    eighteenEdge49Far27Group072_checked,
    eighteenEdge49Far27Group084_checked,
    eighteenEdge49Far27Group096_checked,
    eighteenEdge49Far27Group108_checked,
    eighteenEdge49Far27Group120_checked,
    eighteenEdge49Far27Group132_checked,
    eighteenEdge49Far27Group144_checked,
    eighteenEdge49Far27Group156_checked,
    eighteenEdge49Far27Group168_checked]

theorem eighteen_edge49_far27_label_has_check {far : Array Nat} (h : far ∈ eighteenEdge49Far27Labels) :
    ∃ data : EighteenEdge49Far27Case, data.rows = far ∧ eighteenEdge49Far27CaseCheck data = true := by
  obtain ⟨data, hd, he⟩ := List.mem_map.mp h
  exact ⟨data, he, List.all_eq_true.mp eighteen_edge49_far27_cases_checked data hd⟩

end Erdos151.Order67
