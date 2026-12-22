import order67_lean.certificates.H38
import order67_lean.certificates.Blocks
import Columnspure14
import Columnspure6
import Columnspure2
import Columnsmixed22
import Columnspure30

/-! Optional consumer of the generated, kernel-checked column tables. -/
namespace Erdos151.Order67.Certificates.H38

def blocks : (s : Step) → List (Block s.card)
  | .first => pure14Blocks
  | .second => pure6Blocks
  | .third => pure2Blocks
  | .mixed => mixed22Blocks
  | .top => pure30Blocks

def enumerated (s : Step) : Nat → Prop := Listed (blocks s)

theorem columns_checked (s : Step) (c : Nat) (h : enumerated s c) :
    s.card.good c = true :=
  listed_good (blocks s) c h

theorem column_count (s : Step) :
    sumBy (fun r => (r.size : Int)) (blocks s) = (s.card.count : Int) := by
  cases s with
  | first => exact pure14Count
  | second => exact pure6Count
  | third => exact pure2Count
  | mixed => exact mixed22Count
  | top => exact pure30Count

set_option maxRecDepth 4096 in
theorem witness_listed (s : Step) : enumerated s s.card.witness := by
  cases s with
  | first =>
    have h : 320 < pure14Blocks.length := by decide +kernel
    exact ⟨pure14Blocks[320], List.getElem_mem h, by decide +kernel +revert⟩
  | second =>
    have h : 320 < pure6Blocks.length := by decide +kernel
    exact ⟨pure6Blocks[320], List.getElem_mem h, by decide +kernel +revert⟩
  | third =>
    have h : 319 < pure2Blocks.length := by decide +kernel
    exact ⟨pure2Blocks[319], List.getElem_mem h, by decide +kernel +revert⟩
  | mixed =>
    have h : 404 < mixed22Blocks.length := by decide +kernel
    exact ⟨mixed22Blocks[404], List.getElem_mem h, by decide +kernel +revert⟩
  | top =>
    have h : 0 < pure30Blocks.length := by decide +kernel
    exact ⟨pure30Blocks[0], List.getElem_mem h, by decide +kernel +revert⟩

theorem minimum (s : Step) :
    (∀ c, enumerated s c → s.card.low ≤ s.card.score c) ∧
    ∃ c, enumerated s c ∧ s.card.score c = s.card.low := by
  constructor
  · intro c hc
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (columns_checked s c hc)).2
  · exact ⟨_, witness_listed s, of_decide_eq_true (Bool.and_eq_true_iff.mp s.valid).2⟩

/-- No hypothesis about the price, its signs, the column minimum or the rounding. -/
theorem mixed_table_bound {b : Int}
    (h : Realizes mixed22 mixedPoint b (enumerated .mixed)) : b ≤ -37621 :=
  mixed_bound (columns_checked .mixed) h

/-- No nonnegative bare count realizes the required systems on the given tables. -/
theorem table_exclusion {p : Point} (hp : p ∈ points) {b : Int}
    (h : Supports enumerated p b) : False :=
  exclude_points columns_checked hp h

/-- The quantifier over eligible inputs is discharged only by a separate bridge. -/
theorem exclude_with_tables {G : Type} {eligible : G → Prop}
    (bridge : ∀ g, eligible g → ∃ p ∈ points, ∃ b, Supports enumerated p b) :
    ∀ g, ¬ eligible g :=
  exclude_of_bridge columns_checked bridge

end Erdos151.Order67.Certificates.H38
