import Order67TriangleFreeAtlasEightLevel5
import Order67RootedCutLargeIndependent

/-! Selected-row finite checks for 26-edge order-eighteen exteriors. -/
namespace Erdos151.Order67

/-- A local exclusion records its exterior, root-link index, widths, selected
rows, and whether it uses the independent three/four-row leaf test. -/
structure EighteenEdge49Far26Case where
  far : Array Nat
  nearIndex : Nat
  widths : List Nat
  selected : List Nat
  large : Bool

def eighteenEdge49Far26Options (tables : RootedCutPackedTables) (far : Array Nat) : Array (List Nat) :=
  rootedCutPackedOptions tables (rootedCutMaskOptions 12)

def eighteenEdge49Far26CaseCheck (data : EighteenEdge49Far26Case) : Bool :=
  let near := atlasLevel5Rows[data.nearIndex]?.getD #[]
  let tables := rootedCutPackedTables 12 data.far
  let options := eighteenEdge49Far26Options tables data.far
  let accept := if data.large then rootedCutLargeIndependentCheck 5 12 near data.far else fun _ => true
  decide data.selected.Nodup && data.selected.all (fun i => decide (i < 5)) &&
  (if data.large then decide (data.selected.length = 5) else true) &&
  !residualRootSelectedRowsSearch options data.widths data.selected
    (rootedCutPackedPair near tables) accept

theorem eighteen_edge49_far26_case_check_sound {data : EighteenEdge49Far26Case}
    (h : eighteenEdge49Far26CaseCheck data = true) :
    data.selected.Nodup ∧ (∀ i ∈ data.selected, i < 5) ∧
    (data.large = true → data.selected.length = 5) ∧
    residualRootSelectedRowsSearch
      (eighteenEdge49Far26Options (rootedCutPackedTables 12 data.far) data.far)
      data.widths data.selected
      (rootedCutPackedPair (atlasLevel5Rows[data.nearIndex]?.getD #[]) (rootedCutPackedTables 12 data.far))
      (if data.large then rootedCutLargeIndependentCheck 5 12
        (atlasLevel5Rows[data.nearIndex]?.getD #[]) data.far else fun _ => true) = false := by
  simp only [eighteenEdge49Far26CaseCheck, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  refine ⟨h.1.1.1, ?_, ?_, h.2⟩
  · intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp h.1.1.2 i hi)
  · intro hl
    simpa [hl] using h.1.2

end Erdos151.Order67
