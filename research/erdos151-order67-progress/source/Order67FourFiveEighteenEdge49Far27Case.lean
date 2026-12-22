import Order67RootedCutPairSearch

/-! Numeric selected-row checks for the three width profiles of the five-cycle. -/

namespace Erdos151.Order67

def eighteenEdge49Far27Widths : List (List Nat) := [[4, 2, 2, 2, 2], [3, 3, 2, 2, 2], [3, 2, 3, 2, 2]]

structure EighteenEdge49Far27Case where
  rows : Array Nat
  selected : Array (List Nat)

def eighteenEdge49Far27CaseCheck (data : EighteenEdge49Far27Case) : Bool :=
  let tables := rootedCutPackedTables 12 data.rows
  let options := rootedCutPackedOptions tables (rootedCutMaskOptions 12)
  let pairOK := rootedCutPackedPair #[18, 5, 10, 20, 9] tables
  (List.range 3).all fun k =>
    let widths := eighteenEdge49Far27Widths[k]?.getD []
    let selected := data.selected[k]?.getD []
    decide selected.Nodup && (selected.all fun i => decide (i < 5)) &&
      !residualRootSelectedRowsSearch options widths selected pairOK (fun _ => true)

theorem eighteen_edge49_far27_case_check_sound {data : EighteenEdge49Far27Case}
    (hCheck : eighteenEdge49Far27CaseCheck data = true) :
    ∀ widths ∈ eighteenEdge49Far27Widths, ∃ selected : List Nat,
      selected.Nodup ∧ (∀ i ∈ selected, i < 5) ∧
        rootedCutPairSearch 12 #[18, 5, 10, 20, 9] data.rows widths selected (fun _ => true) = false := by
  intro widths hw
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
  have hk3 : k < 3 := by
    have hklen := (List.getElem?_eq_some_iff.mp hk).1
    simpa [eighteenEdge49Far27Widths] using hklen
  have hOne := List.all_eq_true.mp hCheck k (List.mem_range.mpr hk3)
  let selected := data.selected[k]?.getD []
  change (decide selected.Nodup && (selected.all fun i => decide (i < 5)) &&
    !rootedCutPairSearch 12 #[18, 5, 10, 20, 9] data.rows
      (eighteenEdge49Far27Widths[k]?.getD []) selected (fun _ => true)) = true at hOne
  simp only [hk, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hOne
  exact ⟨selected, hOne.1.1, fun i hi => of_decide_eq_true (List.all_eq_true.mp hOne.1.2 i hi), hOne.2⟩

end Erdos151.Order67
