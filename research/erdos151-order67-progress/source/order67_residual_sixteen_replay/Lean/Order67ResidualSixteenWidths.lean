import Order67ResidualRootWidths

/-! Enumerate the two possible crossing widths at each neighbor of a degree-seven root. -/

namespace Erdos151.Order67

private def boundedRowWidths (d : Nat) (neighbors : Array Nat) (i : Nat) : List Nat :=
  [d - 1 - residualRootNeighborDegree d neighbors i, d - residualRootNeighborDegree d neighbors i]

private def boundedWidthLists (d : Nat) (neighbors : Array Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | i :: rest => (boundedRowWidths d neighbors i).flatMap fun w => (boundedWidthLists d neighbors rest).map (w :: ·)

private theorem boundedWidthLists_contains {d : Nat} {neighbors : Array Nat} (width : Nat → Nat)
    (indices : List Nat) (h : ∀ i ∈ indices, width i ∈ boundedRowWidths d neighbors i) :
    indices.map width ∈ boundedWidthLists d neighbors indices := by
  induction indices with
  | nil => simp [boundedWidthLists]
  | cons i rest ih =>
    rw [List.map_cons, boundedWidthLists]
    exact List.mem_flatMap.mpr ⟨width i, h i (by simp),
      List.mem_map.mpr ⟨rest.map width, ih (fun j hj => h j (by simp [hj])), rfl⟩⟩

/-- The ordinary pair-width and budget screens after imposing both degree bounds. -/
def residualRootBoundedWidthCandidates (s d : Nat) (neighbors : Array Nat) (budget : Nat) : List (List Nat) :=
  (boundedWidthLists d neighbors (List.range d)).filter fun widths =>
    decide (widths.sum ≤ budget) && (residualRootPairs d).all fun (i, j) =>
      residualRootAdj neighbors i j || decide (s ≤ widths[i]?.getD 0 + widths[j]?.getD 0 + 3)

theorem residual_root_model_bounded_widths_mem {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} (model : ResidualRootCutModel s d outside neighbors budget masks)
    (pairWidth : ResidualRootPairWidthBound s d neighbors masks)
    (hUpper : ∀ i < d, residualRootMaskCard s (masks i) ≤ d - residualRootNeighborDegree d neighbors i) :
    (List.range d).map (fun i => residualRootMaskCard s (masks i)) ∈ residualRootBoundedWidthCandidates s d neighbors budget := by
  let width := fun i => residualRootMaskCard s (masks i)
  apply List.mem_filter.mpr
  constructor
  · apply boundedWidthLists_contains
    intro i hi
    have hLo := model.min_width i (List.mem_range.mp hi)
    have hHi := hUpper i (List.mem_range.mp hi)
    change d - 1 - residualRootNeighborDegree d neighbors i ≤ width i at hLo
    change width i ≤ d - residualRootNeighborDegree d neighbors i at hHi
    change width i ∈ boundedRowWidths d neighbors i
    simp only [boundedRowWidths, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨model.budgetOK, List.all_eq_true.mpr ?_⟩
    intro (i, j) hp
    have h : i < d ∧ j < d ∧ i < j := by
      simpa [residualRootPairs, List.mem_flatMap, List.mem_filterMap] using hp
    change (residualRootAdj neighbors i j || decide
      (s ≤ ((List.range d).map width)[i]?.getD 0 + ((List.range d).map width)[j]?.getD 0 + 3)) = true
    simp only [List.getElem?_map, List.getElem?_range h.1, List.getElem?_range h.2.1, Option.map_some, Option.getD_some]
    cases he : residualRootAdj neighbors i j
    · simpa only [Bool.false_or, decide_eq_true_eq] using pairWidth i j h.1 h.2.1 (Nat.ne_of_lt h.2.2) he
    · simp

/-- A bounded mask meeting every column is the all-ones mask. -/
theorem residual_root_full_mask_of_all_bits {s mask : Nat} (hBound : mask < 2 ^ s)
    (hBits : ∀ j < s, mask.testBit j = true) : mask = 2 ^ s - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hj : j < s
  · simp only [hBits j hj, decide_eq_true hj]
  · rw [decide_eq_false hj]
    exact Nat.testBit_eq_false_of_lt (hBound.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

end Erdos151.Order67
