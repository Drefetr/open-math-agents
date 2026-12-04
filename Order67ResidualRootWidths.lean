import Order67ResidualRootCut
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Enumerate only the cross-row widths permitted by the total edge budget,
the minimum degrees, and the necessary lower bound at any nonadjacent pair. -/
namespace Erdos151.Order67

/-- Root edges and both induced edge sets are charged before the crossing budget. -/
def residualRootEdgeBudget (s d : Nat) (outside neighbors : Array Nat) (limit : Nat) : Nat :=
  limit - (d + (atlasGraphOfRows (n := s) outside)ᶜ.edgeFinset.card +
    (atlasGraphOfRows (n := d) neighbors).edgeFinset.card)

private def widthSuffixes (s d : Nat) (neighbors : Array Nat) :
    Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | count + 1, start, budget =>
      let reserve := ((List.range' (start + 1) count).map fun i =>
        d - 1 - residualRootNeighborDegree d neighbors i).sum
      ((List.range (min s (budget - reserve) + 1)).filter fun w =>
        decide (d - 1 - residualRootNeighborDegree d neighbors start ≤ w)).flatMap fun w =>
          (widthSuffixes s d neighbors count (start + 1) (budget - w)).map (w :: ·)

private theorem width_suffix_mem {s d : Nat} {neighbors : Array Nat} (width : Nat → Nat)
    (hLow : ∀ i < d, d - 1 - residualRootNeighborDegree d neighbors i ≤ width i)
    (hUp : ∀ i < d, width i ≤ s) (count start budget : Nat) (hLast : start + count ≤ d)
    (hBudget : ((List.range' start count).map width).sum ≤ budget) :
    (List.range' start count).map width ∈ widthSuffixes s d neighbors count start budget := by
  induction count generalizing start budget with
  | zero => simp [widthSuffixes]
  | succ count ih =>
      have hi : start < d := by omega
      rw [List.range'_succ, List.map_cons, List.sum_cons] at hBudget
      rw [List.range'_succ, List.map_cons, widthSuffixes]
      apply List.mem_flatMap.mpr
      refine ⟨width start, ?_, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
      · apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr ?_, decide_eq_true (hLow start hi)⟩
        have h := hUp start hi
        have hReserve := List.sum_le_sum (l := List.range' (start + 1) count)
          (f := fun i => d - 1 - residualRootNeighborDegree d neighbors i) (g := width) (by
            intro i hi
            obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi
            exact hLow i (by omega))
        simp only [Nat.lt_succ_iff, le_min_iff]
        omega
      · exact ih (start + 1) (budget - width start) (by omega) (by omega)

private def widthPairOK (s d : Nat) (neighbors : Array Nat) (widths : List Nat) : Bool :=
  (residualRootPairs d).all fun (i, j) =>
    residualRootAdj neighbors i j ||
      decide (s ≤ widths[i]?.getD 0 + widths[j]?.getD 0 + 3)

def residualRootWidthCandidates (s d : Nat) (neighbors : Array Nat) (budget : Nat) : List (List Nat) :=
  (widthSuffixes s d neighbors d 0 budget).filter (widthPairOK s d neighbors)

def ResidualRootPairWidthBound (s d : Nat) (neighbors : Array Nat) (masks : Nat → Nat) : Prop :=
  ∀ i j, i < d → j < d → i ≠ j → residualRootAdj neighbors i j = false →
    s ≤ residualRootMaskCard s (masks i) + residualRootMaskCard s (masks j) + 3

private theorem mapped_width_at {d : Nat} (widths : Nat → Nat) {i : Nat} (hi : i < d) :
    (((List.range d).map widths)[i]?.getD 0) = widths i := by
  simp [List.getElem?_range hi]

theorem residual_root_model_widths_mem {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} (model : ResidualRootCutModel s d outside neighbors budget masks)
    (pairWidth : ResidualRootPairWidthBound s d neighbors masks) :
    (List.range d).map (fun i => residualRootMaskCard s (masks i)) ∈
      residualRootWidthCandidates s d neighbors budget := by
  let width (i : Nat) := residualRootMaskCard s (masks i)
  apply List.mem_filter.mpr
  constructor
  · simpa only [List.range_eq_range'] using
      width_suffix_mem width model.min_width (fun i _ => residual_root_mask_card_le_size s (masks i))
        d 0 budget (by omega) (by simpa only [← List.range_eq_range'] using model.budgetOK)
  · apply List.all_eq_true.mpr
    intro (i, j) hp
    have h : i < d ∧ j < d ∧ i < j := by
      simpa [residualRootPairs, List.mem_flatMap, List.mem_filterMap] using hp
    change (residualRootAdj neighbors i j || decide
      (s ≤ ((List.range d).map width)[i]?.getD 0 + ((List.range d).map width)[j]?.getD 0 + 3)) = true
    rw [mapped_width_at width h.1, mapped_width_at width h.2.1]
    cases he : residualRootAdj neighbors i j
    · simp only [Bool.false_or, decide_eq_true_eq]
      exact pairWidth i j h.1 h.2.1 (Nat.ne_of_lt h.2.2) he
    · simp

theorem residual_root_width_cases_exclude {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} {common touching : Nat} (model : ResidualRootCutModel s d outside neighbors budget masks)
    (pairWidth : ResidualRootPairWidthBound s d neighbors masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (hCuts : ∀ widths ∈ residualRootWidthCandidates s d neighbors budget,
      ∃ selected : List Nat, selected.Nodup ∧ (∀ i ∈ selected, i < d) ∧
        residualRootSizedCutCandidate s d outside neighbors common touching widths selected = false) : False := by
  let width (i : Nat) := residualRootMaskCard s (masks i)
  let widths := (List.range d).map width
  obtain ⟨selected, hDistinct, hIdx, hExcluded⟩ :=
    hCuts widths (residual_root_model_widths_mem model pairWidth)
  have hSearched := residual_root_sized_cut_model_searched model hTables widths selected hDistinct
    (fun i hi => ⟨hIdx i hi, (mapped_width_at width (hIdx i hi)).symm⟩)
  rw [hExcluded] at hSearched
  contradiction

/-- For every feasible width vector, the certificate selects distinct rows
whose pair constraints already have no completion. -/
def residualRootWidthCertificateCheck (s d : Nat) (outside neighbors : Array Nat) (budget : Nat)
    (common touching : Nat) (certificates : List (List Nat × List Nat)) : Bool :=
  (residualRootWidthCandidates s d neighbors budget).all fun widths =>
    certificates.any fun (witness, selected) =>
      decide (widths = witness) &&
        (decide selected.Nodup &&
          (selected.all (fun i => decide (i < d)) &&
            !residualRootSizedCutCandidate s d outside neighbors common touching widths selected))

theorem residual_root_width_certificate_excludes {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} {common touching : Nat} (model : ResidualRootCutModel s d outside neighbors budget masks)
    (pairWidth : ResidualRootPairWidthBound s d neighbors masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (certificates : List (List Nat × List Nat))
    (hChecked : residualRootWidthCertificateCheck s d outside neighbors budget common touching certificates = true) :
    False := by
  apply residual_root_width_cases_exclude model pairWidth hTables
  intro widths hw
  obtain ⟨⟨_, selected⟩, _, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hChecked widths hw)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨selected, h.2.1, fun i hi => of_decide_eq_true (List.all_eq_true.mp h.2.2.1 i hi), ?_⟩
  have hFalse := h.2.2.2
  exact Bool.eq_false_iff.mpr fun hTrue => by simp [hTrue] at hFalse

end Erdos151.Order67
