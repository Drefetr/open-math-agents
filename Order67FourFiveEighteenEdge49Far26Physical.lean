import Order67FourFiveEighteenEdge49Far26CaseCheck
import Order67FourFiveEighteenEdge49Far26Orbits
import Order67RootedCutLargeIndependentPhysical

/-! Transport the 26-edge exterior certificates to an arbitrary order-eighteen graph. -/
namespace Erdos151.Order67

open Finset SimpleGraph

def EighteenEdge49Far26CasesCovered : Prop :=
  ∀ (index : Fin 14) far widths,
    far ∈ residualTwelveExactAtlasRows → widths ∈ eighteenEdge49Far26Representatives index.val →
    ∃ selected large, eighteenEdge49Far26CaseCheck ⟨far, index.val, widths, selected, large⟩ = true

open Classical in
/-- A checked certificate for each normalized cut excludes the 26-edge branch. -/
theorem eighteen_edge49_far26_excluded_of_checked_cases
    (hCases : EighteenEdge49Far26CasesCovered)
    {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) (v : Fin 18) (hv : G.degree v = 5)
    (hExcess : 27 ≤ ∑ y ∈ G.neighborFinset v, G.degree y)
    (hFar26 : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 26) : False := by
  obtain ⟨index, far, eN, eS, hFar, hN, hS, hNear, hOutside, widths, hWidths, hCard⟩ :=
    eighteen_edge49_far26_normalized_root hG hGc hEdges hMin v hv hExcess hFar26
  obtain ⟨selected, large, hCheck⟩ := hCases index far widths hFar hWidths
  obtain ⟨hDistinct, hIndices, hLength, hSearch⟩ := eighteen_edge49_far26_case_check_sound hCheck
  let near := atlasLevel5Rows[index.val]?.getD #[]
  let accept := if large then rootedCutLargeIndependentCheck 5 12 near far else fun _ => true
  have hSeparate := residual_root_labeled_side_separation hS hN
  have hAccept (masks : Nat → Nat)
      (hMasks : ∀ i ∈ selected, masks i = rootedCutPhysicalMasks G eS eN i) : accept masks = true := by
    cases hLarge : large with
    | false => simp [accept, hLarge]
    | true =>
      have hSub : selected.toFinset ⊆ range 5 := by
        intro i hi
        exact mem_range.mpr (hIndices i (List.mem_toFinset.mp hi))
      have hSize : selected.toFinset.card = 5 := (List.toFinset_card_of_nodup hDistinct).trans (hLength hLarge)
      have hAll : selected.toFinset = range 5 :=
        eq_of_subset_of_card_le hSub (by rw [card_range, hSize])
      simpa [accept, hLarge] using
        rooted_cut_large_independent_of_physical hGc hSeparate hNear hOutside masks (fun i hi =>
          hMasks i (List.mem_toFinset.mp (hAll.symm ▸ mem_range.mpr hi)))
  have hPhysical := rooted_cut_pair_search_of_separate hG hGc hSeparate hNear hOutside hDistinct
    hIndices hCard hAccept
  have hExcluded : rootedCutPairSearch 12 near far widths selected accept = false := by
    simpa only [rootedCutPairSearch, eighteenEdge49Far26Options, near, accept] using hSearch
  rw [hPhysical] at hExcluded
  contradiction

end Erdos151.Order67
