import Order67ThirteenHighTwelveEightTenTwoP3Budget

/-! The unique isolate and the four leaves form the only five-hub selection. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenTwoP3Frame G H)

theorem one_isolate_card (hP7 : (eightTenHighs G H).card = 7) : f.isolateSet.card = 1 := by
  change (eightTenHighs G H \ (f.pathSet 0 ∪ f.pathSet 1)).card = _
  rw [card_sdiff_of_subset (union_subset (f.path_subset 0) (f.path_subset 1)),hP7,
    card_union_of_disjoint f.distinct_paths]
  simp

theorem family_parts (J : Finset (Fin 67)) :
    J ∩ eightTenHighs G H = (J ∩ f.pathSet 0) ∪ (J ∩ f.pathSet 1) ∪ (J ∩ f.isolateSet) := by
  have hT : f.pathSet 0 ∪ f.pathSet 1 ⊆ eightTenHighs G H :=
    union_subset (f.path_subset 0) (f.path_subset 1)
  rw [← inter_union_distrib_left,← inter_union_distrib_left]
  change J ∩ eightTenHighs G H = J ∩ ((f.pathSet 0 ∪ f.pathSet 1) ∪ _)
  rw [union_sdiff_of_subset hT]

include f in
theorem one_isolate_family_cap (hP7 : (eightTenHighs G H).card = 7)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) : (J ∩ eightTenHighs G H).card ≤ 5 := by
  have h0 := (f.path_selection 0 hJ).1
  have h1 := (f.path_selection 1 hJ).1
  have hA := (card_le_card (show J ∩ f.isolateSet ⊆ f.isolateSet from inter_subset_right)).trans
    (f.one_isolate_card hP7).le
  have hSum := f.path_partition_count J
  omega

theorem one_isolate_selected_middle_cap (hP7 : (eightTenHighs G H).card = 7)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) {i : Fin 2} (hi : f.middle i ∈ J) :
    (J ∩ eightTenHighs G H).card ≤ 4 := by
  have h0 := (f.path_selection 0 hJ).1
  have h1 := (f.path_selection 1 hJ).1
  have hA := (card_le_card (show J ∩ f.isolateSet ⊆ f.isolateSet from inter_subset_right)).trans
    (f.one_isolate_card hP7).le
  have hSum := f.path_partition_count J
  have hMid := congrArg card ((f.path_selection i hJ).2.2 hi)
  rw [card_singleton] at hMid
  have hi' : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi' with rfl | rfl <;> omega

theorem one_isolate_five_support (hP7 : (eightTenHighs G H).card = 7)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ5 : (J ∩ eightTenHighs G H).card = 5) :
    J ∩ eightTenHighs G H = f.exposeSet := by
  have hC0 := (f.path_selection 0 hJ).1
  have hC1 := (f.path_selection 1 hJ).1
  have hA := (card_le_card (show J ∩ f.isolateSet ⊆ f.isolateSet from inter_subset_right)).trans
    (f.one_isolate_card hP7).le
  have hSum := f.path_partition_count J
  have hPath0 := (f.path_selection 0 hJ).2.1 (by omega)
  have hPath1 := (f.path_selection 1 hJ).2.1 (by omega)
  have hIso : J ∩ f.isolateSet = f.isolateSet :=
    eq_of_subset_of_card_le inter_subset_right (by rw [f.one_isolate_card hP7]; omega)
  rw [f.family_parts,hPath0,hPath1,hIso]

theorem one_isolate_omits_isolate_support {u : Fin 67} (hu : f.isolateSet = {u})
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (huJ : u ∉ J)
    (hJ4 : (J ∩ eightTenHighs G H).card = 4) : J ∩ eightTenHighs G H = f.allLeaves := by
  have hIso : J ∩ f.isolateSet = ∅ := by simp [hu,huJ]
  have hC0 := (f.path_selection 0 hJ).1
  have hC1 := (f.path_selection 1 hJ).1
  have hSum := f.path_partition_count J
  rw [hIso,card_empty] at hSum
  have hPath0 := (f.path_selection 0 hJ).2.1 (by omega)
  have hPath1 := (f.path_selection 1 hJ).2.1 (by omega)
  rw [f.family_parts,hPath0,hPath1,hIso,union_empty]

#print axioms one_isolate_five_support
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
