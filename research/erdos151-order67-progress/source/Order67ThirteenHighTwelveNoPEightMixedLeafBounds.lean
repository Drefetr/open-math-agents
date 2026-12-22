import Order67ThirteenHighTwelveNoPEightMixedCenterBudget

/-! Pair and leaf cardinalities restrict each active center. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}

open Classical in
theorem five_center_grade (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8) (hpH : p ∈ H) (hup : Bare G u p)
    (hFive : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 5) :
    ∀ y ∈ K.anchors ∩ (H \ H.filter fun x => spokes G H x = 8),
      bareDegree G y = 9 ∧ spokes G H y = 7 := by
  intro y hy
  obtain ⟨hyJ,hyX⟩ := mem_inter.mp hy
  obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
  have hyS : y ∈ K.anchors ∩ H := mem_inter.mpr ⟨hyJ,hyH⟩
  have hB := (K.five_terminal_grade ctx hH hAlpha hP h8 hpH hup hFive).1 y hyS
  have hLo := (K.five_spokes_and_columns hFive).1 y hyS
  have hHi := ctx.spokesCap y hyH
  have hNe : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
  exact ⟨hB,by omega⟩

open Classical in
theorem leaf_count_le_two (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p) :
    (noPMixedLeaves G H p).card ≤ 2 := by
  rcases K.mark_count with hFive | hSix
  · have hP8 : p ∉ H.filter (fun x => spokes G H x = 8) := fun h => hp8 (mem_filter.mp h).2
    have hpSel : p ∈ K.anchors ∩ (H \ H.filter fun x => spokes G H x = 8) :=
      mem_inter.mpr ⟨K.center_selected,mem_sdiff.mpr ⟨hpH,hP8⟩⟩
    obtain ⟨hpB,hpSp⟩ := K.five_center_grade ctx hH hAlpha hP h8 hpH hup hFive p hpSel
    obtain ⟨h,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [hRow] at h
    have hSub : noPMixedLeaves G H p ⊆ H.filter (Bare G p) :=
      filter_subset_filter _ (filter_subset _ _)
    have hC := card_le_card hSub
    change (noPMixedLeaves G H p).card ≤ bareContacts G H p at hC
    omega
  · have h := K.omitted_leaf_pair_capacity ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
    dsimp only at h
    rw [hSix] at h
    omega

#print axioms five_center_grade
#print axioms leaf_count_le_two
end Erdos151.Order67.EightMixedProbe
