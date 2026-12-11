import Order67ThirteenHighTwelveNoPEightMixedZeroPairLeafPartition
import Order67ThirteenHighTwelveNoPEightMixedTwoColumnBudget

/-! A six-mark probe at a single omits one leaf whose center is also omitted. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_six_single_other_omission {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM0 : (noPEightPairMembers G H).card = 0)
    (hup : u ∈ noPMixedLeaves G H p) (hp1 : (noPMixedLeaves G H p).card = 1)
    (hSix : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 6) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    p ∈ X → ∃ v a, a ∈ X ∧ a ≠ p ∧ v ∈ noPMixedLeaves G H a ∧ v ≠ u ∧ v ∈ U ∧
      U \ K.anchors = {u,v} ∧ v ∉ K.anchors ∧ bareContacts G (K.anchors ∩ H) v = 0 := by
  intro U X hp
  let J := K.anchors
  let S := J ∩ H
  let L := noPMixedLeaves G H
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  obtain ⟨huU,_⟩ := mem_filter.mp hup
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  have hT : J ∩ X = {p} := K.six_exterior_single hH h8 huH hu8 hpH hp8 hSix
  have hO2 : (U \ J).card = 2 := by
    have h := card_sdiff_add_card_inter U J
    rw [inter_comm,show (J ∩ U).card = 6 from hSix,show U.card = 8 from h8] at h
    omega
  have huO : u ∈ U \ J := mem_sdiff.mpr ⟨huU,K.root_omitted⟩
  obtain ⟨v,hv,hvu⟩ := exists_mem_ne (show 1 < (U \ J).card by omega) u
  have hEq : U \ J = {u,v} := (eq_of_subset_of_card_le (insert_subset huO (singleton_subset_iff.mpr hv)) (by
    rw [card_insert_of_notMem (fun h => hvu (mem_singleton.mp h).symm),card_singleton,hO2])).symm
  obtain ⟨hvU,hvJ⟩ := mem_sdiff.mp hv
  obtain ⟨a,ha,hvL,hRow⟩ := rank_twelve_no_p_eight_zero_pair_leaf_partition ctx hH hAlpha hP hI0 hM0 v hvU
  have hAp : a ≠ p := by
    intro h
    have hvP : v ∈ L p := h ▸ hvL
    have hTwo : ({u,v} : Finset (Fin 67)).card ≤ (L p).card := card_le_card (insert_subset hup (singleton_subset_iff.mpr hvP))
    rw [card_insert_of_notMem (fun h => hvu (mem_singleton.mp h).symm),card_singleton] at hTwo
    have hOne : (L p).card = 1 := hp1
    omega
  have haJ : a ∉ J := fun h => hAp (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨h,ha⟩))
  have hvCut : bareContacts G S v = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro x hx h
    have hIn : x ∈ H.filter (Bare G v) := mem_filter.mpr ⟨(mem_inter.mp hx).2,h⟩
    exact haJ (mem_singleton.mp (hRow ▸ hIn) ▸ (mem_inter.mp hx).1)
  exact ⟨v,a,ha,hAp,hvL,hvu,hvU,hEq,hvJ,hvCut⟩

#print axioms zero_pair_six_single_other_omission
end Erdos151.Order67.EightMixedProbe
