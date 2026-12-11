import Order67ThirteenHighTwelveNoPEightMixedZeroPairFourStars

/-! Four double stars force more low crossings than a three-low discard can support. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_eight_four_stars_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hM0 : (noPEightPairMembers G H).card = 0) :
    let X := H \ H.filter fun x => spokes G H x = 8
    let L := noPMixedLeaves G H
    ∀ z ∈ X, (L z).card = 0 → (∀ q ∈ X.erase z, (L q).card = 2) → False := by
  intro X L z hz hz0 hD
  let U := H.filter fun x => spokes G H x = 8
  let D := X.erase z
  have hX5 : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,show U.card = 8 from h8]
  have hD4 : D.card = 4 := by
    change (X.erase z).card = 4
    rw [card_erase_of_mem hz,hX5]
  apply rank_twelve_four_double_stars_impossible ctx hH hAlpha hP (erase_subset z X) hD4 hD
  intro p hp u hu
  obtain ⟨hpz,hpX⟩ := mem_erase.mp hp
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hpX
  obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hup : Bare G u p := flipBare (mem_filter.mp hu).2
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 hpX hu
  have hp2 := hD p hp
  have hSix : (K.anchors ∩ U).card = 6 := by
    rcases K.mark_count with hFive | hSix
    · obtain ⟨q,hq,hT⟩ := K.five_exterior_pair hH h8 huH hu8 hpH hp8 hFive
      have hQ := (K.five_companion_leaf_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hFive hq hT).2
      change (L p).card + (L q).card + (noPEightPairMembers G H).card / 2 = 3 at hQ
      have hqX := mem_of_mem_erase hq
      have hqCases : (L q).card = 0 ∨ (L q).card = 2 := by
        by_cases h : q = z
        · exact Or.inl (h.symm ▸ hz0)
        · exact Or.inr (hD q (mem_erase.mpr ⟨h,hqX⟩))
      omega
    · exact hSix
  refine ⟨K.anchors,K.indep,?_,K.retained,
    K.four_stars_no_low_excess ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hSix hp2 hz hz0 hD⟩
  intro x hx
  obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hx
  obtain ⟨hqp,hqD⟩ := mem_erase.mp hq
  exact K.six_double_keeps_other_leaves ctx hH hAlpha hP h8 hSix hp2 hpH
    (mem_sdiff.mp (mem_of_mem_erase hqD)).1 hqp.symm hxq

#print axioms rank_twelve_no_p_eight_four_stars_impossible
end Erdos151.Order67
