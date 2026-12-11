import Order67ThirteenHighTwelveNoPNineFourStarsImpossible
import Order67ThirteenHighTwelveNoPNineMixedColumns

/-! All selected leaves from other centers have a bare contact to a discarded spoke. -/
namespace Erdos151.Order67.NineMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem discarded_spoke_card
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67} (K : NineMixedProbe G H u p)
    (hu8 : spokes G H u = 8) : (((lows H).filter (Bare G u)) \ K.anchors).card = 3 := by
  let C := (lows H).filter (Bare G u)
  have hEq : C ∩ K.anchors = (K.anchors \ H).filter (Bare G u) := by
    ext x
    simp only [C,lows,mem_inter,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  have hC : C.card = 8 := hu8
  have h := card_sdiff_add_card_inter C K.anchors
  rw [hEq,hC] at h
  change (C \ K.anchors).card + bareContacts G (K.anchors \ H) u = 8 at h
  rw [K.retained] at h
  change (C \ K.anchors).card = 3
  omega

open Classical in
theorem selected_other_leaf_meets_discarded
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p q t : Fin 67} (K : NineMixedProbe G H u p)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hp : p ∈ H) (hp8 : spokes G H p ≠ 8) (hq : q ∈ H) (hqp : q ≠ p)
    (hu : u ∈ noPMixedLeaves G H p) (ht : t ∈ noPMixedLeaves G H q) (htJ : t ∈ K.anchors) :
    ∃ l ∈ ((lows H).filter (Bare G u)) \ K.anchors, Bare G t l := by
  obtain ⟨l,hl,htl⟩ := no_p_mixed_leaf_crosses_other_center_row ctx hH hAlpha hP hp hp8 hq hqp hu ht
  exact ⟨l,mem_sdiff.mpr ⟨hl,fun h => K.indep htJ h htl.1.ne htl.1⟩,htl⟩

#print axioms discarded_spoke_card
#print axioms selected_other_leaf_meets_discarded
end Erdos151.Order67.NineMixedProbe
