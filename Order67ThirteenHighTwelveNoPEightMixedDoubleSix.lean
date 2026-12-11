import Order67ThirteenHighTwelveNoPEightMixedSixRawCap
import Order67ThirteenHighTwelveNoPEightMixedZeroPairCenters

/-! Six-mark probes at a double center retain every external mixed leaf. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}

open Classical in
theorem six_double_omitted (K : EightMixedProbe G H u p)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hSix : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 6)
    (hp2 : (noPMixedLeaves G H p).card = 2) :
    let U := H.filter fun x => spokes G H x = 8
    U \ K.anchors = noPMixedLeaves G H p := by
  intro U
  let J := K.anchors
  let L := noPMixedLeaves G H p
  have hSub : L ⊆ U \ J := by
    intro t ht
    obtain ⟨htU,hpt⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨htU,fun h => K.indep K.center_selected h hpt.1.ne hpt.1⟩
  have hSplit := card_sdiff_add_card_inter U J
  rw [inter_comm,show (J ∩ U).card = 6 from hSix,show U.card = 8 from h8] at hSplit
  have hL2 : L.card = 2 := hp2
  exact (eq_of_subset_of_card_le hSub (by omega)).symm

open Classical in
theorem six_double_keeps_other_leaves (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hSix : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 6)
    (hp2 : (noPMixedLeaves G H p).card = 2) (hpH : p ∈ H) {q : Fin 67} (hqH : q ∈ H) (hpq : p ≠ q) :
    noPMixedLeaves G H q ⊆ K.anchors := by
  intro x hx
  by_contra hn
  have h := K.six_double_omitted h8 hSix hp2
  dsimp only at h
  have hxL := h ▸ (show x ∈ (H.filter (fun t => spokes G H t = 8)) \ K.anchors from
    mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hn⟩)
  exact Finset.disjoint_left.mp (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hpH hqH hpq) hxL hx

#print axioms six_double_omitted
#print axioms six_double_keeps_other_leaves
end Erdos151.Order67.EightMixedProbe
