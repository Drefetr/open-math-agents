import Order67ThirteenHighTwelveNoPEightMixedFiveCompanion

/-! With two pairs, each leaf terminal must choose the unique inactive center as companion. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem two_pairs_forces_inactive_companion
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hM4 : (noPEightPairMembers G H).card = 4) :
    let X := H \ H.filter fun x => spokes G H x = 8
    let L := noPMixedLeaves G H
    (L p).card = 1 ∧ ∃ q ∈ X.erase p, (L q).card = 0 ∧ ¬ G.Adj p q ∧ bareDegree G q = 9 ∧ spokes G H q = 7 := by
  intro X L
  let U := H.filter fun x => spokes G H x = 8
  have hPos : 0 < (L p).card := card_pos.mpr
    ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,RankTwelveCrossing.flipBare hup⟩⟩
  have hBudget := K.budget
  dsimp only at hBudget
  change 10 + _ + _ + _ ≤ 2 * (K.anchors ∩ U).card at hBudget
  have hKUp := K.count_upper
  change (K.anchors ∩ U).card ≤ 6 at hKUp
  have hCap := K.omitted_leaf_pair_capacity ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  change (L p).card + (noPEightPairMembers G H).card / 2 + (K.anchors ∩ U).card ≤ 8 at hCap
  have hFive : (K.anchors ∩ U).card = 5 := by omega
  obtain ⟨q,hq,hT⟩ := K.five_exterior_pair hH h8 huH hu8 hpH hp8 hFive
  obtain ⟨_,hCount⟩ := K.five_companion_leaf_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hFive hq hT
  change (L p).card + (L q).card + (noPEightPairMembers G H).card / 2 = 3 at hCount
  have hqT : q ∈ K.anchors ∩ X := hT.symm ▸ mem_insert_of_mem (mem_singleton_self q)
  have hqS : q ∈ K.anchors ∩ H := mem_inter.mpr ⟨(mem_inter.mp hqT).1,(mem_sdiff.mp (mem_inter.mp hqT).2).1⟩
  have hq8 : spokes G H q ≠ 8 := fun h => (mem_sdiff.mp (mem_inter.mp hqT).2).2 (mem_filter.mpr ⟨(mem_inter.mp hqS).2,h⟩)
  have hLo := (K.five_spokes_and_columns hFive).1 q hqS
  have hHi := ctx.spokesCap q (mem_inter.mp hqS).2
  have hQ9 := (K.five_terminal_grade ctx hH hAlpha hP h8 hpH hup hFive).1 q hqS
  exact ⟨by omega,q,hq,by omega,fun h => K.indep K.center_selected (mem_inter.mp hqT).1 h.ne h,hQ9,by omega⟩

#print axioms two_pairs_forces_inactive_companion
end Erdos151.Order67.EightMixedProbe
