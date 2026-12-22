import Order67ThirteenHighElevenUniqueSmallHubNoOldTen
import Order67ThirteenHighElevenZeroUniqueThreeOldA
/-! An old nine-seven spoke forces all three exterior highs into one terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_old_A_exterior_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (ha : a ∈ H.filter (Bare G p)) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    let W := H \ insert p (H.filter (Bare G p))
    spokes G H p = 2 ∧ W.card = 3 ∧ G.IsIndepSet W ∧
      (28 ≤ ∑ x ∈ W, bareDegree G x) ∧
      (∑ x ∈ W, (7 - spokes G H x)) ≤ 2 ∧
      ∀ x ∈ W, bareDegree G x = 10 → spokes G H x ≠ 6 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  obtain ⟨haH,hpa⟩ := mem_filter.mp ha
  have hap : Bare G a p := ⟨hpa.1.symm, fun ⟨x,hxa,hxp⟩ => hpa.2 ⟨x,hxp,hxa⟩⟩
  obtain ⟨J,hJ,hStep⟩ := rank_eleven_unique_grade_eleven_nine_seven_has_step c hp11 ha9 ha7 hUnique
  obtain ⟨_,hpJ,hU3,hSub,hSum,hDef⟩ :=
    rank_eleven_zero_unique_grade_eleven_nine_seven_successor_profile
      c hH hAlpha hZero haH ha9 ha7 hpH hp11 (by omega) hap hUnique hJ hStep
  let U := (J ∩ H).erase p
  change 28 ≤ ∑ x ∈ U, bareDegree G x at hSum
  change (∑ x ∈ U, (7 - spokes G H x)) ≤ spokes G H p at hDef
  have hU3' : U.card = 3 := hU3
  have hSub' : U ⊆ W := hSub
  have hS : S.card + spokes G H p = 11 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
  have hpSH : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
  have hWcard : W.card + S.card + 1 = 13 := by
    dsimp [W]
    rw [card_sdiff_of_subset hpSH,card_insert_of_notMem hpS]
    omega
  have hWge := card_le_card hSub'
  have hP2 : spokes G H p = 2 := by omega
  have hW3 : W.card = 3 := by omega
  have hUW : U = W := eq_of_subset_of_card_le hSub' (by omega)
  have hWind : G.IsIndepSet W := by
    intro x hx y hy
    have hxU : x ∈ U := hUW.symm ▸ hx
    have hyU : y ∈ U := hUW.symm ▸ hy
    exact hJ (mem_inter.mp (mem_of_mem_erase hxU)).1
      (mem_inter.mp (mem_of_mem_erase hyU)).1
  have hNoD : ∀ x ∈ W, bareDegree G x = 10 → spokes G H x ≠ 6 := by
    intro x hx hx10
    exact rank_eleven_zero_unique_hub_independent_exterior_no_D c hH hAlpha hZero
      hpH hp11 hUnique hWind hx hx10
  refine ⟨hP2,hW3,hWind,?_,?_,hNoD⟩
  · simpa [hUW] using hSum
  · have : (∑ x ∈ U, (7 - spokes G H x)) ≤ 2 := by omega
    simpa [hUW] using this
#print axioms rank_eleven_unique_small_hub_old_A_exterior_profile
end Erdos151.Order67
