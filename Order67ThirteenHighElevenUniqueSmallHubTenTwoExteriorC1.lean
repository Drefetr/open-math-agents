import Order67ThirteenHighElevenUniqueSmallHubTenTwoExteriorProfile
import Order67ThirteenHighElevenUniqueSmallHubOneSpokeNoTwoTens
/-! At most one hub spoke rules out the two-exterior marked-ten branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_ten_two_exterior_c1
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp1 : spokes G H p ≤ 1)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 4)
    (hLow : 5 ≤ bareContacts G (J \ H) v) (hpJ : p ∉ J)
    (hTwo : (J ∩ (H \ insert p (H.filter (Bare G p)))).card = 2) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let V := J ∩ W
  have hS : S.card + spokes G H p = 11 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
  have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
  have hWCard : W.card + S.card + 1 = 13 := by
    dsimp [W]
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
    omega
  have hV2 : V.card = 2 := hTwo
  have hVsub : V ⊆ W := inter_subset_right
  have hVW := card_le_card hVsub
  have hW2 : W.card = 2 := by omega
  have hpEq : spokes G H p = 1 := by omega
  have hEq : V = W := eq_of_subset_of_card_le hVsub (by omega)
  have hWJ : W ⊆ J := by
    intro x hx
    have hxV : x ∈ V := hEq.symm ▸ hx
    exact (mem_inter.mp hxV).1
  have hWind : G.IsIndepSet W := by
    intro x hx y hy
    exact hJ (hWJ hx) (hWJ hy)
  obtain ⟨_,hGrade,_⟩ := rank_eleven_unique_small_hub_leaf_ten_two_exterior_profile
    c hH hAlpha hpH hp11 (by omega) hUnique hvH hvp hJ hJ10 hWidth hLow hpJ hTwo
  obtain ⟨q,y,hqy,hVeq⟩ := card_eq_two.mp hV2
  have hqV : q ∈ V := by rw [hVeq]; simp
  have hyV : y ∈ V := by rw [hVeq]; simp
  have hqW : q ∈ W := hVsub hqV
  have hyW : y ∈ W := hVsub hyV
  exact rank_eleven_unique_small_hub_one_spoke_no_two_exterior_tens
    c hH hAlpha hpH hp11 hpEq hUnique hWind hqW (hGrade q hqV) hyW (hGrade y hyV) hqy
#print axioms rank_eleven_unique_small_hub_no_leaf_ten_two_exterior_c1
end Erdos151.Order67
