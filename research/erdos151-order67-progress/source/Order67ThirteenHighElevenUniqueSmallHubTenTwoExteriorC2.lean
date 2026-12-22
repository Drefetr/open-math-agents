import Order67ThirteenHighElevenUniqueSmallHubTwoSpokeNoTwoTenFour
/-! Two exterior highs cannot occur in the remaining marked-ten case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_ten_two_exterior_c2
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 4)
    (hLow : 5 ≤ bareContacts G (J \ H) v) (hpJ : p ∉ J)
    (hTwo : (J ∩ (H \ insert p (H.filter (Bare G p)))).card = 2) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let V := J ∩ W
  have hW3 : W.card = 3 := by
    have hS : S.card + spokes G H p = 11 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    dsimp [W]
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
    omega
  have hV2 : V.card = 2 := hTwo
  have hVsub : V ⊆ W := inter_subset_right
  have hRest : (W \ V).card = 1 := by rw [card_sdiff_of_subset hVsub,hW3,hV2]
  obtain ⟨q,y,hqy,hVeq⟩ := card_eq_two.mp hV2
  have hqV : q ∈ V := by rw [hVeq]; simp
  have hyV : y ∈ V := by rw [hVeq]; simp
  have hqW : q ∈ W := hVsub hqV
  have hyW : y ∈ W := hVsub hyV
  have hqJ := (mem_inter.mp hqV).1
  have hyJ := (mem_inter.mp hyV).1
  have hNotAdj : ¬ G.Adj q y := hJ hqJ hyJ hqy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (W \ V).card by omega)
  have hzW := (mem_sdiff.mp hz).1
  have hzV := (mem_sdiff.mp hz).2
  have hqz : q ≠ z := fun he => hzV (he ▸ hqV)
  have hyz : y ≠ z := fun he => hzV (he ▸ hyV)
  have hTypes := rank_eleven_unique_small_hub_two_spoke_marked_ten_exterior_types
    c hH hAlpha hpH hp11 hp2 hUnique hvH hvp hJ hJ10 hWidth hLow hpJ hTwo
  have hqType := hTypes q hqV
  have hyType := hTypes y hyV
  have hqzBare : Bare G q z := by
    by_cases he : spokes G H q = 5
    · exact rank_eleven_unique_small_hub_two_spoke_ten_five_hits_third
        c hH hAlpha hpH hp11 hp2 hUnique hqW hyW hzW hqy hqz hyz hNotAdj hqType.1 he hyType.1 hyType.2
    · exact rank_eleven_unique_small_hub_two_spoke_ten_four_hits_third
        c hH hAlpha hpH hp11 hp2 hUnique hqW hyW hzW hqy hqz hyz hNotAdj hqType.1 (by omega)
  have hyzBare : Bare G y z := by
    by_cases he : spokes G H y = 5
    · exact rank_eleven_unique_small_hub_two_spoke_ten_five_hits_third
        c hH hAlpha hpH hp11 hp2 hUnique hyW hqW hzW hqy.symm hyz hqz (fun h => hNotAdj h.symm) hyType.1 he hqType.1 hqType.2
    · exact rank_eleven_unique_small_hub_two_spoke_ten_four_hits_third
        c hH hAlpha hpH hp11 hp2 hUnique hyW hqW hzW hqy.symm hyz hqz (fun h => hNotAdj h.symm) hyType.1 (by omega)
  have hqNo5 : spokes G H q ≠ 5 := fun he =>
    rank_eleven_unique_small_hub_two_spoke_no_R_hits_third
      c hH hAlpha hpH hp11 hp2 hUnique hqW hyW hzW hqy hqz hyz hNotAdj hqType.1 he hqzBare hyzBare
  have hyNo5 : spokes G H y ≠ 5 := fun he =>
    rank_eleven_unique_small_hub_two_spoke_no_R_hits_third
      c hH hAlpha hpH hp11 hp2 hUnique hyW hqW hzW hqy.symm hyz hqz (fun h => hNotAdj h.symm) hyType.1 he hyzBare hqzBare
  exact rank_eleven_unique_small_hub_two_spoke_no_two_ten_four
    c hH hAlpha hpH hp11 hp2 hUnique hqW hyW hzW hqy hqz hyz hNotAdj hqType.1 (by omega) hyType.1 (by omega) hqzBare hyzBare
#print axioms rank_eleven_unique_small_hub_no_leaf_ten_two_exterior_c2
end Erdos151.Order67
