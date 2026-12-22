import Order67ThirteenHighElevenUniqueThreeSpokeHubLeafPrivate
import Order67ThirteenHighElevenUniqueThreeSpokeHubTenFinish
import Order67ThirteenHighElevenUniqueThreeSpokeHubTenSelected

/-! A unique grade-eleven high at rank eleven has at most two low bare spokes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_unique_three_spoke_hub_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) : False := by
  let S := H.filter (Bare G p)
  let V := S.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  have hV4 : V.card = 4 :=
    (rank_eleven_unique_three_spoke_hub_residual ctx hH hAlpha hpH hp11 hp3 hUnique).2.2.2.1
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨hvS, hv8, hv7⟩ := mem_filter.mp hv
  obtain ⟨hvH, hpv⟩ := mem_filter.mp hvS
  have hNoTen (J : Finset (Fin 67)) (hJ : G.IsIndepSet J)
      (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 4)
      (hRet : 5 ≤ bareContacts G (J \ H) v) : False := by
    by_cases hpJ : p ∈ J
    · exact rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_selected ctx hH hAlpha
        hpH hp11 hp3 hUnique hvH hv8 hpv hJ hJ10 hWidth hRet hpJ
    · exact rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_omitted ctx hH hAlpha
        hpH hp11 hp3 hUnique hvH hv8 hpv hJ hJ10 hWidth hRet hpJ
  apply rank_eleven_unique_three_spoke_hub_leaf_impossible_of_no_nine ctx hH hAlpha
    hpH hp11 hp3 hv8 hv7 hpv
  intro K hK hK9 hWidth hRet
  exact rank_eleven_unique_three_spoke_hub_no_leaf_nine_of_no_ten ctx hH hAlpha
    hpH hp11 hp3 hUnique hNoTen hK hK9 hWidth hRet

theorem rank_eleven_unique_grade_eleven_spokes_le_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) : spokes G H p ≤ 2 := by
  have hCap := rank_eleven_unique_grade_eleven_spokes_le_three ctx hH hAlpha hpH hp11 hUnique
  by_contra! h
  exact rank_eleven_unique_three_spoke_hub_impossible ctx hH hAlpha hpH hp11 (by omega) hUnique

#print axioms rank_eleven_unique_three_spoke_hub_impossible
#print axioms rank_eleven_unique_grade_eleven_spokes_le_two
end Erdos151.Order67
