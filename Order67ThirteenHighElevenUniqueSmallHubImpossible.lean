import Order67ThirteenHighElevenUniqueSmallHubLeafPrivate
import Order67ThirteenHighElevenUniqueThreeSpokeHubImpossible
/-! Exclusion of a unique grade-eleven high at rank eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_eleven_unique_small_hub_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) : False := by
  have hLeaves := rank_eleven_unique_small_hub_four_old_leaves
    c hH hAlpha hpH hp11 hp2 hUnique
  obtain ⟨v,hv⟩ := card_pos.mp (by omega :
    0 < ((H.filter (Bare G p)).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card)
  obtain ⟨hvS,hv8,hv7⟩ := mem_filter.mp hv
  obtain ⟨hvH,hpv⟩ := mem_filter.mp hvS
  apply rank_eleven_unique_small_hub_leaf_impossible_of_no_nine
    c hH hAlpha hpH hp11 hp2 hv8 hv7 hpv
  intro K hK hK9 hWidth hRet
  exact rank_eleven_unique_small_hub_no_leaf_nine
    c hH hAlpha hpH hp11 hp2 hUnique hvH hv7 hpv hK hK9 hWidth hRet

open Classical in
theorem rank_eleven_unique_grade_eleven_impossible_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) : False := by
  have hp2 := rank_eleven_unique_grade_eleven_spokes_le_two c hH hAlpha hpH hp11 hUnique
  exact rank_eleven_unique_small_hub_impossible c hH hAlpha hpH hp11 hp2 hUnique
#print axioms rank_eleven_unique_small_hub_impossible
#print axioms rank_eleven_unique_grade_eleven_impossible_round4
end Erdos151.Order67
