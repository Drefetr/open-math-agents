import Order67ThirteenHighElevenUniqueSmallHubMarkedEleven
/-! Narrow marked tens are ordinary-local. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_eleven_unique_small_hub_leaf_ten_local
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 4) (hLow : 5 ≤ bareContacts G (J \ H) v) :
    OrdinaryLocal G J := by
  by_contra hNonlocal
  obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hJ hNonlocal
  have hChain : EnlargementChain J K 1 := .step hStep.size hStep.lost (.refl K)
  have hWidthK := enlargement_chain_high_count (H := H) hChain
  have hLowK := rank_eleven_six_spoke_retained_low_contacts (G := G) (H := H) (u := v) 1 hStep.lost
  have hK11 : K.card = 11 := hStep.size.trans (by rw [hJ10])
  exact rank_eleven_unique_small_hub_no_leaf_eleven
    c hH hAlpha hpH hp11 hp2 hUnique hvH hvp hK hK11 (by omega) (by omega)
#print axioms rank_eleven_unique_small_hub_leaf_ten_local
end Erdos151.Order67
