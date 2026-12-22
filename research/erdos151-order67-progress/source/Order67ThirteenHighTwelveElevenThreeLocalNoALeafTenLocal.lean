import Order67ThirteenHighTwelveElevenThreeLocalNoALeafElevenFinish

/-! Near-leaf tens of width at most four are local. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_local
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 5 ≤ bareContacts G (I \ H) q) :
    OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hK11 : K.card = 11 := by rw [hStep.size, hI10]
  have hDrop := low_contacts_drop_at_most_one (H := H) q hStep
  have hKRet : 4 ≤ bareContacts G (K \ H) q := by omega
  have hChain : EnlargementChain I K 1 := .step hStep.size hStep.lost (.refl K)
  have hCount := enlargement_chain_high_count (H := H) hChain
  have hKWidth : (K ∩ H).card ≤ 6 := by omega
  exact rank_twelve_eleven_three_unique_hub_no_a_near_leaf_eleven_impossible c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hK hK11 hKWidth hKRet

#print axioms rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_local
end Erdos151.Order67
