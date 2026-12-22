import Order67ThirteenHighTwelveNoEightLowTenDLocalTenTwin

/-! A D and its twin leave at most one unit of excess for all other vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_remaining_excess
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v d e : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (he : e ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hed : e ≠ d)
    (hTwin : (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).filter (Bare G e) =
      (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).filter (Bare G d))
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) :
    (∑ x ∈ ((univ \ I).erase d).erase e, (bareContacts G I x - 2)) ≤ 1 := by
  have hCap := rank_twelve_no_eight_low_ten_d_local_ten_excess c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal
  have hTwinContact := rank_twelve_no_eight_low_ten_d_local_ten_twin_contacts c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd he hTwin hI hLocal hI10 hWidth hRet hTotal
  have hdI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) d)
  have hdU : d ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, hdI⟩
  have heU : e ∈ (univ \ I).erase d := mem_erase.mpr ⟨hed, mem_sdiff.mpr ⟨mem_univ _, hTwinContact.1⟩⟩
  have hSplitD := sum_erase_add (univ \ I) (fun x => bareContacts G I x - 2) hdU
  have hSplitE := sum_erase_add ((univ \ I).erase d) (fun x => bareContacts G I x - 2) heU
  have hMono : bareContacts G (I ∩ H) e ≤ bareContacts G I e :=
    card_le_card (filter_subset_filter (Bare G e) inter_subset_left)
  omega

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_remaining_excess
end Erdos151.Order67
