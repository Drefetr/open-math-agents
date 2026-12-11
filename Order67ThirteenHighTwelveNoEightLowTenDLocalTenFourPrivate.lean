import Order67ThirteenHighTwelveNoEightLowTenDLocalTenAllDContacts

/-! Every local-ten D probe yields four private low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_four_private
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) :
    4 ≤ (lowTenDPrivate G H ((H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p) p d).card := by
  obtain ⟨e, he, hed, hTwin⟩ := rank_twelve_no_eight_low_ten_d_has_twin c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd
  have hAll := rank_twelve_no_eight_low_ten_d_local_ten_all_d_contacts c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal
  apply rank_twelve_no_eight_low_ten_d_local_ten_private_of_high_contacts c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd he hed hTwin hI hLocal hI10 hWidth hRet hTotal
  intro s hs
  exact hAll s (mem_of_mem_erase hs)

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_four_private
end Erdos151.Order67
