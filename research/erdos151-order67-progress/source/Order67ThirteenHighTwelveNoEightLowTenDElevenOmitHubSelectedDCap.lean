import Order67ThirteenHighTwelveNoEightLowTenDElevenOmitHubSaturated

/-! At most two D highs occur in an omitted-hub D eleven successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_selected_d_cap
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hChain : EnlargementChain (bareRow G d) J 2) (hpJ : p ∉ J)
    (hTotal : 7 ≤ bareContacts G J d) :
    ((J ∩ H) ∩ ((H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)).card ≤ 2 := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let T := J ∩ H
  have hdNe : p ≠ d := Ne.symm (mem_erase.mp hd).1
  have hSat := rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_saturated c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hJ hLocal hJ11 hChain hpJ hTotal
  have hpCap : bareContacts G J p ≤ 2 := hSat.2.2 p hpJ hdNe
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ _ at hRow
  have hSub : T ∩ S ⊆ J.filter (Bare G p) := by
    intro x hx
    have hxT := (mem_inter.mp hx).1
    have hxS := (mem_inter.mp hx).2
    have hpx := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hxS)).1).2
    exact mem_filter.mpr ⟨(mem_inter.mp hxT).1, hpx⟩
  have hc := card_le_card hSub
  change (T ∩ S).card ≤ 2
  change (T ∩ S).card ≤ bareContacts G J p at hc
  omega

#print axioms rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_selected_d_cap
end Erdos151.Order67
