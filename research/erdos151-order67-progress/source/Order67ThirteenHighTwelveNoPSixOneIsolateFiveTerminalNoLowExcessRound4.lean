import Order67ThirteenHighTwelveNoPSixOneIsolateRaw89HighExcessRound4
import Order67ThirteenHighTwelveNoPSixRaw88SixHubNoOtherExcessRound4
import Order67ThirteenHighTwelveNoPSixRaw89HubHighExcessNoLowRound4

/-! A one-isolate mixed terminal has no low excess. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Classical in
theorem rank_twelve_no_p_six_one_isolate_five_terminal_no_low_excess_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hIso : (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 1)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (huv : Bare G u v)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvJ : v ∈ J) (hWidth : (J ∩ H).card = 7) (hR : bareContacts G (J \ H) u = 5)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card) :
    ∀ t ∉ H, bareContacts G J t ≤ 2 := by
  have hCap := rank_twelve_no_p_six_one_isolate_five_terminal_raw_cap_round4 ctx hH hAlpha hP h6
    huH hu8 hvH huv hJ hLocal hJ12 hvJ hWidth hR hK5 hD hIso
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hCross := bareContacts_partition (G := G) (I := J) (H := H) u
  have huPos : 0 < bareContacts G (J ∩ H) u := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hvH⟩,huv⟩⟩
  have hu6 : 6 ≤ bareContacts G J u := by omega
  by_cases hRaw : (∑ x ∈ J, bareDegree G x) ≤ 88
  · have hOther := rank_twelve_no_p_six_raw88_six_hub_no_other_excess_round4 ctx.fourFree ctx.no14 hJ hLocal hJ12 huJ hu6 hRaw
    intro t htH
    exact hOther t (fun hh => htH (hh ▸ huH))
  · have hRaw89 : (∑ x ∈ J, bareDegree G x) = 89 := by omega
    obtain ⟨z,hz,hz3⟩ := rank_twelve_no_p_six_one_isolate_raw89_high_excess_round4 ctx hH hAlpha hP h6 hIso
      huH hu8 hvH huv hJ hLocal hJ12 hvJ hWidth hR hK5 hD hRaw89
    have hzu := (mem_erase.mp hz).1
    have hzH := (mem_sdiff.mp (mem_erase.mp hz).2).1
    have hzJ := (mem_sdiff.mp (mem_erase.mp hz).2).2
    exact rank_twelve_no_p_six_raw89_hub_high_excess_no_low_round4 ctx.fourFree ctx.no14 hJ hLocal hJ12 huH huJ hu6 hzH hzJ hzu hz3 hCap

#print axioms rank_twelve_no_p_six_one_isolate_five_terminal_no_low_excess_round4
end Erdos151.Order67
