import Order67ThirteenHighTwelveNoPSixBareMixedFourNoIsolatesRound4

/-! Two exceptional marks force every bare-mixed terminal to select five marks. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_two_isolates_mixed_terminal_five_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hTwo : (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 2)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (huv : Bare G u v)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvJ : v ∈ J) (hWidth : (J ∩ H).card = 7) (hR : bareContacts G (J \ H) u = 5)
    (hK : (J ∩ H.filter (fun y => spokes G H y = 8)).card ≤ 5)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card) :
    (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5 := by
  have hProf := rank_twelve_no_p_six_bare_mixed_terminal_profile_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv hJ hLocal hJ12 hvJ hWidth hR hK hD
  rcases hProf.1 with h4 | h5
  · have hh := rank_twelve_no_p_six_bare_mixed_four_no_isolates_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv hJ hLocal hJ12 hvJ hWidth hR h4 hD
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card)
    obtain ⟨hzH,hz8,hz0⟩ := mem_filter.mp hz
    have hz1 := (hh z (mem_filter.mpr ⟨hzH,hz8⟩)).1
    omega
  · exact h5

#print axioms rank_twelve_no_p_six_two_isolates_mixed_terminal_five_round4
end Erdos151.Order67
