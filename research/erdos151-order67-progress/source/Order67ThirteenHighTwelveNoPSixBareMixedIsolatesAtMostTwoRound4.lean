import Order67ThirteenHighTwelveNoPSixBareMixedFourNoIsolatesRound4
import Order67ThirteenHighTwelveNoPSixBareMixedFiveAtMostTwoIsolatesRound4

/-! The actual bare-mixed successor has at most two exceptional marked highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_bare_mixed_isolates_at_most_two_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (huv : Bare G u v) :
    (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card ≤ 2 := by
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hWidth,hR,hK,hD⟩ :=
    rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv
  have hProf := rank_twelve_no_p_six_bare_mixed_terminal_profile_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv hJ hLoc hJ12 hvJ hWidth hR hK hD
  rcases hProf.1 with h4 | h5
  · have hh := rank_twelve_no_p_six_bare_mixed_four_no_isolates_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv hJ hLoc hJ12 hvJ hWidth hR h4 hD
    have hEmpty : H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzH,hz8,hz0⟩ := mem_filter.mp hz
      have hz1 := (hh z (mem_filter.mpr ⟨hzH,hz8⟩)).1
      omega
    simp [hEmpty]
  · exact rank_twelve_no_p_six_bare_mixed_five_at_most_two_isolates_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv hJ hLoc hJ12 hvJ hWidth hR h5 hD

#print axioms rank_twelve_no_p_six_bare_mixed_isolates_at_most_two_round4
end Erdos151.Order67
