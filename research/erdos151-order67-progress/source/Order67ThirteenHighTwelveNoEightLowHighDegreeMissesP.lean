import Order67ThirteenHighTwelveNoEightPATerminalSelectsLowHighDegree

/-! A low-high-degree vertex cannot be bare to a P that has an A neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_low_high_degree_misses_p_with_a_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) (hap : Bare G a p)
    (hxH : x ∈ H) (hxa : x ≠ a) (hxOne : bareContacts G H x ≤ 1) : ¬ Bare G p x := by
  intro hpx
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hap⟩,hpH⟩)
  have hxJ := rank_twelve_no_eight_p_a_terminal_selects_low_high_degree c hH hAlpha hSpokes
    hpH hp10 haH ha9 ha7 hap hJ hLocal hJ11 hWidth hKeep hRet hxH hxa hxOne
  exact (hJ hpJ hxJ hpx.1.ne) hpx.1

#print axioms rank_twelve_no_eight_low_high_degree_misses_p_with_a_neighbor
end Erdos151.Order67
