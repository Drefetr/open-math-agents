import Order67ThirteenHighElevenFiveTenThreeStarContradiction
import Order67ThirteenHighElevenFiveNineSevenFourHubExclusion

/-! Consolidated grade/spoke cap outside the five isolated hubs. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_five_eights_nonisolated_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H)
    (hpNotU : p ∉ H.filter fun y => spokes G H y = 8) :
    bareDegree G p ≤ 9 ∧ (bareDegree G p = 9 → spokes G H p ≤ 6) := by
  have hp11 : bareDegree G p ≤ 11 :=
    (bare_degree_le_independence_number G p).trans (le_of_eq hAlpha)
  have hpNot11 : bareDegree G p ≠ 11 :=
    rank_eleven_five_eights_no_bare_degree_eleven c hH hAlpha hMany hpH
  have hpNot10 : bareDegree G p ≠ 10 := by
    intro hp10
    exact rank_eleven_five_eights_excludes_degree_ten c hH hAlpha hMany hpH hp10
  have hp9 : bareDegree G p ≤ 9 := by omega
  refine ⟨hp9, ?_⟩
  intro hpEq
  have hpSpokes := c.spokesCap p hpH
  by_contra! hp7
  by_cases hp8 : spokes G H p = 8
  · exact hpNotU (mem_filter.mpr ⟨hpH, hp8⟩)
  · have hpSeven : spokes G H p = 7 := by omega
    exact rank_eleven_five_eights_no_nine_seven_profile
      c hH hAlpha hMany hpH hpEq hpSeven

#print axioms rank_eleven_five_eights_nonisolated_grade_cap

end Erdos151.Order67
