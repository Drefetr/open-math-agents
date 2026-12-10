import Order67ThirteenHighElevenFiveNineSevenFourHubExclusion

/-! The next profile cap after eliminating the (9,7) branch. -/
namespace Erdos151.Order67

open ElevenHighThirteen (spokes)

/-- In the isolated five-hub branch, a seven-spoke high cannot have bare
degree nine or above. The degree-ten cap and the eliminated (9,7) profile
leave bare degree at most eight. -/
theorem rank_eleven_five_eights_seven_spoke_bare_degree_le_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp7 : spokes G H p = 7) : bareDegree G p ≤ 8 := by
  have hb11 : bareDegree G p ≠ 11 :=
    rank_eleven_five_eights_no_bare_degree_eleven c hH hAlpha hMany hpH
  by_contra! hb
  have hbLe : bareDegree G p ≤ 11 :=
    (bare_degree_le_independence_number G p).trans (le_of_eq hAlpha)
  have hCases : bareDegree G p = 9 ∨ bareDegree G p = 10 ∨ bareDegree G p = 11 := by omega
  rcases hCases with hb9 | hb10 | hb11'
  · exact rank_eleven_five_eights_no_nine_seven_profile c hH hAlpha hMany hpH hb9 hp7
  · have hc := rank_eleven_five_eights_degree_ten_spokes_le_four c hH hAlpha hMany hpH hb10
    omega
  · exact (hb11 hb11').elim

#print axioms rank_eleven_five_eights_seven_spoke_bare_degree_le_eight

end Erdos151.Order67
