import Order67ThirteenHighElevenMultipleHubThreeFourCommonSeven
/-! A seven-spoke common neighbor of two eleven hubs is grade nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_common_seven_spoke_grade_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hqH : q ∈ H) (hpq : p ≠ q)
    (hs : s ∈ (H.filter (Bare G p)).filter (Bare G q)) (hs7 : spokes G H s = 7) :
    bareDegree G s = 9 := by
  have hsS := (mem_filter.mp hs).1
  have hsH := (mem_filter.mp hsS).1
  have hps := (mem_filter.mp hsS).2
  have hqs := (mem_filter.mp hs).2
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨z,hzs,hzp⟩ => hps.2 ⟨z,hzp,hzs⟩⟩
  have hsq : Bare G s q := ⟨hqs.1.symm, fun ⟨z,hzs,hzq⟩ => hqs.2 ⟨z,hzq,hzs⟩⟩
  have hsLe : bareDegree G s ≤ 11 := (bare_degree_le_independence_number G s).trans (le_of_eq hAlpha)
  have hsNe11 : bareDegree G s ≠ 11 := by
    intro he
    exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hsH he hps
  have hsNe10 : bareDegree G s ≠ 10 := by
    intro he
    have hh := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hsH he
    omega
  let B := bareRow G s
  have hpB : p ∈ B ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsp⟩,hpH⟩
  have hqB : q ∈ B ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsq⟩,hqH⟩
  have hPair : ({p,q} : Finset (Fin 67)) ⊆ B ∩ H := by simp [insert_subset_iff,hpB,hqB]
  have hCard := card_le_card hPair
  have hTwo : 2 ≤ (B ∩ H).card := by simpa [hpq] using hCard
  have hCut := (bare_row_cut (G := G) (H := H) s).1
  change (B ∩ H).card + spokes G H s = bareDegree G s at hCut
  omega
#print axioms rank_eleven_common_seven_spoke_grade_nine
end Erdos151.Order67
