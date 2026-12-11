import Order67ThirteenHighElevenMultipleHubImpossible
import Order67ThirteenHighElevenUniqueSmallHubAmbient
/-! Rank eleven has no bare-degree-eleven high vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_eleven_high_bare_degree_le_ten_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) : bareDegree G p ≤ 10 := by
  have hpCap : bareDegree G p ≤ 11 := (bare_degree_le_independence_number G p).trans (le_of_eq hAlpha)
  by_contra hn
  have hp11 : bareDegree G p = 11 := by omega
  by_cases hOther : ∃ q ∈ H, q ≠ p ∧ bareDegree G q = 11
  · obtain ⟨q,hqH,hqp,hq11⟩ := hOther
    exact rank_eleven_two_grade_eleven_impossible c hH hAlpha hpH hp11 hqH hq11 (Ne.symm hqp)
  · have hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10 := by
      intro x hxH hxp
      have hxCap : bareDegree G x ≤ 11 := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
      have hxne : bareDegree G x ≠ 11 := by intro he; exact hOther ⟨x,hxH,hxp,he⟩
      omega
    exact rank_eleven_unique_grade_eleven_impossible_round4 c hH hAlpha hpH hp11 hUnique

open Classical in
theorem thirteen_high_rank_eleven_bare_degree_le_ten_round4
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 11)
    (p : Fin 67) : bareDegree G p ≤ 10 := by
  let H := (univ : Finset (Fin 67)).filter fun x => 6 ≤ bareDegree G x
  have hH : H.card = 13 := hHigh
  have hLow : ∀ x ∉ H, bareDegree G x ≤ 5 := by
    intro x hx
    by_contra hn
    exact hx (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have hSpokes : ∀ x ∈ H, spokes G H x ≤ 8 := by
    intro x hx
    exact bare_low_spokes_le_eight hG hNo14 hLow x
  let ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
  by_cases hpH : p ∈ H
  · exact rank_eleven_high_bare_degree_le_ten_round4 ctx hH hAlpha hpH
  · have hh := hLow p hpH
    omega
#print axioms rank_eleven_high_bare_degree_le_ten_round4
#print axioms thirteen_high_rank_eleven_bare_degree_le_ten_round4
end Erdos151.Order67
