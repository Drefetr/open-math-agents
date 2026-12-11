import Order67ThirteenHighElevenUniqueSmallHubImpossible
/-! The unique grade-eleven exclusion in the original ambient graph. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem thirteen_high_rank_eleven_no_unique_grade_eleven_round4
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 11)
    {p : Fin 67} (hpHigh : 6 ≤ bareDegree G p) (hp11 : bareDegree G p = 11)
    (hUnique : ∀ x : Fin 67, 6 ≤ bareDegree G x → x ≠ p → bareDegree G x ≤ 10) : False := by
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
  have hpH : p ∈ H := mem_filter.mpr ⟨mem_univ _,hpHigh⟩
  have hUnique' : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10 := by
    intro x hx hxp
    exact hUnique x (mem_filter.mp hx).2 hxp
  exact rank_eleven_unique_grade_eleven_impossible_round4 ctx hH hAlpha hpH hp11 hUnique'
#print axioms thirteen_high_rank_eleven_no_unique_grade_eleven_round4
end Erdos151.Order67
