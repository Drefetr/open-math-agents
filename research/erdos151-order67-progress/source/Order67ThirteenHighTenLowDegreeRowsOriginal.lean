import Order67ThirteenHighTenLowDegreeDescent
import Order67ThirteenHighTenLowDegreeArithmeticTransportLuna

/-! Apply the final two vertex inequalities to the actual endpoints of a grade-eight row. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem grade_eight_impossible_of_vertex_bounds {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hGrades : ∀ y ∈ H, 5 ≤ bareDegree G y ∧ bareDegree G y ≤ 8)
    (hRow : ∀ y ∈ H, 6 * bareDegree G y + spokes G H y + 2 * ordinaryContacts G (lows H) y ≤ 61 + 2 * purity G y)
    (hDegreeRow : ∀ y ∈ H, 5 * bareDegree G y + G.degree y ≤ 47 + purity G y) : False := by
  have hHigh := fun y (hy : y ∈ H) => (hGrades y hy).1
  have hGrade := fun y (hy : y ∈ H) => (hGrades y hy).2
  have hSp (y : Fin 67) (hy : y ∈ H) := ElevenHighThirteen.ten_spokes_le_six_of_thirteen_highs_of_bare_le_eight
    ctx.fourFree ctx.no14 hAlpha ctx.lowGrade hH hGrade hy
  have hD (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using ctx.no14 (G.neighborFinset y)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree y)
  have hL (y : Fin 67) : ordinaryContacts G (lows H) y ≤ 15 := by
    have := degree_partition G H y
    have := hD y
    omega
  apply original_grade_seven_impossible ctx hH hAlpha
  apply grade_seven_cap_of_retained_root_exclusions ctx hAlpha hGrade
  · intro J hJ hLoc hJ9 x hx hKeep hRetain
    exact RankTenLowDegreeLuna.nine_root_seven_impossible ctx hH hAlpha hHigh
      (fun y _ => hD y) (fun y hy => hSp y (mem_inter.mp hy).2)
      (fun y _ => hL y) (fun y hy => hRow y (mem_inter.mp hy).2)
      (fun y hy => hDegreeRow y (mem_inter.mp hy).2) hJ hLoc hJ9 hx hKeep hRetain
  · intro J hJ hLoc hJ10 x hx hKeep
    exact RankTenLowDegreeLuna.ten_root_six_impossible ctx hH hAlpha hHigh hGrade
      (fun y hy => hSp y (mem_inter.mp hy).2) (fun y _ => hL y)
      (fun y hy => hRow y (mem_inter.mp hy).2) hJ hLoc hJ10 hx hKeep

theorem thirteen_high_rank_ten_has_grade_at_least_eight {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hCount : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10) :
    ∃ x, 8 ≤ bareDegree G x := by
  let H := (univ : Finset (Fin 67)).filter (fun y => 6 ≤ bareDegree G y)
  have hH : H.card = 13 := hCount
  have hLow (y : Fin 67) (hy : y ∉ H) : bareDegree G y ≤ 5 := by
    by_contra! hb
    exact hy (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (y : Fin 67) (_ : y ∈ H) : spokes G H y ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow y
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  by_contra! hSmall
  exact original_grade_seven_impossible ctx hH hAlpha (fun y _ => by have := hSmall y; omega)

#print axioms grade_eight_impossible_of_vertex_bounds
#print axioms thirteen_high_rank_ten_has_grade_at_least_eight
end Erdos151.Order67.RankTenJoint
