import Order67ThirteenHighTwelveNoPSixNoBareMixedIsolation
import Order67ThirteenHighTwelveNoPSixNoMixedIsolationStarImpossible
import Order67ThirteenHighTwelveNoPSixNoMixedIsolationHoldersFinish

/-! An actual count-six counterexample must contain a bare mixed edge. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_has_bare_mixed_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun x => spokes G H x = 8).card = 6) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    ∃ x ∈ X, ∃ u ∈ U, Bare G x u := by
  intro U X
  by_contra! hNo
  have hIsolated := rank_twelve_no_p_six_isolated_of_no_bare_mixed ctx hH hAlpha hP h6 hNo
  have hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v :=
    fun u hu h8 => hIsolated u (mem_filter.mpr ⟨hu,h8⟩)
  have hGrade (x : Fin 67) : bareDegree G x ≤ 9 := by
    by_cases hx : x ∈ H
    · have hb := rank_twelve_no_p_six_global_grade_cap_round4 ctx hH hAlpha hP h6 x
      by_contra! hn
      exact ThirteenHighThirteen.rank_twelve_no_p_six_isolated_no_grade_ten
        ctx hH hAlpha hP h6 hIso hx (by omega)
    · exact (ctx.lowGrade x hx).trans (by decide)
  exact ThirteenHighThirteen.rank_twelve_no_p_six_isolated_grade_nine_impossible
    ctx hH hAlpha hP h6 hIso hGrade

#print axioms rank_twelve_no_p_six_has_bare_mixed_edge
end Erdos151.Order67
