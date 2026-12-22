import Order67ThirteenHighTenExteriorGradeCountTerra
import Order67ThirteenHighTenExteriorRawBudgetTerra

/-! The rank-ten terminal budget with grade counts computed from actual highs. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open scoped Classical

theorem eight_terminal_actual_grade_budget {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    {x y : Fin 67} (ctx : ManyHigh.Context G H) (e : Endpoint G H I)
    (ha : G.indepNum = 10) (hSize : e.J.card = 10) (hWidth : e.width = 4)
    (hxJ : x ∈ e.J) (hxH : x ∈ H) (hx10 : bareDegree G x=10)
    (hy : y ∈ H.filter (Bare G x))
    (hRetain : bareDegree G y ≤ bareContacts G e.J y + 1) :
    let S := (e.J ∩ H).erase x
    let m := (S.filter fun z => bareDegree G z=10).card
    let j := (S.filter fun z => bareDegree G z=9).card
    m+j ≤ 3 ∧ 20+bareDegree G y+
      (∑ q ∈ (H.filter (Bare G x)).erase y,(bareContacts G e.J q-2)) ≤ 24+2*m+j := by
  intro S m j
  have hW : (e.J ∩ H).card=4 := hWidth
  have hX : x ∈ e.J ∩ H := mem_inter.mpr ⟨hxJ,hxH⟩
  have hg := eight_terminal_selected_high_grades ha hX hx10 hW
  change m+j ≤ 3 ∧ (∑ z ∈ e.J∩H,bareDegree G z) ≤ 34+2*m+j at hg
  exact ⟨hg.1,eight_terminal_raw_charged ctx e hSize hWidth hxJ hy hRetain m j hg.2⟩

#print axioms eight_terminal_actual_grade_budget
end Erdos151.Order67.RankTenJoint
