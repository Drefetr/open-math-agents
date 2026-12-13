import Order67ThirteenHighTenSortThreeGradesTerra
import Order67ThirteenHighTenPivotGradeFloorTerra

/-! An actual retained grade-eight pivot orders the three selected high grades. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open scoped Classical

theorem eight_pivot_selected_three_grade_shapes {G : SimpleGraph (Fin 67)}
    {H I : Finset (Fin 67)} {x y : Fin 67} (ctx : ManyHigh.Context G H)
    (e : Endpoint G H I) (ha : G.indepNum=10)
    (hSize : e.J.card=10) (hWidth : e.width=4) (hxJ : x∈e.J) (hxH : x∈H)
    (hx10 : bareDegree G x=10) (hyH : y∈H) (hyOut : y∉e.J)
    (hy8 : bareDegree G y=8) (hRetain : bareDegree G y≤bareContacts G e.J y+1) :
    ∃ a b c, a≠b ∧ a≠c ∧ b≠c ∧ (e.J∩H).erase x={a,b,c} ∧
      ((bareDegree G a=8 ∧ bareDegree G b=10 ∧ bareDegree G c=10) ∨
       (bareDegree G a=9 ∧ bareDegree G b=9 ∧ bareDegree G c=10) ∨
       (bareDegree G a=9 ∧ bareDegree G b=10 ∧ bareDegree G c=10) ∨
       (bareDegree G a=10 ∧ bareDegree G b=10 ∧ bareDegree G c=10)) := by
  let K := e.J∩H
  let S := K.erase x
  have hxK : x∈K := mem_inter.mpr ⟨hxJ,hxH⟩
  have hKc : K.card=4 := hWidth
  have hSc : S.card=3 := by change (K.erase x).card=3; rw [card_erase_of_mem hxK,hKc]
  obtain ⟨a,b,c,hab,hac,hbc,hSet,habg,hbcg⟩ := three_vertices_sort_by_grade S hSc (bareDegree G)
  have hFloor := eight_pivot_terminal_high_grade_floor ctx e hSize hWidth hyH hyOut hy8 hRetain
  change 38≤∑ z∈K,bareDegree G z at hFloor
  have hXnot : x∉S := by simp [S]
  have hKset : insert x S=K := by change insert x (K.erase x)=K; exact insert_erase hxK
  rw [←hKset,sum_insert hXnot,hx10] at hFloor
  have hSsum : (∑ z∈S,bareDegree G z)=bareDegree G a+bareDegree G b+bareDegree G c := by
    rw [hSet]
    simp [hab,hac,hbc,add_assoc]
  rw [hSsum] at hFloor
  have hA := (bare_degree_le_independence_number G a).trans_eq ha
  have hB := (bare_degree_le_independence_number G b).trans_eq ha
  have hC := (bare_degree_le_independence_number G c).trans_eq ha
  refine ⟨a,b,c,hab,hac,hbc,hSet,?_⟩
  exact sorted_three_grade_shapes _ _ _ hA hB hC habg hbcg (by omega)

#print axioms eight_pivot_selected_three_grade_shapes
end Erdos151.Order67.RankTenJoint
