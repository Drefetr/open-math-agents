import Order67G11TwelveClipTwo

/-! Both sides charge the same two anchors. Their private neighbours
are disjoint, and all incidences charged here are marked. This gives
an upper bound in terms of the two outsiders' own bare degrees. -/
namespace Erdos151.Order67.G11.PureAnchor.TwelveClip
open Finset SimpleGraph G12
open scoped Classical
open Generalisation12.Luna

namespace Side
variable {G : SimpleGraph (Fin 67)} {x z v a : Fin 67} {R Q T : Finset (Fin 67)}
    (D : Side G x z v R T)
include D

private theorem loads (E : Side G x v z Q T) (ha : a ∈ T) :
    bareDegree G a + 2 + (R.filter (G.Adj a)).card + (Q.filter (G.Adj a)).card ≤ 13 := by
  have ⟨_,az,av⟩ := D.pair ha
  have zv := D.edge
  have apart : Disjoint R Q := disjoint_left.mpr fun q hr hq =>
    D.guards.avoid D.root zv (D.za.trans D.va.symm).subset hr (E.guards.touch _ hq)
  let U := R.filter (G.Adj a)
  let W := Q.filter (G.Adj a)
  have sep : Disjoint U W := apart.mono (filter_subset _ _) (filter_subset _ _)
  have off : Disjoint ({z,v} : Finset (Fin 67)) (U ∪ W) := by
    refine disjoint_left.mpr ?_
    intro q hq h
    have mem : q ∈ Z G x := (insert_subset D.hz (singleton_subset_iff.mpr D.hv)) hq
    rcases mem_union.mp h with l|r
    · exact D.guards.off mem (mem_filter.mp l).1
    · exact E.guards.off mem (mem_filter.mp r).1
  have keep : {z,v} ∪ (U ∪ W) ⊆ markedNbrs G a := by
    intro q hq
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hq with m|u
    · rcases mem_insert.mp m with rfl|r
      · exact ⟨az,fun b => b.2 ⟨v,av.symm,zv.symm⟩⟩
      obtain rfl := mem_singleton.mp r
      exact ⟨av,fun b => b.2 ⟨z,az.symm,zv⟩⟩
    rcases mem_union.mp u with l|r
    · obtain ⟨hr,aq⟩ := mem_filter.mp l
      exact ⟨aq,fun b => b.2 ⟨z,az.symm,D.guards.touch _ hr⟩⟩
    · obtain ⟨hr,aq⟩ := mem_filter.mp r
      exact ⟨aq,fun b => b.2 ⟨v,av.symm,E.guards.touch _ hr⟩⟩
  have pay := card_le_card keep
  rw [card_union_of_disjoint off,card_union_of_disjoint sep,
    card_eq_two.mpr ⟨z,v,D.ne,rfl⟩] at pay
  have := original_partition G a
  have := D.root.degree a
  change bareDegree G a + 2 + U.card + W.card ≤ 13
  omega

theorem budget (E : Side G x v z Q T) :
    (∑ a ∈ T, bareDegree G a) ≤ 2 + bareDegree G z + bareDegree G v := by
  have bound := sum_le_sum fun a ha => D.loads E (a := a) ha
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,D.anchors] at bound
  have zc := D.demand
  have vc := E.demand
  unfold visits at zc vc
  omega

#print axioms budget
end Side
end Erdos151.Order67.G11.PureAnchor.TwelveClip
