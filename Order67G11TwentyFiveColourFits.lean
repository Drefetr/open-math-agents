import Order67G11PairLeaf
import Order67G11RootSums

/-! The smaller comparison simultaneously prices the degree weights
and the leaf bonus. The high set and the degrees here are the original ones. -/
namespace Erdos151.Order67.G11.TwentyFive.Colour
open Finset SimpleGraph RootedColoring G12 Generalisation12.Luna G11Core
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)

structure Fits (E : Nat) : Prop where
  lower : 326 ≤ E
  weight : Pair.total G .square ≤ Pair.limit 67 E .square
  width : 12*(E : Int) ≤ ∑ v, (3*((G.degree v : Int) + bareDegree G v) -
    leafBonus (G.degree v) (bareDegree G v) (X v).I.card)

theorem comparison (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    ∃ E, Fits G X E := by
  have hb (v : Fin 67) : bareDegree G v ≤ 13 := by
    have deg : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have := original_partition G v
    omega
  have hu : ∃ c, GoodEdgeColoring
      ((markedGraph (labelOriginal G)).induce (↑(univ : Finset (Fin 67)) : Set (Fin 67))) c := by
    obtain ⟨c,hc⟩ := good
    exact ⟨(fun u v => c u.val v.val),fun u v => hc.1 u.val v.val,
      fun a b d => hc.2 a.val b.val d.val⟩
  obtain ⟨E,⟨feas,weight⟩,pay⟩ := Pair.leaf_fits G univ (subset_univ _) hb (subset_univ _) cap hu
  rw [card_univ,Fintype.card_fin] at feas
  obtain ⟨t,ht,he⟩ := TriangleTwelve.twelve_covered (by decide : 13 ≤ 13) feas
  change some 326 = some t at ht
  refine ⟨E, (Option.some.inj ht).trans_le he, ?_, ?_⟩
  · simpa only [Pair.removed,sdiff_self,bot_eq_empty,sum_empty,mul_zero,add_zero,card_univ,Fintype.card_fin] using weight .square
  rw [residualW_univ] at pay
  have sub := leafWidth_univ G X
  have bound : 12*E + (∑ v, leafBonus (G.degree v) (bareDegree G v) (X v).I.card) ≤
      3*(∑ v, (G.degree v + bareDegree G v)) := by omega
  rw [sum_sub_distrib,le_sub_iff_add_le,← mul_sum]
  exact_mod_cast bound

theorem Fits.square {E : Nat} (fit : Fits G X E) :
    (∑ v, (Pair.Shape.square.weight (bareDegree G v) : Int)) ≤
      (Pair.limit 67 E .square : Int) := by
  rw [← Nat.cast_sum]
  suffices h : (∑ v, Pair.Shape.square.weight (bareDegree G v)) = Pair.total G .square from
    Int.ofNat_le.mpr (h.trans_le fit.weight)
  symm
  apply sum_subset (subset_univ _)
  intro v _ hv
  have hb : bareDegree G v < 6 := by
    apply Nat.lt_of_not_ge
    exact fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  simp [Pair.Shape.weight,show bareDegree G v - 9 = 0 by omega]

#print axioms Fits.square
#print axioms comparison
end Erdos151.Order67.G11.TwentyFive.Colour
