import Order67G11NineteenColourCost
import Order67G11Colour
import Order67G11RootSums

/-! The non-neighbours of a vertex in either triangle-free comparison
have independence at most twelve. Sum their edge floors separately in
the two comparisons, retaining the degree at each original vertex. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph TriangleFloor Residual RootedColoring Generalisation12.Luna
open scoped Classical

theorem deficiency_nonneg {floors : List Nat} (covered : Scalar.Covers (Feasible 12) floors)
    (G : SimpleGraph (Fin 67)) (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin 67), G.IsIndepSet T → T.card ≤ 13) :
    0 ≤ ∑ v, deficiency floors (G.degree v) := by
  let D (x : Fin 67) : Int := G.degree x
  let F (x : Fin 67) : Int := Int.ofNat ((floors[66-G.degree x]?).getD 0)
  have atRoot (v : Fin 67) :
      (∑ y ∈ G.neighborFinset v, D y) + F v ≤ (G.edgeFinset.card : Int) := by
    obtain ⟨E, hf, eq⟩ := physical_degree_deletion (s := 12) G ht hc v
    obtain ⟨m, hm, hme⟩ := covered hf
    change floors[66-G.degree v]? = some m at hm
    have h : (∑ y ∈ G.neighborFinset v, G.degree y) + m ≤ G.edgeFinset.card := by omega
    simp only [D,F,hm,Option.getD_some,Int.ofNat_eq_natCast]
    exact_mod_cast h
  have total := sum_le_sum (s := univ) (fun v _ => atRoot v)
  rw [sum_add_distrib,sum_neighbor_deficit_eq_degree_weighted_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at total
  have hand : (∑ v, D v) = 2*(G.edgeFinset.card : Int) := by
    simp only [D]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  change 0 ≤ ∑ v, (67*D v - 2*(D v*D v) - 2*F v)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,hand]
  unfold D at *
  omega

theorem colour_deficiency {floors : List Nat} (covered : Scalar.Covers (Feasible 12) floors)
    (G : SimpleGraph (Fin 67))
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    ∃ x : Fin 67 → Nat, (∀ v, bareDegree G v ≤ x v ∧ x v ≤ G.degree v) ∧
      0 ≤ ∑ v, doubleDeficiency floors (G.degree v) (bareDegree G v) (x v) := by
  rw [marked_original_eq_nonbare] at good
  obtain ⟨c, hc⟩ := good
  let e := Function.Embedding.refl (Fin 67)
  let J := comparisonGraph G e c hc.1
  have ind (b : Bool) (T : Finset (Fin 67)) (hi : (J b).IsIndepSet T) : T.card ≤ 13 := by
    have safe := ambientSafe_of_comparison_indep G e c hc b T hi
    apply cap
    constructor
    · intro x hx y hy z hz h
      exact safe.2 hx hy hz h.1 h.2.2 h.2.1.symm
    · intro x hx y hy h
      exact safe.1 hx hy ⟨h.1,fun ⟨w,hxw,hyw⟩ => h.2 ⟨w,hxw.symm,hyw.symm⟩⟩
  have le (b : Bool) (v : Fin 67) : (J b).degree v ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    refine card_le_card ?_
    intro x hx
    exact (G.mem_neighborFinset _ _).mpr
      (comparisonGraph_le G e c hc.1 b (((J b).mem_neighborFinset _ _).mp hx))
  have eq (v : Fin 67) : (J true).degree v + (J false).degree v = G.degree v + bareDegree G v := by
    have a := comparison_degrees_add_nonbare G e c hc.1 v
    have b : (nonbareGraph G e).degree v = G.degree v - bareDegree G v := by
      unfold e
      rw [← marked_original_eq_nonbare,← markedDegree_eq_markedGraph_degree,marked_degree_eq]
    have h : (G.comap e).degree v = G.degree v := rfl
    change (J true).degree v + (J false).degree v + _ = _ at a
    have := original_partition G v
    omega
  refine ⟨fun v => (J true).degree v,?_,?_⟩
  · intro v
    change bareDegree G v ≤ (J true).degree v ∧ _
    have hv := eq v
    have hl := le false v
    exact ⟨by omega,le true v⟩
  · have both (b : Bool) := deficiency_nonneg covered (J b)
      (comparisonGraph_cliqueFree G e c hc b) (ind b)
    have h := add_nonneg (both true) (both false)
    rw [← sum_add_distrib] at h
    refine h.trans_eq (sum_congr rfl fun v _ => ?_)
    unfold doubleDeficiency
    rw [← eq v,Nat.add_sub_cancel_left]

#print axioms deficiency_nonneg
#print axioms colour_deficiency
end Erdos151.Order67.G11
