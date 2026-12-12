import Order67ThirteenHighTwelveFortyTwoExteriorTriangles
import Order67ThirteenHighTwelveFortyTwoRingNonbareCross
import Order67ThirteenHighTwelveTwelveUniqueTrianglesNoMixed
import Order67ThirteenHighTwelveCoherentTwelveTriplesFourFibres
import Order67ThirteenHighTwelveFourTriplesTwentySixEdges

/-! A 42-edge safe-five seventeen-vertex graph cannot exist. -/
namespace Erdos151.Order67.SafeFiveSeventeen
open Finset SimpleGraph
open AfterIsolation
open scoped Classical
variable {B : SimpleGraph (Fin 17)}

theorem forty_two_edges_impossible (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 42) : False := by
  have hCount := h.degree_four_count
  have hOne : (degreeFour B).card = 1 := by omega
  obtain ⟨v,hvMem⟩ := card_pos.mp (show 0 < (degreeFour B).card by omega)
  have hv : B.degree v = 4 := (mem_filter.mp hvMem).2
  let N := B.neighborFinset v
  let Y := Bᶜ.neighborFinset v
  let f := h.fortyTwoExteriorTriangle he v hv
  obtain ⟨hY,hEdges,hOrd,hMap⟩ := h.forty_two_degree_four_ring he hv
  have hYN : Disjoint Y N := Finset.disjoint_left.mpr (by
    intro z hzY hzN
    have hn := ((B.compl_adj _ _).mp ((Bᶜ.mem_neighborFinset _ _).mp hzY)).2
    exact hn ((B.mem_neighborFinset _ _).mp hzN))
  have hCross := h.forty_two_ring_nonbare_cross_at_most_two he hv
  have hTri (y : Fin 17) (hy : y ∈ Y) : B.IsNClique 3 (f y) ∧ y ∈ f y :=
    h.forty_two_exterior_triangle_spec he hv hy
  have hUnique (y : Fin 17) (hy : y ∈ Y) (T : Finset (Fin 17)) (hT : B.IsNClique 3 T)
      (hyT : y ∈ T) : T = f y := h.forty_two_exterior_triangle_unique he hv hy hT hyT
  have hCover (y : Fin 17) (hy : y ∈ Y) : f y ⊆ Y ∪ N :=
    h.forty_two_exterior_triangle_cover he hv hy
  have hNoMixed : ∀ y ∈ Y, f y ⊆ Y :=
    twelve_unique_triangles_no_mixed_of_cross_budget Y N hY hYN f hTri hUnique hCover hCross
  have hCoh (x : Fin 17) (hx : x ∈ Y) (y : Fin 17) (hy : y ∈ f x) : f y = f x := by
    have hyY := hNoMixed x hx hy
    exact (hUnique y hyY (f x) (hTri x hx).1 hy).symm
  obtain ⟨R,hRcard,hRdis,hRrepr,hRcover⟩ := coherent_twelve_triples_four_fibres Y hY f
    (fun x hx => (hTri x hx).2) hNoMixed (fun x hx => (hTri x hx).1.2) hCoh
  have hRsub (i : Fin 4) : R i ⊆ Y := by
    obtain ⟨x,hx,heq⟩ := hRrepr i
    rw [heq]
    exact hNoMixed x hx
  have hRtri (i : Fin 4) : B.IsNClique 3 (R i) := by
    obtain ⟨x,hx,heq⟩ := hRrepr i
    rw [heq]
    exact (hTri x hx).1
  have hYeq : univ.biUnion R = Y := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨i,_,hzi⟩ := mem_biUnion.mp hz
      exact hRsub i hzi
    · intro z hz
      obtain ⟨i,hi⟩ := hRcover z hz
      exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have hCrossMatch (i j : Fin 4) (hij : i ≠ j) (a : Fin 17) (ha : a ∈ R i) :
      ((R j).filter (B.Adj a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    have hbR := (mem_filter.mp hb).1
    have hcR := (mem_filter.mp hc).1
    have hab := (mem_filter.mp hb).2
    have hac := (mem_filter.mp hc).2
    by_contra hbc
    have hbcAdj : B.Adj b c := (hRtri j).1 hbR hcR hbc
    have hT : B.IsNClique 3 ({a,b,c} : Finset (Fin 17)) :=
      is3Clique_iff.mpr ⟨a,b,c,hab,hac,hbcAdj,rfl⟩
    have hbY := hRsub j hbR
    have hEq1 : ({a,b,c} : Finset (Fin 17)) = f b := hUnique b hbY _ hT (by simp)
    have hEq2 : R j = f b := hUnique b hbY _ (hRtri j) hbR
    have haRj : a ∈ R j := hEq2.symm ▸ (hEq1 ▸ mem_insert_self a ({b,c} : Finset (Fin 17)))
    exact (Finset.disjoint_left.mp (hRdis i j hij) ha) haRj
  obtain ⟨T,hTcard,hTind,hTsub⟩ := four_triples_twenty_six_edges_independent_four Y hY R hRcard hRdis
    (fun i => (hRtri i).1) hYeq hCrossMatch hEdges
  have hvOut : v ∉ T := by
    intro hvT
    have hvY := hTsub hvT
    exact ((B.compl_adj _ _).mp ((Bᶜ.mem_neighborFinset _ _).mp hvY)).1 rfl
  have hMiss (y : Fin 17) (hy : y ∈ T) : ¬ B.Adj v y :=
    ((B.compl_adj _ _).mp ((Bᶜ.mem_neighborFinset _ _).mp (hTsub hy))).2
  have hFive : B.IsIndepSet (insert v T : Finset (Fin 17)) := indep_insert_of_misses hTind hMiss
  have hFiveCard : (insert v T).card = 5 := by rw [card_insert_of_notMem hvOut,hTcard]
  have hh := h.independent_le_four hFive
  omega

#print axioms forty_two_edges_impossible
end Erdos151.Order67.SafeFiveSeventeen
