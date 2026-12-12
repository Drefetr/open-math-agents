import Order67ThirteenHighTwelveSeventeenUniqueTriangles

/-! Canonical unique triangles for the twelve nonneighbours of the 42-edge root. -/
namespace Erdos151.Order67.SafeFiveSeventeen
open Finset SimpleGraph
open scoped Classical
variable {B : SimpleGraph (Fin 17)}

theorem forty_two_exterior_degree_five (h : SafeFiveSeventeen B)
    (he : B.edgeFinset.card = 42) {v y : Fin 17} (hv : B.degree v = 4)
    (hy : y ∈ Bᶜ.neighborFinset v) : B.degree y = 5 := by
  have hCount := h.degree_four_count
  have hOne : (degreeFour B).card = 1 := by omega
  have hvMem : v ∈ degreeFour B := mem_filter.mpr ⟨mem_univ _,hv⟩
  have hSing : ({v} : Finset (Fin 17)) = degreeFour B :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hvMem) (by simp [hOne])
  have hNe : v ≠ y := ((B.compl_adj _ _).mp ((Bᶜ.mem_neighborFinset _ _).mp hy)).1
  have hyNot : B.degree y ≠ 4 := by
    intro hy4
    have hyMem : y ∈ degreeFour B := mem_filter.mpr ⟨mem_univ _,hy4⟩
    rw [← hSing] at hyMem
    exact hNe (mem_singleton.mp hyMem).symm
  exact (h.degree_four_or_five y).resolve_left hyNot

theorem forty_two_exterior_unique_triangle (h : SafeFiveSeventeen B)
    (he : B.edgeFinset.card = 42) {v y : Fin 17} (hv : B.degree v = 4)
    (hy : y ∈ Bᶜ.neighborFinset v) :
    ∃! T : Finset (Fin 17), B.IsNClique 3 T ∧ y ∈ T := by
  have hComp := (B.compl_adj _ _).mp ((Bᶜ.mem_neighborFinset _ _).mp hy)
  exact h.unique_triangle_off_isolate hv hComp.1 hComp.2 (h.forty_two_exterior_degree_five he hv hy)

noncomputable def fortyTwoExteriorTriangle (h : SafeFiveSeventeen B)
    (he : B.edgeFinset.card = 42) (v : Fin 17) (hv : B.degree v = 4) (y : Fin 17) : Finset (Fin 17) :=
  if hy : y ∈ Bᶜ.neighborFinset v then (h.forty_two_exterior_unique_triangle he hv hy).exists.choose else ∅

theorem forty_two_exterior_triangle_spec (h : SafeFiveSeventeen B)
    (he : B.edgeFinset.card = 42) {v y : Fin 17} (hv : B.degree v = 4)
    (hy : y ∈ Bᶜ.neighborFinset v) :
    B.IsNClique 3 (h.fortyTwoExteriorTriangle he v hv y) ∧ y ∈ h.fortyTwoExteriorTriangle he v hv y := by
  simpa only [fortyTwoExteriorTriangle,dif_pos hy] using (h.forty_two_exterior_unique_triangle he hv hy).exists.choose_spec

theorem forty_two_exterior_triangle_unique (h : SafeFiveSeventeen B)
    (he : B.edgeFinset.card = 42) {v y : Fin 17} (hv : B.degree v = 4)
    (hy : y ∈ Bᶜ.neighborFinset v) {T : Finset (Fin 17)} (hT : B.IsNClique 3 T) (hyT : y ∈ T) :
    T = h.fortyTwoExteriorTriangle he v hv y := by
  exact ((h.forty_two_exterior_unique_triangle he hv hy).unique
    (h.forty_two_exterior_triangle_spec he hv hy) ⟨hT,hyT⟩).symm

theorem forty_two_exterior_triangle_cover (h : SafeFiveSeventeen B)
    (he : B.edgeFinset.card = 42) {v y : Fin 17} (hv : B.degree v = 4)
    (hy : y ∈ Bᶜ.neighborFinset v) :
    h.fortyTwoExteriorTriangle he v hv y ⊆ Bᶜ.neighborFinset v ∪ B.neighborFinset v := by
  intro z hz
  have hComp := (B.compl_adj _ _).mp ((Bᶜ.mem_neighborFinset _ _).mp hy)
  have hzNe : v ≠ z := by
    intro heq
    subst z
    have hyT := (h.forty_two_exterior_triangle_spec he hv hy).2
    have hClique := (h.forty_two_exterior_triangle_spec he hv hy).1.1
    exact hComp.2 (hClique hyT hz hComp.1.symm).symm
  by_cases hAdj : B.Adj v z
  · exact mem_union_right _ ((B.mem_neighborFinset _ _).mpr hAdj)
  · exact mem_union_left _ ((Bᶜ.mem_neighborFinset _ _).mpr ((B.compl_adj _ _).mpr ⟨hzNe,hAdj⟩))

#print axioms forty_two_exterior_degree_five
#print axioms forty_two_exterior_unique_triangle
#print axioms forty_two_exterior_triangle_spec
#print axioms forty_two_exterior_triangle_unique
#print axioms forty_two_exterior_triangle_cover
end Erdos151.Order67.SafeFiveSeventeen
