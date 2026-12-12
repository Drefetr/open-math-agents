import Order67ThirteenHighTwelveSeventeenUniqueTriangles

/-! In the 41-edge case the three degree-four vertices form a triangle. Every
exterior vertex belongs to a unique triangle, including each of its nonbare edges. -/
namespace Erdos151.Order67.SafeFiveSeventeen
open Finset SimpleGraph
open scoped Classical

variable {B : SimpleGraph (Fin 17)}

theorem forty_one_low_triangle (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41) :
    B.IsNClique 3 (degreeFour B) := by
  have hCount := h.degree_four_count
  refine ⟨?_,by omega⟩
  have hc := AfterIsolation.seventeen_bare_isolated_form_clique h.fourFree
    (D := univ) (fun T _ => h.safe T) (by simp)
  apply hc.subset
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
    (fun z hz => h.degree_four_has_no_bare_edges (mem_filter.mp hx).2 z (mem_filter.mp hz).2))⟩

theorem forty_one_outside_unique_triangle (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41)
    {y : Fin 17} (hy : y ∉ degreeFour B) :
    ∃! T : Finset (Fin 17), B.IsNClique 3 T ∧ y ∈ T := by
  have hT := h.forty_one_low_triangle he
  obtain ⟨v,hv,hn⟩ : ∃ v ∈ degreeFour B, ¬ B.Adj y v := by
    by_contra! hAll
    exact h.fourFree _ (hT.insert hAll)
  have h5 : B.degree y = 5 := (h.degree_four_or_five y).resolve_left
    (fun heq => hy (mem_filter.mpr ⟨mem_univ _,heq⟩))
  exact h.unique_triangle_off_isolate (mem_filter.mp hv).2 (fun hvy => hy (hvy ▸ hv))
    (fun hadj => hn hadj.symm) h5

noncomputable def exteriorTriangle (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41)
    (x : Fin 17) : Finset (Fin 17) :=
  if hx : x ∈ degreeFour B then degreeFour B else (h.forty_one_outside_unique_triangle he hx).exists.choose

theorem exterior_triangle_spec (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41)
    {x : Fin 17} (hx : x ∉ degreeFour B) :
    B.IsNClique 3 (h.exteriorTriangle he x) ∧ x ∈ h.exteriorTriangle he x := by
  simpa only [exteriorTriangle,dif_neg hx] using (h.forty_one_outside_unique_triangle he hx).exists.choose_spec

theorem exterior_triangle_eq (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41)
    {x : Fin 17} (hx : x ∉ degreeFour B) {T : Finset (Fin 17)} (hT : B.IsNClique 3 T) (hxT : x ∈ T) :
    h.exteriorTriangle he x = T :=
  (h.forty_one_outside_unique_triangle he hx).unique (h.exterior_triangle_spec he hx) ⟨hT,hxT⟩

theorem exterior_low_adjacency_iff (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41)
    {x z : Fin 17} (hx : x ∉ degreeFour B) (hz : z ∈ degreeFour B) :
    B.Adj x z ↔ z ∈ h.exteriorTriangle he x := by
  constructor
  · intro hAdj
    obtain ⟨T,ht,hzT,hxT⟩ := triangle_of_nonbare_edge hAdj.symm
      (h.degree_four_has_no_bare_edges (mem_filter.mp hz).2 x)
    rwa [h.exterior_triangle_eq he hx ht hxT]
  · intro hzT
    have ht := h.exterior_triangle_spec he hx
    exact ht.1.1 ht.2 hzT (fun heq => hx (heq ▸ hz))

theorem exterior_zero_closed (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41)
    {x : Fin 17} (hx : x ∉ degreeFour B) (hZero : ∀ z ∈ degreeFour B, ¬ B.Adj x z)
    {y : Fin 17} (hyT : y ∈ h.exteriorTriangle he x) :
    y ∉ degreeFour B ∧ (∀ z ∈ degreeFour B, ¬ B.Adj y z) ∧ h.exteriorTriangle he y = h.exteriorTriangle he x := by
  have hDis (z : Fin 17) (hz : z ∈ degreeFour B) : z ∉ h.exteriorTriangle he x :=
    fun hzT => hZero z hz ((h.exterior_low_adjacency_iff he hx hz).mpr hzT)
  have hy : y ∉ degreeFour B := fun hy => hDis _ hy hyT
  have hEq := h.exterior_triangle_eq he hy (h.exterior_triangle_spec he hx).1 hyT
  refine ⟨hy,?_,hEq⟩
  intro z hz hadj
  have hzT := (h.exterior_low_adjacency_iff he hy hz).mp hadj
  exact hDis _ hz (hEq ▸ hzT)

#print axioms forty_one_low_triangle
#print axioms forty_one_outside_unique_triangle
#print axioms exterior_low_adjacency_iff
#print axioms exterior_zero_closed
end Erdos151.Order67.SafeFiveSeventeen
