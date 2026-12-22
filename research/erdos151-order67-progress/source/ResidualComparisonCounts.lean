import ResidualComparison

namespace Erdos151.Residual

open scoped Classical

variable {V W : Type*}

private theorem comparison_sup_eq_residual (G : SimpleGraph W) (emb : V ↪ W)
    (color : V → V → Bool) (hsymm : ∀ a b, color a b = color b a) :
    comparisonGraph G emb color hsymm true ⊔ comparisonGraph G emb color hsymm false =
      G.comap emb := by
  ext a b
  simp only [SimpleGraph.sup_adj, comparisonGraph_adj, nonbareGraph_adj,
    SimpleGraph.comap_adj, ambientBare]
  by_cases hcommon : ∃ w, G.Adj (emb a) w ∧ G.Adj (emb b) w
  · cases color a b <;> simp [hcommon]
  · simp [hcommon]

private theorem comparison_inf_eq_bare (G : SimpleGraph W) (emb : V ↪ W)
    (color : V → V → Bool) (hsymm : ∀ a b, color a b = color b a) :
    comparisonGraph G emb color hsymm true ⊓ comparisonGraph G emb color hsymm false =
      G.comap emb \ nonbareGraph G emb := by
  ext a b
  simp only [SimpleGraph.inf_adj, SimpleGraph.sdiff_adj, comparisonGraph_adj,
    nonbareGraph_adj, SimpleGraph.comap_adj, ambientBare]
  by_cases hcommon : ∃ w, G.Adj (emb a) w ∧ G.Adj (emb b) w
  · cases color a b <;> simp [hcommon]
  · simp [hcommon]

variable [Fintype V]

/-- The union counts each residual edge once, and the intersection contains
precisely the ambient bare edges, which are counted in both comparisons. -/
theorem comparison_edges_add_nonbare (G : SimpleGraph W) (emb : V ↪ W)
    (color : V → V → Bool) (hsymm : ∀ a b, color a b = color b a) :
    (comparisonGraph G emb color hsymm true).edgeFinset.card +
        (comparisonGraph G emb color hsymm false).edgeFinset.card +
        (nonbareGraph G emb).edgeFinset.card = 2 * (G.comap emb).edgeFinset.card := by
  classical
  let blue := comparisonGraph G emb color hsymm true
  let red := comparisonGraph G emb color hsymm false
  have hUnion : blue ⊔ red = G.comap emb := comparison_sup_eq_residual G emb color hsymm
  have hInter : blue ⊓ red = G.comap emb \ nonbareGraph G emb :=
    comparison_inf_eq_bare G emb color hsymm
  have hUnionEdges : blue.edgeFinset ∪ red.edgeFinset = (G.comap emb).edgeFinset := by
    apply Finset.coe_injective
    simp only [Finset.coe_union, SimpleGraph.coe_edgeFinset, ← SimpleGraph.edgeSet_sup, hUnion]
  have hInterEdges : blue.edgeFinset ∩ red.edgeFinset =
      (G.comap emb).edgeFinset \ (nonbareGraph G emb).edgeFinset := by
    apply Finset.coe_injective
    simp only [Finset.coe_inter, Finset.coe_sdiff, SimpleGraph.coe_edgeFinset,
      ← SimpleGraph.edgeSet_inf, ← SimpleGraph.edgeSet_sdiff, hInter]
  have hCount := Finset.card_union_add_card_inter blue.edgeFinset red.edgeFinset
  rw [hUnionEdges, hInterEdges] at hCount
  have hSplit := Finset.card_sdiff_add_card_eq_card
    (SimpleGraph.edgeFinset_mono (nonbareGraph_le G emb))
  change blue.edgeFinset.card + red.edgeFinset.card + (nonbareGraph G emb).edgeFinset.card = _
  omega

/-- A bare neighbor appears in both comparison graphs, and a nonbare
neighbor appears in its color's comparison and in the nonbare graph. -/
theorem comparison_degrees_add_nonbare (G : SimpleGraph W) (emb : V ↪ W)
    (color : V → V → Bool) (hsymm : ∀ a b, color a b = color b a) (root : V) :
    (comparisonGraph G emb color hsymm true).degree root +
        (comparisonGraph G emb color hsymm false).degree root +
        (nonbareGraph G emb).degree root = 2 * (G.comap emb).degree root := by
  classical
  let blue := comparisonGraph G emb color hsymm true
  let red := comparisonGraph G emb color hsymm false
  let residual := G.comap emb
  let nonbare := nonbareGraph G emb
  have hUnion : blue ⊔ red = residual := comparison_sup_eq_residual G emb color hsymm
  have hInter : blue ⊓ red = residual \ nonbare := comparison_inf_eq_bare G emb color hsymm
  have hUnionNeighbors : blue.neighborFinset root ∪ red.neighborFinset root =
      residual.neighborFinset root := by
    apply Finset.coe_injective
    simp only [Finset.coe_union, SimpleGraph.coe_neighborFinset, ← SimpleGraph.neighborSet_sup, hUnion]
  have hInterNeighbors : blue.neighborFinset root ∩ red.neighborFinset root =
      residual.neighborFinset root \ nonbare.neighborFinset root := by
    apply Finset.coe_injective
    simp only [Finset.coe_inter, Finset.coe_sdiff, SimpleGraph.coe_neighborFinset,
      ← SimpleGraph.neighborSet_inf, ← SimpleGraph.neighborSet_sdiff, hInter]
  have hCount := Finset.card_union_add_card_inter (blue.neighborFinset root) (red.neighborFinset root)
  rw [hUnionNeighbors, hInterNeighbors] at hCount
  have hSubset : nonbare.neighborFinset root ⊆ residual.neighborFinset root := by
    intro x hx
    exact (residual.mem_neighborFinset root x).mpr
      (nonbareGraph_le G emb ((nonbare.mem_neighborFinset root x).mp hx))
  have hSplit := Finset.card_sdiff_add_card_eq_card hSubset
  change (blue.neighborFinset root).card + (red.neighborFinset root).card +
    (nonbare.neighborFinset root).card = 2 * (residual.neighborFinset root).card
  omega

/-- Prescribing blue on the nonbare spokes at a root leaves exactly its
ambient bare neighbors in the red comparison. -/
theorem comparison_degree_eq_bare_of_root_blue (G : SimpleGraph W) (emb : V ↪ W)
    (color : V → V → Bool) (hsymm : ∀ a b, color a b = color b a) (root : V)
    [Fintype ((comparisonGraph G emb color hsymm false).neighborSet root)]
    (hroot : ∀ x, (nonbareGraph G emb).Adj root x → color root x = true) :
    (comparisonGraph G emb color hsymm false).degree root =
      (Finset.univ.filter fun x => ambientBare G (emb root) (emb x)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    comparisonGraph_adj]
  constructor
  · rintro (hBare | ⟨hNonbare, hRed⟩)
    · exact hBare
    · cases (hroot x hNonbare).symm.trans hRed
  · exact Or.inl

/-- Restriction to the residual cannot increase the number of ambient bare
neighbors of its root. -/
theorem residual_bare_count_le_ambient [Fintype W] (G : SimpleGraph W) (emb : V ↪ W)
    (root : V) :
    (Finset.univ.filter fun x => ambientBare G (emb root) (emb x)).card ≤
      (Finset.univ.filter fun x => ambientBare G (emb root) x).card := by
  classical
  rw [← Finset.card_map emb]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩

/-- The ambient bare spokes and the core spokes at a vertex are disjoint
when every core spoke is ambient nonbare. -/
theorem ambient_bare_count_add_core_degree_le [Fintype W] (G core : SimpleGraph W)
    (root : W) [Fintype (G.neighborSet root)] [Fintype (core.neighborSet root)]
    (hsub : core ≤ G) (hcore : ∀ x, core.Adj root x → ∃ w, G.Adj root w ∧ G.Adj x w) :
    (Finset.univ.filter fun x => ambientBare G root x).card + core.degree root ≤ G.degree root := by
  classical
  let bare := Finset.univ.filter fun x => ambientBare G root x
  have hDisjoint : Disjoint bare (core.neighborFinset root) := by
    refine Finset.disjoint_left.mpr fun x hBare hCore => ?_
    exact (Finset.mem_filter.mp hBare).2.2 (hcore x ((core.mem_neighborFinset root x).mp hCore))
  have hSubset : bare ∪ core.neighborFinset root ⊆ G.neighborFinset root := by
    intro x hx
    apply (G.mem_neighborFinset root x).mpr
    rcases Finset.mem_union.mp hx with hBare | hCore
    · exact (Finset.mem_filter.mp hBare).2.1
    · exact hsub ((core.mem_neighborFinset root x).mp hCore)
  have hCount := Finset.card_le_card hSubset
  rwa [Finset.card_union_of_disjoint hDisjoint, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree] at hCount

end Erdos151.Residual
