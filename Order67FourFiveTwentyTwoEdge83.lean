import Order67FourFiveClosedDegree
import Order67FourFiveTwentyTwoEdge82
import Order67FourFiveTwentyTwoEdge83Width
import Order67FourFiveTwentyTwoLowNeighbors

/-! The remaining 83-edge graphs of order 22 have minimum degree seven. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem twenty_two_edge83_mixed_six_root {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 83)
    (hMin : ∀ x, 6 ≤ G.degree x) {x y : Fin 22} (hx : G.degree x = 6) (hxy : G.Adj x y)
    (hy : 7 ≤ G.degree y) :
    G.degree y = 7 ∧ ((G.neighborFinset x).filter (G.Adj y)).card = 3 ∧
      ∀ z, G.Adj x z → z ≠ y → G.degree z = 6 := by
  have hS : (Gᶜ.neighborFinset x).card = 15 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc x hS
    (fun _ _ => residual_fifteen_edges_ge_50)
  obtain ⟨i, eN, w, hN, _, hDegrees, hAdj, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc x hx hMin hS hFloor hEdges atlasLevel6Rows atlasEightCover6
  have hY : y ∈ univ.map eN := hN.symm ▸ (G.mem_neighborFinset x y).mpr hxy
  obtain ⟨j, _, rfl⟩ := mem_map.mp hY
  change ∀ k, G.degree (eN k) = 1 + residualRootNeighborDegree 6 (atlasLevel6Rows[i.val]?.getD #[]) k.val + w k at hDegrees
  rcases twenty_two_edge83_degree_six_pattern i w hModel with hAll | ⟨k, hNear, hPattern⟩
  · have h := (hDegrees j).trans (hAll j)
    omega
  have hjk : j = k := by
    by_contra hne
    have h := (hDegrees j).trans (hPattern j)
    rw [if_neg hne] at h
    omega
  subst k
  refine ⟨(hDegrees j).trans ((hPattern j).trans (if_pos rfl)), ?_, ?_⟩
  · rw [residual_labeled_filter_card eN _ hN, ← hNear, residual_root_neighbor_degree_count,
      ← (atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[])).card_neighborFinset_eq_degree]
    congr 1
    ext a
    simpa only [mem_filter, mem_univ, true_and, mem_neighborFinset] using hAdj j a
  · intro z hxz hne
    have hz : z ∈ univ.map eN := hN.symm ▸ (G.mem_neighborFinset x z).mpr hxz
    obtain ⟨k, _, rfl⟩ := mem_map.mp hz
    exact (hDegrees k).trans ((hPattern k).trans (if_neg (fun h => hne (congrArg eN h))))

open Classical in
theorem four_five_twenty_two_edge83_min_degree {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 83)
    (v : Fin 22) : 7 ≤ G.degree v := by
  have hMin := sparse_twenty_two_min_degree_ge_six_at_85 hG hGc (hEdges.trans (by decide))
  have hClosed (x : Fin 22) (hx : G.degree x = 6) (y : Fin 22) (hxy : G.Adj x y) : G.degree y = 6 := by
    by_contra hne
    have hy : 7 ≤ G.degree y := by have := hMin y; omega
    have hRoot := twenty_two_edge83_mixed_six_root hG hGc hEdges hMin hx hxy hy
    let D := (G.neighborFinset y).filter fun a => G.degree a = 6
    refine four_five_twenty_two_no_cubic_low_neighbors hG hGc hRoot.1 D (filter_subset _ _)
      ⟨x, mem_filter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hx⟩⟩
      (fun _ hz => (mem_filter.mp hz).2) ?_
    intro z hz
    obtain ⟨hzN, hz6⟩ := mem_filter.mp hz
    have hzy := ((G.mem_neighborFinset y z).mp hzN).symm
    have h := twenty_two_edge83_mixed_six_root hG hGc hEdges hMin hz6 hzy hy
    have hEq : D.filter (G.Adj z) = (G.neighborFinset z).filter (G.Adj y) := by
      ext a
      simp only [D, mem_filter, mem_neighborFinset]
      constructor
      · exact fun h => ⟨h.2, h.1.1⟩
      · intro ha
        exact ⟨⟨ha.2, h.2.2 a ha.1 ha.2.ne.symm⟩, ha.1⟩
    rw [hEq, h.2.1]
  by_contra! hSmall
  have hv : G.degree v = 6 := by have := hMin v; omega
  have hRegular := four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide) hMin hv hClosed
  have hSum := G.sum_degrees_eq_twice_card_edges
  simp only [hRegular, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hSum
  have hFloor := residual_twenty_two_edges_ge_83 hG hGc
  omega

end Erdos151.Order67
