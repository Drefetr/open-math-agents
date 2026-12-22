import Order67FourFiveTwentyFourTight103
import Order67FourFiveTwentyFourEdge103DenseLinks

/-! Width obstructions for the six dense links at order 24 and size 103. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem four_five_twenty_four_edge103_neighbor_degree_sum_le_66 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card = 103) {v : Fin 24} (hv : G.degree v = 8) :
    (∑ x ∈ G.neighborFinset v, G.degree x) ≤ 66 := by
  have hS : (Gᶜ.neighborFinset v).card = 15 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hMin := sparse_twentyfour_min_degree_ge_eight_at_103 hG hGc (by omega) (by omega)
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_fifteen_edges_ge_50)
  obtain ⟨i, _, _, _, hNE, _, hModel⟩ := four_five_root_width_atlas hG hGc v hv hMin hS hFloor hEdges.le
    atlasLevel8Rows atlasEightCover8
  have hNear : (G.induce (G.neighborFinset v : Set (Fin 24))).edgeFinset.card ≤ 13 := by
    by_contra! hDense
    obtain ⟨obstruction, hCheck⟩ := twenty_four_dense_link_obstruction i (hNE.symm ▸ hDense)
    exact four_five_width_obstruction_excludes hModel obstruction hCheck
  have hPart := residual_root_edge_partition G v
  have hSum := nine_anchor_root_neighbor_degree_sum (G := G) v
  dsimp only at hPart hSum
  rw [G.card_neighborFinset_eq_degree] at hSum
  omega

end Erdos151.Order67
