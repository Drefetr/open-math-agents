import Order67FourFiveTwentyTwoTightRoot

/-! Width obstructions for the seven dense links at order 22 and size 83. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private def twentyTwoDenseLinkObstruction (i : Fin 107) : FourFiveWidthObstruction 7 :=
  match i.val with
  | 56 => .width ⟨1, [(1, {0}), (1, {1, 5, 6}), (1, {2, 3, 4})], #[]⟩
  | 77 => .width ⟨1, [(1, {0, 5, 6}), (1, {1, 3, 4}), (1, {2})], #[]⟩
  | 95 => .width ⟨1, [(1, {0}), (1, {1, 2, 6}), (1, {3, 4, 5})], #[]⟩
  | 102 => .width ⟨1, [(1, {0, 4, 5}), (1, {1}), (1, {2, 3, 6})], #[]⟩
  | 104 => .width ⟨1, [(1, {0}), (1, {1, 5, 6}), (1, {2, 3, 4})], #[]⟩
  | 106 => .width ⟨1, [(1, {0, 2, 3}), (1, {1}), (1, {4, 5, 6})], #[]⟩
  | _ => .independent {0, 1, 2, 3, 4}

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem twenty_two_dense_link_obstructions_checked : ∀ i : Fin 107,
    let near := atlasLevel7Rows[i.val]?.getD #[]
    10 ≤ (atlasGraphOfRows (n := 7) near).edgeFinset.card →
    fourFiveWidthObstructionCheck 14 7 (fourFiveRootWidthBudget 7 41 83 near) near
      (twentyTwoDenseLinkObstruction i) = true := by
  decide +kernel

open Classical in
theorem four_five_twenty_two_edge83_neighbor_degree_sum_le_51 {G : SimpleGraph (Fin 22)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card = 83) {v : Fin 22} (hv : G.degree v = 7) :
    (∑ x ∈ G.neighborFinset v, G.degree x) ≤ 51 := by
  have hS : (Gᶜ.neighborFinset v).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hMin := four_five_twenty_two_edge83_min_degree hG hGc hEdges.le
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_fourteen_edges_ge_41)
  obtain ⟨i, _, _, _, hNE, _, hModel⟩ := four_five_root_width_atlas hG hGc v hv hMin hS hFloor hEdges.le
    atlasLevel7Rows atlasEightCover7
  have hNear : (G.induce (G.neighborFinset v : Set (Fin 22))).edgeFinset.card ≤ 9 := by
    by_contra! hDense
    have hCheck := twenty_two_dense_link_obstructions_checked i (hNE.symm ▸ hDense)
    exact four_five_width_obstruction_excludes hModel _ hCheck
  have hPart := residual_root_edge_partition G v
  have hSum := nine_anchor_root_neighbor_degree_sum (G := G) v
  dsimp only at hPart hSum
  rw [G.card_neighborFinset_eq_degree] at hSum
  omega

end Erdos151.Order67
