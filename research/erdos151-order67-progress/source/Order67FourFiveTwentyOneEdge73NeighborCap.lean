import Order67FourFiveTwentyOneTight
import Order67NineAnchorDensitySixteen

/-! Dense six-vertex links are impossible at order 21 and size 73. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private def twentyOneDenseLinkObstruction (i : Fin 38) : FourFiveWidthObstruction 6 :=
  match i.val with
  | 23 | 24 | 25 => .width ⟨1, [(1, {0,4,5}), (1, {1,2,3})], #[]⟩
  | 31 => .width ⟨1, [(1, {0,2,5}), (1, {1,3,4})], #[]⟩
  | 32 | 37 => .width ⟨1, [(1, {0,2,3}), (1, {1}), (1, {4,5})], #[]⟩
  | 36 => .width ⟨1, [(1, {0}), (1, {1,2,3}), (1, {4,5})], #[]⟩
  | _ => .independent {0,1,2,3,4}

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem twenty_one_dense_link_obstructions_checked : ∀ i : Fin 38,
    let near := atlasLevel6Rows[i.val]?.getD #[]
    7 ≤ (atlasGraphOfRows (n := 6) near).edgeFinset.card →
    fourFiveWidthObstructionCheck 14 6 (fourFiveRootWidthBudget 6 41 73 near) near
      (twentyOneDenseLinkObstruction i) = true := by
  decide +kernel

open Classical in
theorem four_five_twenty_one_edge73_neighbor_degree_sum_le_38 {G : SimpleGraph (Fin 21)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card = 73) {v : Fin 21} (hv : G.degree v = 6) :
    (∑ x ∈ G.neighborFinset v, G.degree x) ≤ 38 := by
  have hS : (Gᶜ.neighborFinset v).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hMin := sparse_twenty_one_min_degree_ge_six hG hGc (by omega)
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_fourteen_edges_ge_41)
  obtain ⟨i, _, _, _, hNE, _, hModel⟩ := four_five_root_width_atlas hG hGc v hv hMin hS hFloor hEdges.le
    atlasLevel6Rows atlasEightCover6
  have hNear : (G.induce (G.neighborFinset v : Set (Fin 21))).edgeFinset.card ≤ 6 := by
    by_contra! hDense
    have hCheck := twenty_one_dense_link_obstructions_checked i (hNE.symm ▸ hDense)
    exact four_five_width_obstruction_excludes hModel _ hCheck
  have hPart := residual_root_edge_partition G v
  have hSum := nine_anchor_root_neighbor_degree_sum (G := G) v
  dsimp only at hPart hSum
  rw [G.card_neighborFinset_eq_degree] at hSum
  omega

end Erdos151.Order67
