import Order67FourFiveRootWidthDensity
import Order67FourFiveWidth19D3Block0
import Order67ResidualFourteenTripleCertificate
import Order67ResidualRootDensityStronger

/-! Minimum-degree restrictions for sparse eighteen-vertex (4,5) graphs. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private abbrev eighteenDegreeFourObstructions : Array (FourFiveWidthObstruction 4) := #[
  .width ⟨3, [(1, {0, 1, 2}), (1, {0, 1, 3}), (1, {0, 2, 3}), (1, {1, 2, 3})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 2}), (1, {1, 3})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩]

private theorem eighteen_degree_three_checked : ∀ i : Fin 3,
    let neighbors := atlasLevel3Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 14 3 (fourFiveRootWidthBudget 3 41 48 neighbors)
      neighbors (widthObstructions19_3_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

private theorem eighteen_degree_four_checked : ∀ i : Fin 7,
    let neighbors := atlasLevel4Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 13 4 (fourFiveRootWidthBudget 4 33 48 neighbors)
      neighbors (eighteenDegreeFourObstructions[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

open Classical in
theorem four_five_eighteen_sparse_degree_ge_two {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 52) (x : Fin 18) :
    2 ≤ G.degree x := by
  have hSide : (Gᶜ.neighborFinset x).card = 17 - G.degree x := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hPart := residual_root_edge_partition G x
  dsimp only at hPart
  by_contra! hSmall
  interval_cases hd : G.degree x
  · have hS : (Gᶜ.neighborFinset x).card = 17 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc x hS (fun _ _ => four_four_seventeen_coarse_floor)
    omega
  · have hS : (Gᶜ.neighborFinset x).card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc x hS (fun _ _ => four_four_sixteen_coarse_floor)
    omega

open Classical in
theorem four_five_eighteen_sparse_degree_ge_five {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 48) (x : Fin 18) :
    5 ≤ G.degree x := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 18)) (fun y => G.degree y) univ_nonempty
  have hMin (y : Fin 18) := hv y (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 17 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hPart := residual_root_edge_partition G v
  dsimp only at hPart
  by_contra! hSmall
  have hLow := four_five_eighteen_sparse_degree_ge_two hG hGc (by omega) v
  have hHigh : G.degree v ≤ 4 := by have h := hMin x; omega
  interval_cases hd : G.degree v
  · have hS : (Gᶜ.neighborFinset v).card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_fifteen_edges_ge_48)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 14 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_fourteen_edges_ge_41)
    exact four_five_root_width_budget_impossible (limit := 48) hG hGc v hd
      (fun y => by have h := hMin y; omega) hS hE hEdges atlasLevel3Rows atlasEightCover3
      (fun i => ⟨_, eighteen_degree_three_checked i⟩)
  · have hS : (Gᶜ.neighborFinset v).card = 13 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_thirteen_edges_ge_33)
    exact four_five_root_width_budget_impossible (limit := 48) hG hGc v hd
      (fun y => by have h := hMin y; omega) hS hE hEdges atlasLevel4Rows atlasEightCover4
      (fun i => ⟨_, eighteen_degree_four_checked i⟩)

end Erdos151.Order67
