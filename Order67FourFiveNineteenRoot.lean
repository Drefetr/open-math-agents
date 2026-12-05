import Order67FourFiveSparseMiddleDensity
import Order67FourFiveWidth19D3Block0
import Order67ResidualFourteenTripleCertificate
import Order67ResidualFifteenFortyNineTripleCertificate
import Order67ResidualSixteenCheckedCached

/-! Restrictions on minimum-degree roots of sparse nineteen-vertex (4,5) graphs. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private abbrev nineteenDegreeFourObstructions : Array (FourFiveWidthObstruction 4) := #[
  .width ⟨3, [(1, {0, 1, 2}), (1, {0, 1, 3}), (1, {0, 2, 3}), (1, {1, 2, 3})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {2}), (1, {0, 1, 3})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 2}), (1, {1, 3})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩]

private theorem nineteen_degree_three_checked : ∀ i : Fin 3,
    let neighbors := atlasLevel3Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 15 3 (fourFiveRootWidthBudget 3 48 58 neighbors)
      neighbors (widthObstructions19_3_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

private theorem nineteen_degree_four_checked : ∀ i : Fin 7,
    let neighbors := atlasLevel4Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 14 4 (fourFiveRootWidthBudget 4 41 58 neighbors)
      neighbors (nineteenDegreeFourObstructions[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

private theorem nineteen_degree_three_at_61_checked : ∀ i : Fin 3,
    let neighbors := atlasLevel3Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 15 3 (fourFiveRootWidthBudget 3 50 61 neighbors)
      neighbors (widthObstructions19_3_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

open Classical in
theorem four_five_nineteen_min_degree_at_61 {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 61)
    (x : Fin 19) : 4 ≤ G.degree x := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 19)) (fun y => G.degree y) ⟨0, mem_univ _⟩
  have hMin (y : Fin 19) := hv y (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 18 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hSize := clique_free_independence_three_card_le_seventeen (T := Gᶜ.neighborFinset v) hG
    (fun _ hSub hInd => four_five_root_nonneighbors_independence_le_three hGc v hSub hInd)
  have hPart := residual_root_edge_partition G v
  dsimp only at hPart
  by_contra! hSmall
  have hLow : 1 ≤ G.degree v := by omega
  have hHigh : G.degree v ≤ 3 := by have h := hMin x; omega
  interval_cases hd : G.degree v
  · have hS : (Gᶜ.neighborFinset v).card = 17 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => four_four_seventeen_coarse_floor)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_sixteen_edges_ge_60)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_fifteen_edges_ge_50)
    exact four_five_root_width_budget_impossible hG hGc v hd
      (fun y => by have h := hMin y; omega) hS hE hEdges atlasLevel3Rows atlasEightCover3
      (fun i => ⟨_, nineteen_degree_three_at_61_checked i⟩)

open Classical in
theorem four_five_nineteen_sparse_min_degree {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 58)
    (x : Fin 19) : 5 ≤ G.degree x := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 19)) (fun y => G.degree y) ⟨0, mem_univ _⟩
  have hMin (y : Fin 19) := hv y (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 18 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hSize := clique_free_independence_three_card_le_seventeen (T := Gᶜ.neighborFinset v) hG
    (fun _ hSub hInd => four_five_root_nonneighbors_independence_le_three hGc v hSub hInd)
  have hPart := residual_root_edge_partition G v
  dsimp only at hPart
  by_contra! hSmall
  have hLow : 1 ≤ G.degree v := by omega
  have hHigh : G.degree v ≤ 4 := by have h := hMin x; omega
  interval_cases hd : G.degree v
  · have hS : (Gᶜ.neighborFinset v).card = 17 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => four_four_seventeen_coarse_floor)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => four_four_sixteen_coarse_floor)
    let N := G.neighborFinset v
    let S := Gᶜ.neighborFinset v
    have hCard : N.card = 2 := G.card_neighborFinset_eq_degree v |>.trans hd
    obtain ⟨y, hy⟩ : N.Nonempty := card_pos.mp (by omega)
    have hInside := single_le_sum (f := fun z => (N.filter (G.Adj z)).card)
      (fun _ _ => Nat.zero_le _) hy
    rw [residue_internal_degree_sum] at hInside
    have hCross := single_le_sum (f := fun z => (S.filter (G.Adj z)).card)
      (fun _ _ => Nat.zero_le _) hy
    have hDeg := residual_root_neighbor_degree G v y ((G.mem_neighborFinset _ _).mp hy)
    change G.edgeFinset.card = 2 + (G.induce (N : Set (Fin 19))).edgeFinset.card +
      (G.induce (S : Set (Fin 19))).edgeFinset.card + ∑ z ∈ N, (S.filter (G.Adj z)).card at hPart
    change 56 ≤ (G.induce (S : Set (Fin 19))).edgeFinset.card at hE
    change G.degree y = 1 + (N.filter (G.Adj y)).card + (S.filter (G.Adj y)).card at hDeg
    have h := hMin y
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_fifteen_edges_ge_48)
    exact four_five_root_width_budget_impossible (limit := 58) hG hGc v hd
      (fun y => by have h := hMin y; omega) hS hE hEdges atlasLevel3Rows atlasEightCover3
      (fun i => ⟨_, nineteen_degree_three_checked i⟩)
  · have hS : (Gᶜ.neighborFinset v).card = 14 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_fourteen_edges_ge_41)
    exact four_five_root_width_budget_impossible (limit := 58) hG hGc v hd
      (fun y => by have h := hMin y; omega) hS hE hEdges atlasLevel4Rows atlasEightCover4
      (fun i => ⟨_, nineteen_degree_four_checked i⟩)

open Classical in
theorem four_five_nineteen_tight_root {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 56) :
    ∃ v : Fin 19, G.degree v = 5 ∧ (∀ x, 5 ≤ G.degree x) ∧
      (Gᶜ.neighborFinset v).card = 13 ∧
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 19))).edgeFinset.card = 33 := by
  have hMin := four_five_nineteen_sparse_min_degree hG hGc (by omega)
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 19)) (fun y => G.degree y) ⟨0, mem_univ _⟩
  have hSum := sum_le_sum (s := (univ : Finset (Fin 19))) hv
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hSum
  have hd : G.degree v = 5 := by have h := hMin v; omega
  have hSide : (Gᶜ.neighborFinset v).card = 13 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hd]
  refine ⟨v, hd, hMin, hSide, ?_⟩
  have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_thirteen_edges_ge_33)
  by_contra! hEq
  have hHigh : 34 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 19))).edgeFinset.card := by omega
  apply four_five_root_width_budget_impossible hG hGc v hd hMin hSide hHigh hEdges atlasLevel5Rows atlasEightCover5
  intro i
  have hBudget (rows : Array Nat) : fourFiveRootWidthBudget 5 34 56 rows = fourFiveRootWidthBudget 5 33 55 rows := by
    unfold fourFiveRootWidthBudget
    omega
  simpa only [hBudget] using four_five_width_obstruction_19_degree5 i

end Erdos151.Order67
