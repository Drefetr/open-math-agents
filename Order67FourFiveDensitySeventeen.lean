import Order67FourFiveRootWidthDensity
import Order67FourFiveClosedDegree
import Order67FourFiveWidth19D3Block0
import Order67ResidualRootDensityStronger

/-! An order-seventeen (4,5) graph has at least 41 edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private abbrev seventeenDegreeFourObstructions : Array (FourFiveWidthObstruction 4) := #[
  .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩,
  .independent ∅,
  .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩]

private theorem seventeen_degree_three_checked : ∀ i : Fin 3,
    let neighbors := atlasLevel3Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 13 3 (fourFiveRootWidthBudget 3 33 40 neighbors)
      neighbors (widthObstructions19_3_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

private theorem seventeen_degree_four_checked : ∀ i : Fin 7, i.val ≠ 3 →
    let neighbors := atlasLevel4Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 12 4 (fourFiveRootWidthBudget 4 26 40 neighbors)
      neighbors (seventeenDegreeFourObstructions[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

private theorem seventeen_matching_rows :
    let neighbors := atlasLevel4Rows[3]?.getD #[]
    (atlasGraphOfRows (n := 4) neighbors).edgeFinset.card = 2 ∧
      fourFiveRootWidthBudget 4 26 40 neighbors = 8 ∧
      ∀ j : Fin 4, residualRootNeighborDegree 4 neighbors j.val = 1 := by
  decide +kernel

open Classical in
private theorem seventeen_min_degree_four {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 40) (x : Fin 17) :
    4 ≤ G.degree x := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 17)) (fun y => G.degree y) univ_nonempty
  have hMin (y : Fin 17) := hv y (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 16 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hPart := residual_root_edge_partition G v
  dsimp only at hPart
  by_contra! hSmall
  have hHigh : G.degree v ≤ 3 := by have h := hMin x; omega
  interval_cases hd : G.degree v
  · have hS : (Gᶜ.neighborFinset v).card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => four_four_sixteen_coarse_floor)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_fifteen_edges_ge_48)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 14 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_fourteen_edges_ge_39)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 13 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_thirteen_edges_ge_33)
    exact four_five_root_width_budget_impossible (limit := 40) hG hGc v hd
      (fun y => by have h := hMin y; omega) hS hE hEdges atlasLevel3Rows atlasEightCover3
      (fun i => ⟨_, seventeen_degree_three_checked i⟩)

open Classical in
private theorem seventeen_degree_four_root {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 40)
    (v : Fin 17) (hv : G.degree v = 4) (hMin : ∀ y, 4 ≤ G.degree y) :
    40 ≤ G.edgeFinset.card ∧ ∀ y, G.Adj v y → G.degree y = 4 := by
  have hS : (Gᶜ.neighborFinset v).card = 12 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_twelve_edges_ge_26)
  obtain ⟨i, eN, w, hN, hInside, hDeg, hModel⟩ :=
    four_five_root_width_atlas hG hGc v hv hMin hS hE hEdges atlasLevel4Rows atlasEightCover4
  by_cases hi : i.val = 3
  · have hiFin : i = (3 : Fin 7) := Fin.ext hi
    subst i
    obtain ⟨hTwo, hBudget, hOne⟩ := seventeen_matching_rows
    have hInsideTwo : (G.induce (G.neighborFinset v : Set (Fin 17))).edgeFinset.card = 2 :=
      hInside.trans hTwo
    have hRow (j : Fin 4) : 2 ≤ w j := by
      have h := hModel.rowLower j
      change 4 - 1 - residualRootNeighborDegree 4 (atlasLevel4Rows[3]?.getD #[]) j.val ≤ w j at h
      rwa [hOne] at h
    have hTotal : (∑ j : Fin 4, w j) ≤ 8 := by
      rw [← hBudget]
      exact hModel.total
    have hWidths (j : Fin 4) : w j = 2 := by
      have hRest := sum_le_sum (s := (univ : Finset (Fin 4)).erase j) (fun k _ => hRow k)
      have hCard : ((univ : Finset (Fin 4)).erase j).card = 3 := by simp
      rw [sum_const, smul_eq_mul, hCard] at hRest
      have hSplit := sum_erase_add (s := (univ : Finset (Fin 4))) w (mem_univ j)
      have hj := hRow j
      omega
    have hNear (y : Fin 17) (hy : G.Adj v y) : G.degree y = 4 := by
      have hMem := (G.mem_neighborFinset _ _).mpr hy
      rw [← hN] at hMem
      obtain ⟨j, _, rfl⟩ := mem_map.mp hMem
      have h : G.degree (eN j) = 1 + residualRootNeighborDegree 4 (atlasLevel4Rows[3]?.getD #[]) j.val + w j :=
        hDeg j
      rwa [hOne, hWidths] at h
    have hSum := nine_anchor_root_neighbor_degree_sum (G := G) v
    dsimp only at hSum
    rw [show (∑ y ∈ G.neighborFinset v, G.degree y) = 16 by
      calc
        _ = ∑ _y ∈ G.neighborFinset v, 4 := sum_congr rfl
          (fun y hy => hNear y ((G.mem_neighborFinset _ _).mp hy))
        _ = 16 := by rw [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree, hv]] at hSum
    have hPart := residual_root_edge_partition G v
    dsimp only at hPart
    rw [G.card_neighborFinset_eq_degree, hv] at hSum
    exact ⟨by omega, hNear⟩
  · exact (four_five_width_obstruction_excludes hModel _ (seventeen_degree_four_checked i hi)).elim

open Classical in
theorem residual_seventeen_edges_ge_41 {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 41 ≤ G.edgeFinset.card := by
  by_contra! hEdges
  have hMin := seventeen_min_degree_four hG hGc (by omega)
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 17)) (fun y => G.degree y) univ_nonempty
  have hTotal := sum_le_sum (s := (univ : Finset (Fin 17))) hv
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hTotal
  have hvDegree : G.degree v = 4 := by have h := hMin v; omega
  have hFloor := (seventeen_degree_four_root hG hGc (by omega) v hvDegree hMin).1
  have hAll := four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide) hMin hvDegree
    (fun a ha => (seventeen_degree_four_root hG hGc (by omega) a ha hMin).2)
  have hSum := G.sum_degrees_eq_twice_card_edges
  simp only [hAll, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hSum
  omega

end Erdos151.Order67
