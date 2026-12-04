import Order67FourFiveClosedDegree
import Order67FourFiveSparseMiddleDensity
import Order67FourFiveWidthTwentyTightD3
import Order67FourFiveWidthTwentyTightD4
import Order67FourFiveWidthTwentyTightD5
import Order67FourFiveWidthTwentyTightD6
import Order67ResidualFourteenTripleCertificate

/-! A sparse twenty-vertex (4,5) graph forces a tight thirteen-vertex nonneighbor side. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem four_five_twenty_degree_ge_two {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (x : Fin 20) : 2 ≤ G.degree x := by
  have hSide : (Gᶜ.neighborFinset x).card = 19 - G.degree x := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hSize := clique_free_independence_three_card_le_seventeen (T := Gᶜ.neighborFinset x) hG
    (fun _ hSub hInd => four_five_root_nonneighbors_independence_le_three hGc x hSub hInd)
  omega

open Classical in
theorem four_five_twenty_sparse_degree_ge_five {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 66) (x : Fin 20) :
    5 ≤ G.degree x := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 20)) (fun y => G.degree y) univ_nonempty
  have hMin (y : Fin 20) := hv y (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 19 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hPart := residual_root_edge_partition G v
  dsimp only at hPart
  by_contra! hSmall
  have hLow := four_five_twenty_degree_ge_two hG hGc v
  have hHigh : G.degree v ≤ 4 := by have h := hMin x; omega
  interval_cases hd : G.degree v
  · have hS : (Gᶜ.neighborFinset v).card = 17 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => four_four_seventeen_coarse_floor)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => four_four_sixteen_coarse_floor)
    exact four_five_root_width_budget_impossible hG hGc v hd (fun y => by have h := hMin y; omega)
      hS hE hEdges atlasLevel3Rows atlasEightCover3 four_five_twenty_tight_width_3
  · have hS : (Gᶜ.neighborFinset v).card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_fifteen_edges_ge_48)
    exact four_five_root_width_budget_impossible hG hGc v hd (fun y => by have h := hMin y; omega)
      hS hE hEdges atlasLevel4Rows atlasEightCover4 four_five_twenty_tight_width_4

open Classical in
theorem four_five_twenty_sparse_min_degree {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 64) (x : Fin 20) :
    6 ≤ G.degree x := by
  have hMin := four_five_twenty_sparse_degree_ge_five hG hGc (hEdges.trans (by decide))
  by_contra! hSmall
  have hx : G.degree x = 5 := by have h := hMin x; omega
  have hS : (Gᶜ.neighborFinset x).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  have hE := four_five_root_nonneighbor_edge_floor_of hG hGc x hS (fun _ _ => residual_fourteen_edges_ge_41)
  exact four_five_root_width_budget_impossible hG hGc x hx hMin hS hE hEdges
    atlasLevel5Rows atlasEightCover5 four_five_twenty_tight_width_5

private theorem twenty_surviving_link :
    let link := atlasLevel6Rows[33]?.getD #[]
    fourFiveRootWidthBudget 6 34 64 link = 18 ∧
      (∑ j : Fin 6, (5 - residualRootNeighborDegree 6 link j.val)) = 18 ∧
      ∀ j : Fin 6, residualRootNeighborDegree 6 link j.val ≤ 5 := by
  decide +kernel

open Classical in
private theorem twenty_root_with_higher_neighbor_lacks_extra_far_edge {G : SimpleGraph (Fin 20)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 64)
    (v y : Fin 20) (hv : G.degree v = 6) (hy : G.Adj v y) (hHigh : 7 ≤ G.degree y)
    (hMin : ∀ x, 6 ≤ G.degree x) (hS : (Gᶜ.neighborFinset v).card = 13) :
    (G.induce (Gᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card = 33 := by
  have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_thirteen_edges_ge_33)
  by_contra hNot
  have hE34 : 34 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card := by omega
  obtain ⟨i, eN, w, hN, _, hDegree, hModel⟩ :=
    four_five_root_width_atlas hG hGc v hv hMin hS hE34 hEdges atlasLevel6Rows atlasEightCover6
  have hi : i.val = 33 := by
    by_contra hi
    obtain ⟨obstruction, h⟩ := four_five_twenty_tight_width_6 i hi
    exact four_five_width_obstruction_excludes hModel obstruction h
  have hiFin : i = (33 : Fin 38) := Fin.ext hi
  subst i
  let link := atlasLevel6Rows[33]?.getD #[]
  let lower (j : Fin 6) := 5 - residualRootNeighborDegree 6 link j.val
  obtain ⟨hBudget, hLowerSum, hRowDegree⟩ := twenty_surviving_link
  have hlo (j : Fin 6) : lower j ≤ w j := hModel.rowLower j
  have hCap : (∑ j : Fin 6, w j) ≤ 18 := by
    rw [← hBudget]
    exact hModel.total
  have hyN := (G.mem_neighborFinset _ _).mpr hy
  rw [← hN] at hyN
  obtain ⟨j, _, rfl⟩ := mem_map.mp hyN
  have hOther := sum_le_sum (s := (univ : Finset (Fin 6)).erase j) (fun k _ => hlo k)
  have hSplitW := sum_erase_add (s := (univ : Finset (Fin 6))) w (mem_univ j)
  have hSplitL := sum_erase_add (s := (univ : Finset (Fin 6))) lower (mem_univ j)
  change (∑ j : Fin 6, lower j) = 18 at hLowerSum
  have hWidth : w j ≤ lower j := by omega
  have hD : G.degree (eN j) = 1 + residualRootNeighborDegree 6 link j.val + w j := hDegree j
  have hLocal := hRowDegree j
  change residualRootNeighborDegree 6 link j.val ≤ 5 at hLocal
  dsimp only [lower] at hWidth
  omega

open Classical in
theorem four_five_twenty_tight_root {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 64) :
    ∃ v : Fin 20, G.degree v = 6 ∧ (∀ x, 6 ≤ G.degree x) ∧
      (Gᶜ.neighborFinset v).card = 13 ∧ (G.induce (Gᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card = 33 ∧
      ∃ y, G.Adj v y ∧ 7 ≤ G.degree y := by
  have hMin := four_five_twenty_sparse_min_degree hG hGc hEdges
  have hNonregular : ∃ v y : Fin 20, G.degree v = 6 ∧ G.Adj v y ∧ 7 ≤ G.degree y := by
    by_contra hBlock
    obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 20)) (fun y => G.degree y) univ_nonempty
    have hSum := sum_le_sum (s := (univ : Finset (Fin 20))) hv
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hSum
    have hd : G.degree v = 6 := by have h := hMin v; omega
    have hClose (a : Fin 20) (ha : G.degree a = 6) (b : Fin 20) (hab : G.Adj a b) : G.degree b = 6 := by
      by_contra hNe
      have hb := hMin b
      exact hBlock ⟨a, b, ha, hab, by omega⟩
    have hRegular := four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide) hMin hd hClose
    have hDegreeSum := G.sum_degrees_eq_twice_card_edges
    simp only [hRegular, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hDegreeSum
    have hFloor := residual_twenty_edges_ge_63 hG hGc
    omega
  obtain ⟨v, y, hv, hy, hHigh⟩ := hNonregular
  have hS : (Gᶜ.neighborFinset v).card = 13 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  exact ⟨v, hv, hMin, hS, twenty_root_with_higher_neighbor_lacks_extra_far_edge hG hGc hEdges v y hv hy hHigh hMin hS,
    y, hy, hHigh⟩

end Erdos151.Order67
