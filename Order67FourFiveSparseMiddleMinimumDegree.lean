import Order67FourFiveRootWidthDensity
import Order67FourFiveMiddleWidthCertificates
import Order67TriangleFreeAtlasEightComplete
import Order67ResidualFifteenFortyNineTripleCertificate
import Order67ResidualSixteenCheckedCached

/-! Sparse minimum-degree bounds at orders 21 and 22. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem middle_nonneighbors_size_le_17 {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin n) :
    (Gᶜ.neighborFinset v).card ≤ 17 :=
  clique_free_independence_three_card_le_seventeen hG
    (fun S hS hInd => four_five_root_nonneighbors_independence_le_three hGc v hS hInd)

private theorem middle_degree_three_impossible_21 {G : SimpleGraph (Fin 21)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 76) (v : Fin 21) (hv : G.degree v = 3)
    (hMin : ∀ x, 3 ≤ G.degree x) : False := by
  have hS : (Gᶜ.neighborFinset v).card = 17 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => four_four_seventeen_coarse_floor)
  exact four_five_root_width_budget_impossible (limit := 76) hG hGc v hv hMin hS hFloor hEdges
    atlasLevel3Rows atlasEightCover3 (fun i => by
      simpa using n21_d3_width_obstruction i)

private theorem middle_degree_four_impossible_21 {G : SimpleGraph (Fin 21)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 76) (v : Fin 21) (hv : G.degree v = 4)
    (hMin : ∀ x, 4 ≤ G.degree x) : False := by
  have hS : (Gᶜ.neighborFinset v).card = 16 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_sixteen_edges_ge_60)
  exact four_five_root_width_budget_impossible (limit := 76) hG hGc v hv hMin hS hFloor hEdges
    atlasLevel4Rows atlasEightCover4 (fun i => by
      simpa using n21_d4_width_obstruction i)

private theorem middle_degree_five_impossible_21 {G : SimpleGraph (Fin 21)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 74) (v : Fin 21) (hv : G.degree v = 5)
    (hMin : ∀ x, 5 ≤ G.degree x) : False := by
  have hS : (Gᶜ.neighborFinset v).card = 15 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_fifteen_edges_ge_50)
  exact four_five_root_width_budget_impossible (limit := 74) hG hGc v hv hMin hS hFloor hEdges
    atlasLevel5Rows atlasEightCover5 (fun i => by
      simpa using n21_d5_width_obstruction i)

private theorem middle_degree_four_impossible_22 {G : SimpleGraph (Fin 22)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 84) (v : Fin 22) (hv : G.degree v = 4)
    (hMin : ∀ x, 4 ≤ G.degree x) : False := by
  have hS : (Gᶜ.neighborFinset v).card = 17 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => four_four_seventeen_coarse_floor)
  exact four_five_root_width_budget_impossible (limit := 84) hG hGc v hv hMin hS hFloor hEdges
    atlasLevel4Rows atlasEightCover4 (fun i => by
      simpa using n22_d4_width_obstruction i)

private theorem middle_degree_five_impossible_22 {G : SimpleGraph (Fin 22)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 84) (v : Fin 22) (hv : G.degree v = 5)
    (hMin : ∀ x, 5 ≤ G.degree x) : False := by
  have hS : (Gᶜ.neighborFinset v).card = 16 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_sixteen_edges_ge_60)
  exact four_five_root_width_budget_impossible (limit := 84) hG hGc v hv hMin hS hFloor hEdges
    atlasLevel5Rows atlasEightCover5 (fun i => by
      simpa using n22_d5_width_obstruction i)

open Classical in
/-- Every order-21 (4,5) graph with at most 76 edges has minimum degree at least five. -/
theorem sparse_twenty_one_min_degree_ge_five {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 76) :
    ∀ x, 5 ≤ G.degree x := by
  by_contra! hBad
  obtain ⟨x, hx⟩ := hBad
  obtain ⟨v, _, hvMin⟩ := exists_min_image (univ : Finset (Fin 21)) (fun y => G.degree y) univ_nonempty
  have hMin (y : Fin 21) : G.degree v ≤ G.degree y := hvMin y (mem_univ _)
  have hSide := middle_nonneighbors_size_le_17 hG hGc v
  have hSideExact : (Gᶜ.neighborFinset v).card = 20 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hLow : 3 ≤ G.degree v := by rw [hSideExact] at hSide; omega
  have hHigh : G.degree v ≤ 4 := by have := hMin x; omega
  interval_cases hd : G.degree v
  · exact middle_degree_three_impossible_21 hG hGc hEdges v hd (fun y => by have hy := hMin y; omega)
  · exact middle_degree_four_impossible_21 hG hGc hEdges v hd (fun y => by have hy := hMin y; omega)

open Classical in
/-- Every order-21 (4,5) graph with at most 74 edges has minimum degree at least six. -/
theorem sparse_twenty_one_min_degree_ge_six {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 74) :
    ∀ x, 6 ≤ G.degree x := by
  by_contra! hBad
  obtain ⟨x, hx⟩ := hBad
  have hFive := sparse_twenty_one_min_degree_ge_five hG hGc (by omega)
  have hFiveX : G.degree x = 5 := by have := hFive x; omega
  obtain ⟨v, _, hvMin⟩ := exists_min_image (univ : Finset (Fin 21)) (fun y => G.degree y) univ_nonempty
  have hMin (y : Fin 21) : G.degree v ≤ G.degree y := hvMin y (mem_univ _)
  have hvFive : G.degree v = 5 := by have := hFive v; have hx' := hMin x; omega
  exact middle_degree_five_impossible_21 hG hGc hEdges v hvFive
    (fun y => by have hy := hFive y; omega)

open Classical in
/-- Every order-22 (4,5) graph with at most 84 edges has minimum degree at least six. -/
theorem sparse_twenty_two_min_degree_ge_six {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 84) :
    ∀ x, 6 ≤ G.degree x := by
  by_contra! hBad
  obtain ⟨x, hx⟩ := hBad
  obtain ⟨v, _, hvMin⟩ := exists_min_image (univ : Finset (Fin 22)) (fun y => G.degree y) univ_nonempty
  have hMin (y : Fin 22) : G.degree v ≤ G.degree y := hvMin y (mem_univ _)
  have hSide := middle_nonneighbors_size_le_17 hG hGc v
  have hSideExact : (Gᶜ.neighborFinset v).card = 21 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hLow : 4 ≤ G.degree v := by rw [hSideExact] at hSide; omega
  have hHigh : G.degree v ≤ 5 := by have := hMin x; omega
  interval_cases hd : G.degree v
  · exact middle_degree_four_impossible_22 hG hGc hEdges v hd (fun y => by have hy := hMin y; omega)
  · exact middle_degree_five_impossible_22 hG hGc hEdges v hd (fun y => by have hy := hMin y; omega)

end Erdos151.Order67
