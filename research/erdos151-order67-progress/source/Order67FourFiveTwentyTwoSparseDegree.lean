import Order67FourFiveRootWidthDensity
import Order67FourFiveWidth22D4Block0
import Order67FourFiveWidth22D5Block0
import Order67ResidualSixteenCheckedCached

/-! Existing order-22 width witnesses also give degree bounds at higher edge caps. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private theorem twenty_two_degree_four_checks : ∀ i : Fin 7,
    let neighbors := atlasLevel4Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 17 4 (fourFiveRootWidthBudget 4 68 87 neighbors) neighbors
      (widthObstructions22_4_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

private theorem twenty_two_degree_five_checks : ∀ i : Fin 14,
    let neighbors := atlasLevel5Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 16 5 (fourFiveRootWidthBudget 5 60 85 neighbors) neighbors
      (widthObstructions22_5_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

open Classical in
theorem sparse_twenty_two_min_degree_ge_five_at_87 {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 87)
    (x : Fin 22) : 5 ≤ G.degree x := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 22)) (fun y => G.degree y) univ_nonempty
  have hMin (y : Fin 22) := hv y (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 21 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hS := clique_free_independence_three_card_le_seventeen hG
    (fun _ hJ hInd => four_five_root_nonneighbors_independence_le_three hGc v hJ hInd)
  by_contra! hLow
  have hvD : G.degree v = 4 := by have h := hMin x; omega
  have hvS : (Gᶜ.neighborFinset v).card = 17 := by omega
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hvS
    (fun _ _ => four_four_seventeen_coarse_floor)
  exact four_five_root_width_budget_impossible hG hGc v hvD (fun y => by have := hMin y; omega)
    hvS hFloor hEdges atlasLevel4Rows atlasEightCover4 (fun i => ⟨_, twenty_two_degree_four_checks i⟩)

open Classical in
theorem sparse_twenty_two_min_degree_ge_six_at_85 {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 85)
    (x : Fin 22) : 6 ≤ G.degree x := by
  have hMin := sparse_twenty_two_min_degree_ge_five_at_87 hG hGc (hEdges.trans (by decide))
  by_contra! hLow
  have hx : G.degree x = 5 := by have := hMin x; omega
  have hS : (Gᶜ.neighborFinset x).card = 16 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc x hS
    (fun _ _ => residual_sixteen_edges_ge_60)
  exact four_five_root_width_budget_impossible hG hGc x hx hMin hS hFloor hEdges atlasLevel5Rows atlasEightCover5
    (fun i => ⟨_, twenty_two_degree_five_checks i⟩)

end Erdos151.Order67
