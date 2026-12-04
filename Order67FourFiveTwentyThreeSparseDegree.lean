import Order67FourFiveRootWidthDensity
import Order67FourFiveWidth23TightD5Block0
import Order67FourFiveWidth23TightD6Block0
import Order67FourFiveWidth23TightD6Block16
import Order67FourFiveWidth23TightD6Block32
import Order67ResidualSixteenCheckedCached

/-! The order-23 width certificates still exclude low degrees at two higher edge caps. -/
namespace Erdos151.Order67

open Finset SimpleGraph

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem twenty_three_degree_five_checked : ∀ i : Fin 14,
    let neighbors := atlasLevel5Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 17 5 (fourFiveRootWidthBudget 5 68 95 neighbors) neighbors
      (widthObstructions23Tight_5_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

private abbrev twentyThreeDegreeSixObstructions :=
  widthObstructions23Tight_6_0 ++ widthObstructions23Tight_6_16 ++ widthObstructions23Tight_6_32

private theorem twenty_three_degree_six_checked : ∀ i : Fin 38,
    let neighbors := atlasLevel6Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 16 6 (fourFiveRootWidthBudget 6 60 93 neighbors) neighbors
      (twentyThreeDegreeSixObstructions[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

open Classical in
theorem sparse_twenty_three_min_degree_ge_six {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 95)
    (x : Fin 23) : 6 ≤ G.degree x := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 23)) (fun y => G.degree y) univ_nonempty
  have hMin (y : Fin 23) := hv y (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 22 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hS := clique_free_independence_three_card_le_seventeen hG
    (fun _ hJ hInd => four_five_root_nonneighbors_independence_le_three hGc v hJ hInd)
  by_contra! hLow
  have hvD : G.degree v = 5 := by have h := hMin x; omega
  have hvS : (Gᶜ.neighborFinset v).card = 17 := by omega
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hvS
    (fun _ _ => four_four_seventeen_coarse_floor)
  exact four_five_root_width_budget_impossible hG hGc v hvD (fun y => by have := hMin y; omega)
    hvS hFloor hEdges atlasLevel5Rows atlasEightCover5 (fun i => ⟨_, twenty_three_degree_five_checked i⟩)

open Classical in
theorem sparse_twenty_three_min_degree_ge_seven {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 93)
    (x : Fin 23) : 7 ≤ G.degree x := by
  have hMin := sparse_twenty_three_min_degree_ge_six hG hGc (hEdges.trans (by decide))
  by_contra! hLow
  have hx : G.degree x = 6 := by have := hMin x; omega
  have hS : (Gᶜ.neighborFinset x).card = 16 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc x hS
    (fun _ _ => residual_sixteen_edges_ge_60)
  exact four_five_root_width_budget_impossible hG hGc x hx hMin hS hFloor hEdges atlasLevel6Rows atlasEightCover6
    (fun i => ⟨_, twenty_three_degree_six_checked i⟩)

end Erdos151.Order67
