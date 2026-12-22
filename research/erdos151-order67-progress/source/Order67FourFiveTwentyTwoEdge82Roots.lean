import Order67FourFiveTwentyTwoSparseDegree
import Order67FourFiveTwentyTwoEdge82Width
import Order67FourFiveWidth22Certificates
import Order67ResidualFourteenTripleCertificate
import Order67ResidualFifteenFortyNineTripleCertificate

/-! At 82 edges, order-22 graphs have minimum degree seven and sparse degree-seven links. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem four_five_twenty_two_edge82_min_degree {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 82)
    (x : Fin 22) : 7 ≤ G.degree x := by
  have hMin := sparse_twenty_two_min_degree_ge_six_at_85 hG hGc (hEdges.trans (by decide))
  by_contra! hLow
  have hx : G.degree x = 6 := by have := hMin x; omega
  have hS : (Gᶜ.neighborFinset x).card = 15 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc x hS
    (fun _ _ => residual_fifteen_edges_ge_50)
  exact four_five_root_width_budget_impossible hG hGc x hx hMin hS hFloor hEdges
    atlasLevel6Rows atlasEightCover6 (fun i => by
      have h (N : Array Nat) : fourFiveRootWidthBudget 6 50 82 N = fourFiveRootWidthBudget 6 49 81 N := by
        unfold fourFiveRootWidthBudget
        omega
      dsimp only
      rw [h]
      exact four_five_width_obstruction_22_degree6 i)

open Classical in
theorem four_five_twenty_two_edge82_neighbor_degree_sum {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 82)
    {v : Fin 22} (hv : G.degree v = 7) :
    ∑ x ∈ G.neighborFinset v, G.degree x ≤ 50 := by
  have hS : (Gᶜ.neighborFinset v).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_fourteen_edges_ge_41)
  have hMin := four_five_twenty_two_edge82_min_degree hG hGc hEdges
  obtain ⟨i, _, _, _, hNE, _, hModel⟩ := four_five_root_width_atlas hG hGc v hv hMin hS hFloor hEdges
    atlasLevel7Rows atlasEightCover7
  have hNear : (G.induce (G.neighborFinset v : Set (Fin 22))).edgeFinset.card ≤ 9 := by
    rcases twenty_two_edge82_degree_seven_width i with hNear | ⟨o, hCheck⟩
    · exact hNE.trans_le hNear
    · exact (four_five_width_obstruction_excludes hModel o hCheck).elim
  have hPart := residual_root_edge_partition G v
  have hSum := nine_anchor_root_neighbor_degree_sum (G := G) v
  dsimp only at hPart hSum
  rw [G.card_neighborFinset_eq_degree] at hSum
  omega

end Erdos151.Order67
