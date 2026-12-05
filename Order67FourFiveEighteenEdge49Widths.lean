import Order67FourFiveEighteenRoot
import Order67FourFiveWidthVectors
import Order67ResidualFifteenFortyNineTripleCertificate

/-! Minimum-degree and width restrictions at 49 edges on eighteen vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private theorem eighteen_degree_three_at_49_checked : ∀ i : Fin 3,
    let rows := atlasLevel3Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 14 3 (fourFiveRootWidthBudget 3 41 49 rows)
      rows (widthObstructions19_3_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

open Classical in
theorem eighteen_edge49_min_degree_ge_four {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 49)
    (x : Fin 18) : 4 ≤ G.degree x := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 18)) (fun y => G.degree y) univ_nonempty
  have hMin (y : Fin 18) := hv y (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 17 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hPart := residual_root_edge_partition G v
  dsimp only at hPart
  by_contra! hSmall
  have hLow := four_five_eighteen_sparse_degree_ge_two hG hGc (by omega) v
  have hHigh : G.degree v ≤ 3 := by have h := hMin x; omega
  interval_cases hd : G.degree v
  · have hS : (Gᶜ.neighborFinset v).card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_fifteen_edges_ge_50)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 14 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_fourteen_edges_ge_41)
    exact four_five_root_width_budget_impossible hG hGc v hd
      (fun y => by have h := hMin y; omega) hS hE hEdges atlasLevel3Rows atlasEightCover3
      (fun i => ⟨_, eighteen_degree_three_at_49_checked i⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem eighteen_edge49_degree_four_width_check : ∀ i : Fin 7,
    let rows := atlasLevel4Rows[i.val]?.getD #[]
    (fourFiveWidthVectors 13 4 (fourFiveRootWidthBudget 4 33 49 rows) rows).all (fun w =>
      decide (i.val = 3 ∧ ((∀ j : Fin 4, w j = if j.val < 2 then 2 else 3) ∨
        (∀ j : Fin 4, w j = if j.val < 2 then 3 else 2)))) = true := by
  decide +kernel

open Classical in
theorem eighteen_edge49_degree_four_root_profile {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 49)
    (v : Fin 18) (hv : G.degree v = 4) :
    ∃ eN : Fin 4 ↪ Fin 18,
      univ.map eN = G.neighborFinset v ∧
      (∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows #[2, 1, 8, 4]).Adj i j) ∧
      ((∀ i, G.degree (eN i) = if i.val < 2 then 4 else 5) ∨
        (∀ i, G.degree (eN i) = if i.val < 2 then 5 else 4)) := by
  have hSide : (Gᶜ.neighborFinset v).card = 13 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_thirteen_edges_ge_33)
  obtain ⟨i, eN, w, hN, _, hDegrees, hAdj, hModel⟩ := four_five_root_width_labeled_atlas hG hGc v hv
    (eighteen_edge49_min_degree_ge_four hG hGc hEdges) hSide hFloor hEdges atlasLevel4Rows atlasEightCover4
  obtain ⟨hi, hWidths⟩ := of_decide_eq_true
    (List.all_eq_true.mp (eighteen_edge49_degree_four_width_check i) w (four_five_width_vectors_complete hModel))
  have hRows : atlasLevel4Rows[i.val]?.getD #[] = #[2, 1, 8, 4] := by rw [hi]; decide
  change ∀ j, G.degree (eN j) = 1 + residualRootNeighborDegree 4 (atlasLevel4Rows[i.val]?.getD #[]) j.val + w j at hDegrees
  rw [hRows] at hDegrees
  have hNear : ∀ j : Fin 4, residualRootNeighborDegree 4 #[2, 1, 8, 4] j.val = 1 := by decide
  refine ⟨eN, hN, ?_, ?_⟩
  · intro j k
    simpa only [hRows] using hAdj j k
  · rcases hWidths with hWidth | hWidth
    · left
      intro j
      rw [hDegrees, hNear, hWidth]
      split <;> rfl
    · right
      intro j
      rw [hDegrees, hNear, hWidth]
      split <;> rfl

end Erdos151.Order67
