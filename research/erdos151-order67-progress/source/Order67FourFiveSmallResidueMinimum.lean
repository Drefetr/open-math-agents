import Order67FourFiveDensityEighteen
import Order67ResidualFifteenFortyNineTripleCertificate

/-! Minimum degrees at the sparse order-seventeen and order-eighteen caps. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem four_five_seventeen_min_degree_ge_three_at_43 {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 43)
    (v : Fin 17) : 3 ≤ G.degree v := by
  have hSide : (Gᶜ.neighborFinset v).card = 16 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hPart := residual_root_edge_partition G v
  dsimp only at hPart
  by_contra! hSmall
  interval_cases hd : G.degree v
  · have hS : (Gᶜ.neighborFinset v).card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
      (fun _ _ => four_four_sixteen_coarse_floor)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
      (fun _ _ => residual_fifteen_edges_ge_50)
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 14 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
      (fun _ _ => residual_fourteen_edges_ge_41)
    let N := G.neighborFinset v
    let S := Gᶜ.neighborFinset v
    have hN : N.card = 2 := (G.card_neighborFinset_eq_degree v).trans hd
    have hNear : (G.induce (N : Set (Fin 17))).edgeFinset.card = 0 := by
      change _ = 0
      dsimp [N]
      omega
    have hBot := (edgeFinset_eq_empty (G := G.induce (N : Set (Fin 17)))).mp (card_eq_zero.mp hNear)
    have hInd : G.IsIndepSet N := by
      intro x hx y hy _ hxy
      have hAdj : (G.induce (N : Set (Fin 17))).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      simp only [hBot, bot_adj] at hAdj
    have hDis : Disjoint N S := disjoint_left.mpr fun x hx hs =>
      ((G.compl_adj v x).mp ((Gᶜ.mem_neighborFinset v x).mp hs)).2 ((G.mem_neighborFinset v x).mp hx)
    have hCut := four_five_independent_cut_width hG (R := univ) (S := S)
      (fun _ _ => four_five_independent_card_le_four hGc) (subset_univ N) (subset_univ S) hDis hInd
      (by omega) (by omega)
    change S.card - fourFiveCommonMissCap N.card ≤ ∑ x ∈ N, (S.filter (G.Adj x)).card at hCut
    rw [hN, show fourFiveCommonMissCap 2 = 8 by rfl] at hCut
    change (Gᶜ.neighborFinset v).card - 8 ≤
      ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card at hCut
    rw [hS] at hCut
    omega

private def eighteenAt50DegreeThreeObstruction (i : Fin 3) : FourFiveWidthObstruction 3 :=
  .width ⟨1, [(1, if i.val = 0 then {0, 1, 2} else {0, 1})], #[]⟩

private theorem eighteen_at_50_degree_three_checked : ∀ i : Fin 3,
    let near := atlasLevel3Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 14 3 (fourFiveRootWidthBudget 3 41 50 near) near
      (eighteenAt50DegreeThreeObstruction i) = true := by
  decide +kernel

open Classical in
theorem four_five_eighteen_min_degree_ge_four_at_50 {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 50)
    (v : Fin 18) : 4 ≤ G.degree v := by
  have hMinTwo := four_five_eighteen_sparse_degree_ge_two hG hGc (hEdges.trans (by decide))
  have hMinThree (x : Fin 18) : 3 ≤ G.degree x := by
    have hLow := hMinTwo x
    by_contra! hSmall
    have hx : G.degree x = 2 := by omega
    have hS : (Gᶜ.neighborFinset x).card = 15 := by
      rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
    have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc x hS
      (fun _ _ => residual_fifteen_edges_ge_50)
    have hPart := residual_root_edge_partition G x
    dsimp only at hPart
    omega
  by_contra! hSmall
  have hv : G.degree v = 3 := by have := hMinThree v; omega
  have hS : (Gᶜ.neighborFinset v).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_fourteen_edges_ge_41)
  obtain ⟨i, _, _, _, _, _, hModel⟩ :=
    four_five_root_width_atlas hG hGc v hv hMinThree hS hFloor hEdges atlasLevel3Rows atlasEightCover3
  exact four_five_width_obstruction_excludes hModel _ (eighteen_at_50_degree_three_checked i)

end Erdos151.Order67
