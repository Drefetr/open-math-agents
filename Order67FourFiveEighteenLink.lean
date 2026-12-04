import Order67FourFiveEighteenRoot

/-! Link restrictions at degree five under a 47-edge bound. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private abbrev individualFiveLowerBounds : FourFiveWidthObstruction 5 :=
  .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4})], #[0, 0, 0, 0, 0]⟩

private abbrev eighteenDegreeFiveObstructions : Array (FourFiveWidthObstruction 5) := #[
  .independent {0, 1, 2, 3, 4},
  individualFiveLowerBounds,
  individualFiveLowerBounds,
  individualFiveLowerBounds,
  individualFiveLowerBounds,
  .width ⟨1, [(1, {2}), (1, {3}), (1, {0, 1, 4})], #[0, 0, 0, 0, 0]⟩,
  individualFiveLowerBounds,
  individualFiveLowerBounds,
  .width ⟨1, [(1, {2}), (1, {3}), (1, {0, 1, 4})], #[0, 0, 0, 0, 0]⟩,
  .independent ∅,
  .width ⟨1, [(1, {0}), (1, {4}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {1, 4}), (1, {0, 2, 3})], #[0, 0, 0, 0, 0]⟩,
  .independent ∅,
  .width ⟨1, [(1, {3, 4}), (1, {0, 1, 2})], #[0, 0, 0, 0, 0]⟩]

private theorem eighteen_degree_five_checked : ∀ i : Fin 14, i.val ≠ 9 → i.val ≠ 12 →
    let neighbors := atlasLevel5Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 12 5 (fourFiveRootWidthBudget 5 26 47 neighbors)
      neighbors (eighteenDegreeFiveObstructions[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

private theorem eighteen_surviving_links : ∀ i : Fin 14, i.val = 9 ∨ i.val = 12 →
    let neighbors := atlasLevel5Rows[i.val]?.getD #[]
    let edges := (atlasGraphOfRows (n := 5) neighbors).edgeFinset.card
    edges ≤ 5 ∧ (edges = 5 → ∀ j : Fin 5, residualRootNeighborDegree 5 neighbors j.val = 2) := by
  decide +kernel

open Classical in
theorem four_five_eighteen_small_link_properties {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 47)
    (v : Fin 18) (hv : G.degree v = 5) :
    let N := G.neighborFinset v
    ((∑ y ∈ N, G.degree y) + 21 ≤ G.edgeFinset.card) ∧
      ((∃ y ∈ N, 6 ≤ G.degree y) → ∀ y ∈ N, (N.filter (G.Adj y)).card = 2) := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  have hMin := four_five_eighteen_sparse_degree_ge_five hG hGc (by omega)
  have hS : S.card = 12 := by
    change (Gᶜ.neighborFinset v).card = 12
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hS (fun _ _ => residual_twelve_edges_ge_26)
  change 26 ≤ (G.induce (S : Set (Fin 18))).edgeFinset.card at hE
  obtain ⟨i, eN, w, hN, hInside, _, hAdj, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc v hv hMin hS hE hEdges atlasLevel5Rows atlasEightCover5
  have hAllow : i.val = 9 ∨ i.val = 12 := by
    by_contra! hDeny
    exact four_five_width_obstruction_excludes hModel _ (eighteen_degree_five_checked i hDeny.1 hDeny.2)
  obtain ⟨hCap, hCycle⟩ := eighteen_surviving_links i hAllow
  let eInside := (G.induce (N : Set (Fin 18))).edgeFinset.card
  have hEdgeCap : eInside ≤ 5 := hInside.trans_le hCap
  have hPart := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v + eInside + (G.induce (S : Set (Fin 18))).edgeFinset.card +
    ∑ y ∈ N, (S.filter (G.Adj y)).card at hPart
  have hSum := nine_anchor_root_neighbor_degree_sum (G := G) v
  change (∑ y ∈ N, G.degree y) = N.card + 2 * eInside + ∑ y ∈ N, (S.filter (G.Adj y)).card at hSum
  have hCard : N.card = 5 := (G.card_neighborFinset_eq_degree v).trans hv
  have hLower : (∑ y ∈ N, G.degree y) + 21 ≤ G.edgeFinset.card := by omega
  refine ⟨hLower, ?_⟩
  rintro ⟨y, hy, hHigh⟩ x hx
  have hOther := sum_le_sum (s := N.erase y) (fun t _ => hMin t)
  rw [sum_const, smul_eq_mul, card_erase_of_mem hy, hCard] at hOther
  have hSplit := sum_erase_add (s := N) (fun t => G.degree t) hy
  have hExact : eInside = 5 := by omega
  obtain ⟨j, _, rfl⟩ := mem_map.mp (show x ∈ univ.map eN by rwa [hN])
  change ((G.neighborFinset v).filter (G.Adj (eN j))).card = 2
  have hCount : ((G.neighborFinset v).filter (G.Adj (eN j))).card =
      residualRootNeighborDegree 5 (atlasLevel5Rows[i.val]?.getD #[]) j.val := by
    rw [residual_labeled_filter_card eN _ hN, residual_root_neighbor_degree_count]
    rw [← (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])).card_neighborFinset_eq_degree]
    congr 1
    ext t
    simp [hAdj]
  exact hCount.trans (hCycle (hInside.symm.trans hExact) j)

end Erdos151.Order67
