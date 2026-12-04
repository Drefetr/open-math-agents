import Order67FourFiveEighteenRoot

/-! A degree-five root whose neighbors have two units of excess in the
48-edge case has a five-cycle link and a tight twelve-vertex exterior. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The five-cycle in the checked five-vertex triangle-free atlas. -/
abbrev eighteenEdge48CycleRows : Array Nat := atlasLevel5Rows[9]?.getD #[]

private abbrev edge48PartitionObstruction (i : Fin 14) : FourFiveWidthObstruction 5 :=
  if i.val = 11 then .width ⟨1, [(1, {1, 4}), (1, {0, 2, 3})], #[0, 0, 0, 0, 0]⟩
  else .width ⟨1, [(1, {3, 4}), (1, {0, 1, 2})], #[0, 0, 0, 0, 0]⟩

private theorem edge48_other_dense_links_checked : ∀ i : Fin 14,
    let rows := atlasLevel5Rows[i.val]?.getD #[]
    5 ≤ (atlasGraphOfRows (n := 5) rows).edgeFinset.card → i.val ≠ 9 →
    fourFiveWidthObstructionCheck 12 5 (fourFiveRootWidthBudget 5 26 48 rows)
      rows (edge48PartitionObstruction i) = true := by
  decide +kernel

private theorem edge48_cycle_edges :
    (atlasGraphOfRows (n := 5) eighteenEdge48CycleRows).edgeFinset.card = 5 := by
  decide +kernel

private theorem edge48_cycle_degrees : ∀ i : Fin 5,
    residualRootNeighborDegree 5 eighteenEdge48CycleRows i.val = 2 := by
  decide +kernel

open Classical in
theorem four_five_eighteen_edge48_excess_root_cycle {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 48)
    (v : Fin 18) (hv : G.degree v = 5) (hExcess : 27 ≤ ∑ y ∈ G.neighborFinset v, G.degree y) :
    let N := G.neighborFinset v
    let S := Gᶜ.neighborFinset v
    S.card = 12 ∧ (G.induce (S : Set (Fin 18))).edgeFinset.card = 26 ∧
    ∃ eN : Fin 5 ↪ Fin 18, univ.map eN = N ∧
      (∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows eighteenEdge48CycleRows).Adj i j) ∧
      (∀ i, 2 ≤ (S.filter (G.Adj (eN i))).card) ∧
      (∑ i : Fin 5, (S.filter (G.Adj (eN i))).card) = 12 := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  have hMin := four_five_eighteen_sparse_degree_ge_five hG hGc hEdges.le
  have hNcard : N.card = 5 := (G.card_neighborFinset_eq_degree v).trans hv
  have hS : S.card = 12 := by
    change (Gᶜ.neighborFinset v).card = 12
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_twelve_edges_ge_26)
  change 26 ≤ (G.induce (S : Set (Fin 18))).edgeFinset.card at hFloor
  obtain ⟨i, eN, w, hN, hInside, _, hAdj, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc v hv hMin hS hFloor hEdges.le atlasLevel5Rows atlasEightCover5
  change univ.map eN = N at hN
  change (G.induce (N : Set (Fin 18))).edgeFinset.card =
    (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])).edgeFinset.card at hInside
  have hPart := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v + (G.induce (N : Set (Fin 18))).edgeFinset.card +
    (G.induce (S : Set (Fin 18))).edgeFinset.card + ∑ y ∈ N, (S.filter (G.Adj y)).card at hPart
  have hSum := nine_anchor_root_neighbor_degree_sum (G := G) v
  change (∑ y ∈ N, G.degree y) = N.card + 2 * (G.induce (N : Set (Fin 18))).edgeFinset.card +
    ∑ y ∈ N, (S.filter (G.Adj y)).card at hSum
  change 27 ≤ ∑ y ∈ N, G.degree y at hExcess
  have hDense : 5 ≤ (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])).edgeFinset.card := by
    rw [← hInside]
    omega
  have hi : i = 9 := by
    by_contra hNe
    exact four_five_width_obstruction_excludes hModel _
      (edge48_other_dense_links_checked i hDense (fun h => hNe (Fin.ext h)))
  subst i
  change (G.induce (N : Set (Fin 18))).edgeFinset.card =
    (atlasGraphOfRows (n := 5) eighteenEdge48CycleRows).edgeFinset.card at hInside
  rw [edge48_cycle_edges] at hInside
  have hTight : (G.induce (S : Set (Fin 18))).edgeFinset.card = 26 := by omega
  refine ⟨hS, hTight, eN, hN, hAdj, ?_, ?_⟩
  · intro j
    change 2 ≤ (S.filter (G.Adj (eN j))).card
    have hj : eN j ∈ N := by
      rw [← hN]
      exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
    have hLocal : (N.filter (G.Adj (eN j))).card = 2 := by
      rw [residual_labeled_filter_card eN _ hN, ← edge48_cycle_degrees j,
        residual_root_neighbor_degree_count,
        ← (atlasGraphOfRows (n := 5) eighteenEdge48CycleRows).card_neighborFinset_eq_degree]
      congr 1
      ext t
      simp [hAdj]
    have hDegree := residual_root_neighbor_degree G v (eN j) ((G.mem_neighborFinset _ _).mp hj)
    change G.degree (eN j) = 1 + (N.filter (G.Adj (eN j))).card + (S.filter (G.Adj (eN j))).card at hDegree
    have := hMin (eN j)
    omega
  · change (∑ i : Fin 5, (S.filter (G.Adj (eN i))).card) = 12
    have hCross : (∑ y ∈ N, (S.filter (G.Adj y)).card) =
        ∑ i : Fin 5, (S.filter (G.Adj (eN i))).card := by rw [← hN, sum_map]
    rw [← hCross]
    omega

end Erdos151.Order67
