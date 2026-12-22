import Order67FourFiveEighteenWidthOrbits
import Order67FourFiveEighteenEdge49Far27Case
import Order67RootedCutPairPhysical

/-! The 49-edge five-cycle branch reduces to the same three widths as the 48-edge cut. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem edge49CycleRowDegrees : ∀ i : Fin 5,
    residualRootNeighborDegree 5 eighteenEdge48CycleRows i.val = 2 := by
  decide +kernel

private theorem edge49CycleEdges :
    (atlasGraphOfRows (n := 5) eighteenEdge48CycleRows).edgeFinset.card = 5 := by
  decide +kernel

open Classical in
/-- A labeled 27-edge exterior is impossible once all three selected-width
checks for its adjacency rows fail. -/
theorem eighteen_edge49_far27_excluded_of_label_checks
    {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) (v : Fin 18) (hv : G.degree v = 5)
    (hExterior : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 27)
    {far : Array Nat} {eS : Fin 12 ↪ Fin 18} {eN : Fin 5 ↪ Fin 18}
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hNear : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows eighteenEdge48CycleRows).Adj i j)
    (hFar : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows far).Adj i j)
    (hChecked : ∀ widths ∈ eighteenCutWidths, ∃ selected : List Nat,
      selected.Nodup ∧ (∀ i ∈ selected, i < 5) ∧
        rootedCutPairSearch 12 eighteenCutCycle far widths selected (fun _ => true) = false) : False := by
  let S := Gᶜ.neighborFinset v
  let N := G.neighborFinset v
  have hLow (i : Fin 5) : 2 ≤ (S.filter (G.Adj (eN i))).card := by
    have hiN : eN i ∈ N := by
      change eN i ∈ G.neighborFinset v
      rw [← hN]
      exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
    have hDegree := residual_root_neighbor_degree G v (eN i) ((G.mem_neighborFinset _ _).mp hiN)
    change G.degree (eN i) = 1 + (N.filter (G.Adj (eN i))).card + (S.filter (G.Adj (eN i))).card at hDegree
    have hInside : (N.filter (G.Adj (eN i))).card = 2 := by
      rw [residual_labeled_filter_card eN _ hN, ← edge49CycleRowDegrees i,
        residual_root_neighbor_degree_count,
        ← (atlasGraphOfRows (n := 5) eighteenEdge48CycleRows).card_neighborFinset_eq_degree]
      congr 1
      ext j
      simp [hNear]
    have := hMin (eN i)
    omega
  have hTotal : (∑ i : Fin 5, (S.filter (G.Adj (eN i))).card) = 12 := by
    have hIso := residual_root_side_iso G N eN hN (atlasGraphOfRows eighteenEdge48CycleRows) hNear
    have hNSize : (G.induce (N : Set (Fin 18))).edgeFinset.card = 5 :=
      hIso.card_edgeFinset_eq.symm.trans edge49CycleEdges
    have hSSize : (G.induce (S : Set (Fin 18))).edgeFinset.card = 27 := hExterior
    have hN' : univ.map eN = N := hN
    have hCross : (∑ y ∈ N, (S.filter (G.Adj y)).card) = ∑ i : Fin 5, (S.filter (G.Adj (eN i))).card := by
      rw [← hN', sum_map]
    have hPart := residual_root_edge_partition G v
    change G.edgeFinset.card = G.degree v + (G.induce (N : Set (Fin 18))).edgeFinset.card +
      (G.induce (S : Set (Fin 18))).edgeFinset.card + ∑ y ∈ N, (S.filter (G.Adj y)).card at hPart
    rw [hCross, hNSize, hEdges, hv, hSSize] at hPart
    omega
  obtain ⟨widths, hWidth, e, heN, heAdj, heWidths⟩ :=
    four_five_eighteen_normalize_cycle_widths v eN hN hNear hLow hTotal
  obtain ⟨selected, hDistinct, hIndices, hFailed⟩ := hChecked widths hWidth
  have hOK := rooted_cut_pair_search_physical hG hGc hS heN heAdj hFar hDistinct hIndices heWidths
    (accept := fun _ => true) (fun _ _ => rfl)
  rw [hFailed] at hOK
  contradiction

open Classical in
/-- Apply a computed certificate for the exact adjacency rows of the exterior. -/
theorem eighteen_edge49_far27_excluded_of_checked_label
    {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) (v : Fin 18) (hv : G.degree v = 5)
    (hExterior : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 27)
    {data : EighteenEdge49Far27Case} {eS : Fin 12 ↪ Fin 18} {eN : Fin 5 ↪ Fin 18}
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hNear : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows eighteenEdge48CycleRows).Adj i j)
    (hFar : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows data.rows).Adj i j)
    (hChecked : eighteenEdge49Far27CaseCheck data = true) : False :=
  eighteen_edge49_far27_excluded_of_label_checks hG hGc hEdges hMin v hv hExterior hS hN hNear hFar
    (eighteen_edge49_far27_case_check_sound hChecked)

end Erdos151.Order67
