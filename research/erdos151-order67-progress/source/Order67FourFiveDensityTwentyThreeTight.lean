import Order67FourFiveRootWidthDensity
import Order67FourFiveWidth23TightD5Certificates
import Order67FourFiveWidth23TightD6Certificates
import Order67FourFiveWidth23TightD7Certificates
import Order67FourFiveWidth23TightD8Certificates
import Order67TriangleFreeAtlasEightComplete
import Order67ResidualFourteenTripleCertificate
import Order67FourFiveClosedDegree
import Order67RamseyWalkerCount
import Order67ResidualDensityTwelveFourRootSemantics

/-! Tight order-23 density from the degree-5 through degree-8 root atlas. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem tight_atlas5 (B : SimpleGraph (Fin 5)) (hB : AtlasTriangleFree B) :
    ∃ Q, Q ∈ atlasGraphList (n := 5) (m := 14) atlasLevel5Rows ∧ Nonempty (B ≃g Q) := by
  obtain ⟨Q, hQ, hIso⟩ := atlasEightCover5 B hB
  exact ⟨Q, by simpa [atlasEightReps5] using hQ, hIso⟩

private theorem tight_atlas6 (B : SimpleGraph (Fin 6)) (hB : AtlasTriangleFree B) :
    ∃ Q, Q ∈ atlasGraphList (n := 6) (m := 38) atlasLevel6Rows ∧ Nonempty (B ≃g Q) := by
  obtain ⟨Q, hQ, hIso⟩ := atlasEightCover6 B hB
  exact ⟨Q, by simpa [atlasEightReps6] using hQ, hIso⟩

private theorem tight_atlas7 (B : SimpleGraph (Fin 7)) (hB : AtlasTriangleFree B) :
    ∃ Q, Q ∈ atlasGraphList (n := 7) (m := 107) atlasLevel7Rows ∧ Nonempty (B ≃g Q) := by
  obtain ⟨Q, hQ, hIso⟩ := atlasEightCover7 B hB
  exact ⟨Q, by simpa [atlasEightReps7] using hQ, hIso⟩

private theorem tight_atlas8 (B : SimpleGraph (Fin 8)) (hB : AtlasTriangleFree B) :
    ∃ Q, Q ∈ atlasGraphList (n := 8) (m := 410) atlasLevel8Rows ∧ Nonempty (B ≃g Q) := by
  obtain ⟨Q, hQ, hIso⟩ := atlasEightCover8 B hB
  exact ⟨Q, by simpa [atlasEightReps8] using hQ, hIso⟩

private theorem tight_root_projection
    {n s d floor count : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin n)
    (hDeg : G.degree v = d) (hMin : ∀ x, d ≤ G.degree x)
    (hSide : (Gᶜ.neighborFinset v).card = s)
    (hSideEdges : floor ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card)
    (hLimit : G.edgeFinset.card ≤ 92) (rows : Array (Array Nat))
    (hAtlas : ∀ B : SimpleGraph (Fin d), AtlasTriangleFree B →
      ∃ Q, Q ∈ atlasGraphList (n := d) (m := count) rows ∧ Nonempty (B ≃g Q))
    (hException : Fin count → Prop)
    (hChecks : ∀ i : Fin count,
      let neighbors := rows[i.val]?.getD #[]
      let budget := fourFiveRootWidthBudget d floor 92 neighbors
      hException i ∨ ∃ o, fourFiveWidthObstructionCheck s d budget neighbors o = true) :
    ∃ (i : Fin count) (eN : Fin d ↪ Fin n) (w : Fin d → Nat),
      univ.map eN = G.neighborFinset v ∧
      (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card =
        (atlasGraphOfRows (n := d) (rows[i.val]?.getD #[])).edgeFinset.card ∧
      (∀ j, G.degree (eN j) = 1 + residualRootNeighborDegree d
        (rows[i.val]?.getD #[]) j.val + w j) ∧
      FourFiveRootWidthModel s d
        (fourFiveRootWidthBudget d floor 92 (rows[i.val]?.getD #[]))
        (rows[i.val]?.getD #[]) w ∧
      hException i := by
  obtain ⟨i, eN, w, hN, hNearEdges, hDegree, hModel⟩ :=
    four_five_root_width_atlas hG hGc v hDeg hMin hSide hSideEdges hLimit rows hAtlas
  have hCase := hChecks i
  dsimp only at hCase
  rcases hCase with hException | ⟨o, hObstruction⟩
  · exact ⟨i, eN, w, hN, hNearEdges, hDegree, hModel, hException⟩
  · exact (four_five_width_obstruction_excludes hModel o hObstruction).elim

private theorem tight_d7_exception_profile (i : Fin 107)
    (hI : i.val = 46 ∨ i.val = 55 ∨ i.val = 82) :
    (atlasGraphOfRows (n := 7) (atlasLevel7Rows[i.val]?.getD #[])).edgeFinset.card = 7 ∧
    (Finset.univ.sum (fun j : Fin 7 => 6 - residualRootNeighborDegree 7
        (atlasLevel7Rows[i.val]?.getD #[]) j.val)) = 28 := by
  rcases hI with h | h | h
  · rw [h]
    decide +kernel
  · rw [h]
    decide +kernel
  · rw [h]
    decide +kernel

private theorem tight_d8_exception_profile (i : Fin 410) (hI : i.val = 354) :
    (atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])).edgeFinset.card = 13 ∧
    (Finset.univ.sum (fun j : Fin 8 => 7 - residualRootNeighborDegree 8
        (atlasLevel8Rows[i.val]?.getD #[]) j.val)) = 30 := by
  rw [hI]
  decide +kernel

private theorem tight_d7_root_data
    {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hMin : ∀ x, 7 ≤ G.degree x) (hEdges : G.edgeFinset.card ≤ 92)
    (v : Fin 23) (hv : G.degree v = 7)
    (hFloor15 : ∀ (B : SimpleGraph (Fin 15)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → 50 ≤ B.edgeFinset.card) :
    ∃ (i : Fin 107) (eN : Fin 7 ↪ Fin 23) (w : Fin 7 → Nat),
      univ.map eN = G.neighborFinset v ∧
      (G.induce (G.neighborFinset v : Set (Fin 23))).edgeFinset.card =
        (atlasGraphOfRows (n := 7) (atlasLevel7Rows[i.val]?.getD #[])).edgeFinset.card ∧
      (∀ j, G.degree (eN j) = 1 + residualRootNeighborDegree 7
        (atlasLevel7Rows[i.val]?.getD #[]) j.val + w j) ∧
      FourFiveRootWidthModel 15 7
        (fourFiveRootWidthBudget 7 50 92 (atlasLevel7Rows[i.val]?.getD #[]))
        (atlasLevel7Rows[i.val]?.getD #[]) w ∧
      (i.val = 46 ∨ i.val = 55 ∨ i.val = 82) := by
  have hSide : (Gᶜ.neighborFinset v).card = 15 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hSideEdges := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide
    (fun B _ hB hBc => hFloor15 B hB hBc)
  exact tight_root_projection hG hGc v hv hMin hSide hSideEdges hEdges atlasLevel7Rows
    tight_atlas7 (fun i => i.val = 46 ∨ i.val = 55 ∨ i.val = 82)
    (fun i => by simpa using four_five_width_obstruction_23_tight_degree7 i)

private theorem tight_d8_root_data
    {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hMin : ∀ x, 8 ≤ G.degree x) (hEdges : G.edgeFinset.card ≤ 92)
    (v : Fin 23) (hv : G.degree v = 8) :
    ∃ (i : Fin 410) (eN : Fin 8 ↪ Fin 23) (w : Fin 8 → Nat),
      univ.map eN = G.neighborFinset v ∧
      (G.induce (G.neighborFinset v : Set (Fin 23))).edgeFinset.card =
        (atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])).edgeFinset.card ∧
      (∀ j, G.degree (eN j) = 1 + residualRootNeighborDegree 8
        (atlasLevel8Rows[i.val]?.getD #[]) j.val + w j) ∧
      FourFiveRootWidthModel 14 8
        (fourFiveRootWidthBudget 8 41 92 (atlasLevel8Rows[i.val]?.getD #[]))
        (atlasLevel8Rows[i.val]?.getD #[]) w ∧ i.val = 354 := by
  have hSide : (Gᶜ.neighborFinset v).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hSideEdges := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide
    (fun _ _ => residual_fourteen_edges_ge_41)
  exact tight_root_projection hG hGc v hv hMin hSide hSideEdges hEdges atlasLevel8Rows
    tight_atlas8 (fun i => i.val = 354)
    (fun i => by simpa using four_five_width_obstruction_23_tight_degree8 i)

private theorem tight_degree7_neighbors
    {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hMin : ∀ x, 7 ≤ G.degree x) (hEdges : G.edgeFinset.card ≤ 92)
    (hFloor15 : ∀ (B : SimpleGraph (Fin 15)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → 50 ≤ B.edgeFinset.card)
    {v : Fin 23} (hv : G.degree v = 7) (x : Fin 23) (hx : G.Adj v x) :
    G.degree x = 7 := by
  obtain ⟨i, eN, w, hN, _, hSplit, hModel, hIndex⟩ :=
    tight_d7_root_data hG hGc hMin hEdges v hv hFloor15
  have hProfile := tight_d7_exception_profile i hIndex
  have hLowerSum : 28 ≤ ∑ j : Fin 7, w j := by
    calc
      28 = Finset.univ.sum (fun j : Fin 7 => 6 - residualRootNeighborDegree 7
          (atlasLevel7Rows[i.val]?.getD #[]) j.val) := hProfile.2.symm
      _ ≤ ∑ j : Fin 7, w j := sum_le_sum (fun j _ => hModel.rowLower j)
  have hUpperSum : ∑ j : Fin 7, w j ≤ 28 := by
    have h := hModel.total
    dsimp [fourFiveRootWidthBudget] at h
    rw [hProfile.1] at h
    omega
  have hEqSum : Finset.univ.sum (fun j : Fin 7 => 6 - residualRootNeighborDegree 7
      (atlasLevel7Rows[i.val]?.getD #[]) j.val) = ∑ j : Fin 7, w j := by
    omega
  have hPoint (j : Fin 7) : 6 - residualRootNeighborDegree 7
      (atlasLevel7Rows[i.val]?.getD #[]) j.val = w j :=
    (sum_eq_sum_iff_of_le (fun j _ => hModel.rowLower j)).mp hEqSum j (mem_univ j)
  have hDegree (j : Fin 7) : G.degree (eN j) = 7 := by
    rw [hSplit j]
    have := hPoint j
    have hCap : residualRootNeighborDegree 7
        (atlasLevel7Rows[i.val]?.getD #[]) j.val < 7 := by
      rw [residual_root_neighbor_degree_count]
      simpa using (atlasGraphOfRows (n := 7)
        (atlasLevel7Rows[i.val]?.getD #[])).degree_lt_card_verts j
    omega
  have hxN : x ∈ univ.map eN := by rw [hN]; exact (G.mem_neighborFinset v x).mpr hx
  obtain ⟨j, _, rfl⟩ := mem_map.mp hxN
  exact hDegree j

private theorem tight_degree8_neighbors
    {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hMin : ∀ x, 8 ≤ G.degree x) (hEdges : G.edgeFinset.card ≤ 92)
    {v : Fin 23} (hv : G.degree v = 8) (x : Fin 23) (hx : G.Adj v x) :
    G.degree x = 8 := by
  obtain ⟨i, eN, w, hN, _, hSplit, hModel, hIndex⟩ :=
    tight_d8_root_data hG hGc hMin hEdges v hv
  have hProfile := tight_d8_exception_profile i hIndex
  have hLowerSum : 30 ≤ ∑ j : Fin 8, w j := by
    calc
      30 = Finset.univ.sum (fun j : Fin 8 => 7 - residualRootNeighborDegree 8
          (atlasLevel8Rows[i.val]?.getD #[]) j.val) := hProfile.2.symm
      _ ≤ ∑ j : Fin 8, w j := sum_le_sum (fun j _ => hModel.rowLower j)
  have hUpperSum : ∑ j : Fin 8, w j ≤ 30 := by
    have h := hModel.total
    dsimp [fourFiveRootWidthBudget] at h
    rw [hProfile.1] at h
    omega
  have hEqSum : Finset.univ.sum (fun j : Fin 8 => 7 - residualRootNeighborDegree 8
      (atlasLevel8Rows[i.val]?.getD #[]) j.val) = ∑ j : Fin 8, w j := by
    omega
  have hPoint (j : Fin 8) : 7 - residualRootNeighborDegree 8
      (atlasLevel8Rows[i.val]?.getD #[]) j.val = w j :=
    (sum_eq_sum_iff_of_le (fun j _ => hModel.rowLower j)).mp hEqSum j (mem_univ j)
  have hDegree (j : Fin 8) : G.degree (eN j) = 8 := by
    rw [hSplit j]
    have := hPoint j
    have hCap : residualRootNeighborDegree 8
        (atlasLevel8Rows[i.val]?.getD #[]) j.val < 8 := by
      rw [residual_root_neighbor_degree_count]
      simpa using (atlasGraphOfRows (n := 8)
        (atlasLevel8Rows[i.val]?.getD #[])).degree_lt_card_verts j
    omega
  have hxN : x ∈ univ.map eN := by rw [hN]; exact (G.mem_neighborFinset v x).mpr hx
  obtain ⟨j, _, rfl⟩ := mem_map.mp hxN
  exact hDegree j

private theorem tight_d8_all_link_edges_13
    {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hMin : ∀ x, 8 ≤ G.degree x) (hEdges : G.edgeFinset.card ≤ 92)
    (x : Fin 23) (hx : G.degree x = 8) :
    (G.induce (G.neighborFinset x : Set (Fin 23))).edgeFinset.card = 13 := by
  obtain ⟨i, _, _, _, hNearEdges, _, _, hIndex⟩ := tight_d8_root_data hG hGc hMin hEdges x hx
  have hProfile := tight_d8_exception_profile i hIndex
  exact hNearEdges.trans hProfile.1

/-- With the checked order-15 and order-16 four-four floors, every (4,5) graph
of order 23 has at least 93 edges. -/
theorem residual_twenty_three_edges_ge_93_tight
    {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFloor15 : ∀ (B : SimpleGraph (Fin 15)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → 50 ≤ B.edgeFinset.card)
    (hFloor16 : ∀ (B : SimpleGraph (Fin 16)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → 60 ≤ B.edgeFinset.card) :
    93 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  obtain ⟨v, _, hvMin⟩ := exists_min_image (univ : Finset (Fin 23)) (fun x => G.degree x) univ_nonempty
  have hMin (x : Fin 23) : G.degree v ≤ G.degree x := hvMin x (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 22 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hSideSize : (Gᶜ.neighborFinset v).card ≤ 17 :=
    clique_free_independence_three_card_le_seventeen hG
      (fun J hJ hInd => four_five_root_nonneighbors_independence_le_three hGc v hJ hInd)
  have hTotal := sum_le_sum (s := (univ : Finset (Fin 23))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hTotal
  have hLower : 5 ≤ G.degree v := by omega
  have hUpper : G.degree v ≤ 8 := by omega
  interval_cases hd : G.degree v
  · have hS : (Gᶜ.neighborFinset v).card = 17 := by rw [hSide]
    have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
      (fun _ _ => four_four_seventeen_coarse_floor)
    obtain ⟨i, _, _, _, _, _, hModel, hEx⟩ :=
      tight_root_projection hG hGc v hd (fun x => by have hx := hMin x; omega) hS hFloor
        (by omega) atlasLevel5Rows tight_atlas5 (fun _ => False) (fun (i : Fin 14) => by
          simpa using four_five_width_obstruction_23_tight_degree5 i)
    exact hEx.elim
  · have hS : (Gᶜ.neighborFinset v).card = 16 := by rw [hSide]
    have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
      (fun B _ hB hBc => hFloor16 B hB hBc)
    obtain ⟨i, _, _, _, _, _, hModel, hEx⟩ :=
      tight_root_projection hG hGc v hd (fun x => by have hx := hMin x; omega) hS hFloor
        (by omega) atlasLevel6Rows tight_atlas6 (fun _ => False) (fun (i : Fin 38) => by
          simpa using four_five_width_obstruction_23_tight_degree6 i)
    exact hEx.elim
  · have hS : (Gᶜ.neighborFinset v).card = 15 := by rw [hSide]
    have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
      (fun B _ hB hBc => hFloor15 B hB hBc)
    have hClosed : ∀ a, G.degree a = 7 → ∀ b, G.Adj a b → G.degree b = 7 := by
      intro a ha b hab
      exact tight_degree7_neighbors hG hGc (fun x => by have hx := hMin x; omega)
        (by omega) hFloor15 ha b hab
    have hAll := four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide)
      (fun x => by have hx := hMin x; omega) hd hClosed
    have hDegreeSum : (∑ x : Fin 23, G.degree x) = 23 * 7 := by
      simp [hAll, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    rw [G.sum_degrees_eq_twice_card_edges] at hDegreeSum
    omega
  · have hS : (Gᶜ.neighborFinset v).card = 14 := by rw [hSide]
    have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
      (fun _ _ => residual_fourteen_edges_ge_41)
    have hClosed : ∀ a, G.degree a = 8 → ∀ b, G.Adj a b → G.degree b = 8 := by
      intro a ha b hab
      exact tight_degree8_neighbors hG hGc (fun x => by have hx := hMin x; omega)
        (by omega) ha b hab
    have hAll := four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide)
      (fun x => by have hx := hMin x; omega) hd hClosed
    have hLink (x : Fin 23) :
        (G.induce (G.neighborFinset x : Set (Fin 23))).edgeFinset.card = 13 :=
      tight_d8_all_link_edges_13 hG hGc (fun x => by have hx := hMin x; omega)
        (by omega) x (hAll x)
    have hSum : (∑ x : Fin 23,
        (G.induce (G.neighborFinset x : Set (Fin 23))).edgeFinset.card) = 23 * 13 := by
      simp [hLink, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    have hDiv := three_dvd_sum_neighbor_edge_counts G
    rw [hSum] at hDiv
    norm_num at hDiv

end Erdos151.Order67
