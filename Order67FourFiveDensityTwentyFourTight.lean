import Order67FourFiveRootWidthDensity
import Order67FourFiveWidth24TightD6Certificates
import Order67FourFiveWidth24TightD7Certificates
import Order67FourFiveWidth24TightD8Certificates
import Order67TriangleFreeAtlasEightComplete
import Order67ResidualFifteenFortyNineTripleCertificate
import Order67ResidualSixteenCheckedCached
import Order67ResidualDensityTwelveFourRootSemantics
import Order67FourFiveClosedDegree

/-! Order-24 width saturation under a 102-edge cap. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem twenty_four_nonneighbors_size_le_17 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin 24) :
    (Gᶜ.neighborFinset v).card ≤ 17 :=
  clique_free_independence_three_card_le_seventeen hG
    (fun _ hSub hInd => four_five_root_nonneighbors_independence_le_three hGc v hSub hInd)

private theorem twenty_four_d6_root_impossible {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 102) (v : Fin 24) (hv : G.degree v = 6)
    (hMin : ∀ x, 6 ≤ G.degree x) : False := by
  have hS : (Gᶜ.neighborFinset v).card = 17 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => four_four_seventeen_coarse_floor)
  exact four_five_root_width_budget_impossible (limit := 102) hG hGc v hv hMin hS hFloor hEdges
    atlasLevel6Rows atlasEightCover6 (fun i => by
      simpa using four_five_width24_obstruction_degree6 i)

private theorem twenty_four_d7_root_impossible {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 102) (v : Fin 24) (hv : G.degree v = 7)
    (hMin : ∀ x, 7 ≤ G.degree x) : False := by
  have hS : (Gᶜ.neighborFinset v).card = 16 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_sixteen_edges_ge_60)
  exact four_five_root_width_budget_impossible (limit := 102) hG hGc v hv hMin hS hFloor hEdges
    atlasLevel7Rows atlasEightCover7 (fun i => by
      simpa using four_five_width24_obstruction_degree7 i)

private theorem twenty_four_d8_exception_profile (i : Fin 410)
    (hI : i.val = 214 ∨ i.val = 215) :
    (atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])).edgeFinset.card = 12 ∧
      (Finset.univ.sum (fun j : Fin 8 => 7 - residualRootNeighborDegree 8
        (atlasLevel8Rows[i.val]?.getD #[]) j.val)) = 32 := by
  rcases hI with h | h
  · rw [h]
    decide +kernel
  · rw [h]
    decide +kernel

private theorem twenty_four_d8_root_data {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hMin : ∀ x, 8 ≤ G.degree x) (hEdges : G.edgeFinset.card ≤ 102)
    (v : Fin 24) (hv : G.degree v = 8) :
    ∃ (i : Fin 410) (eN : Fin 8 ↪ Fin 24) (w : Fin 8 → Nat),
      univ.map eN = G.neighborFinset v ∧
      (G.induce (G.neighborFinset v : Set (Fin 24))).edgeFinset.card =
        (atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])).edgeFinset.card ∧
      (∀ j, G.degree (eN j) = 1 + residualRootNeighborDegree 8
        (atlasLevel8Rows[i.val]?.getD #[]) j.val + w j) ∧
      FourFiveRootWidthModel 15 8
        (fourFiveRootWidthBudget 8 50 102 (atlasLevel8Rows[i.val]?.getD #[]))
        (atlasLevel8Rows[i.val]?.getD #[]) w ∧
      (i.val = 214 ∨ i.val = 215) := by
  have hSide : (Gᶜ.neighborFinset v).card = 15 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide
    (fun _ _ => residual_fifteen_edges_ge_50)
  obtain ⟨i, eN, w, hN, hLink, hDeg, hModel⟩ :=
    four_five_root_width_atlas hG hGc v hv hMin hSide hFloor hEdges
      atlasLevel8Rows atlasEightCover8
  have hCase := four_five_width24_obstruction_degree8 i
  dsimp only at hCase
  rcases hCase with hi | ⟨o, ho⟩
  · exact ⟨i, eN, w, hN, hLink, hDeg, hModel, hi⟩
  · exact (four_five_width_obstruction_excludes hModel o ho).elim

private theorem twenty_four_d8_neighbors_are_eight {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hMin : ∀ x, 8 ≤ G.degree x) (hEdges : G.edgeFinset.card ≤ 102)
    {v : Fin 24} (hv : G.degree v = 8) (x : Fin 24) (hx : G.Adj v x) :
    G.degree x = 8 := by
  obtain ⟨i, eN, w, hN, hLink, hDeg, hModel, hIndex⟩ :=
    twenty_four_d8_root_data hG hGc hMin hEdges v hv
  have hProfile := twenty_four_d8_exception_profile i hIndex
  have hLower : 32 ≤ ∑ j : Fin 8, w j := by
    calc
      32 = Finset.univ.sum (fun j : Fin 8 => 7 - residualRootNeighborDegree 8
          (atlasLevel8Rows[i.val]?.getD #[]) j.val) := hProfile.2.symm
      _ ≤ ∑ j : Fin 8, w j := sum_le_sum (fun j _ => hModel.rowLower j)
  have hUpper : ∑ j : Fin 8, w j ≤ 32 := by
    have h := hModel.total
    dsimp [fourFiveRootWidthBudget] at h
    rw [hProfile.1] at h
    omega
  have hEq : Finset.univ.sum (fun j : Fin 8 => 7 - residualRootNeighborDegree 8
      (atlasLevel8Rows[i.val]?.getD #[]) j.val) = ∑ j : Fin 8, w j := by omega
  have hPoint (j : Fin 8) : 7 - residualRootNeighborDegree 8
      (atlasLevel8Rows[i.val]?.getD #[]) j.val = w j :=
    (sum_eq_sum_iff_of_le (fun j _ => hModel.rowLower j)).mp hEq j (mem_univ j)
  have hDegree (j : Fin 8) : G.degree (eN j) = 8 := by
    rw [hDeg j]
    have hPointJ := hPoint j
    have hCap : residualRootNeighborDegree 8
        (atlasLevel8Rows[i.val]?.getD #[]) j.val < 8 := by
      rw [residual_root_neighbor_degree_count]
      simpa using (atlasGraphOfRows (n := 8)
        (atlasLevel8Rows[i.val]?.getD #[])).degree_lt_card_verts j
    omega
  have hxN : x ∈ univ.map eN := by rw [hN]; exact (G.mem_neighborFinset v x).mpr hx
  obtain ⟨j, _, rfl⟩ := mem_map.mp hxN
  exact hDegree j

private theorem sparse_twenty_four_min_degree_ge_eight {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 102) : ∀ x, 8 ≤ G.degree x := by
  obtain ⟨v, _, hvMin⟩ := exists_min_image (univ : Finset (Fin 24)) (fun x => G.degree x) univ_nonempty
  have hMin (x : Fin 24) : G.degree v ≤ G.degree x := hvMin x (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 23 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hSideSize := twenty_four_nonneighbors_size_le_17 hG hGc v
  have hLower : 6 ≤ G.degree v := by rw [hSide] at hSideSize; omega
  have hTotal := sum_le_sum (s := (univ : Finset (Fin 24))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hTotal
  have hUpper : G.degree v ≤ 8 := by omega
  interval_cases hd : G.degree v
  · exact False.elim (twenty_four_d6_root_impossible hG hGc hEdges v hd
      (fun y => by have h := hMin y; omega))
  · exact False.elim (twenty_four_d7_root_impossible hG hGc hEdges v hd
      (fun y => by have h := hMin y; omega))
  · intro x
    have hx := hMin x
    omega

/-- With the order-24 101-edge floor, a 102-edge graph is impossible: the only
remaining minimum-degree case saturates its width budget and becomes 8-regular. -/
theorem residual_twenty_four_edges_ge_103_tight {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hBase : 101 ≤ G.edgeFinset.card) :
    103 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  have hEdges : G.edgeFinset.card ≤ 102 := by omega
  have hMin8 := sparse_twenty_four_min_degree_ge_eight hG hGc hEdges
  obtain ⟨v, _, hvMin⟩ := exists_min_image (univ : Finset (Fin 24)) (fun x => G.degree x) univ_nonempty
  have hMin (x : Fin 24) : G.degree v ≤ G.degree x := hvMin x (mem_univ _)
  have hTotal := sum_le_sum (s := (univ : Finset (Fin 24))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hTotal
  have hv : G.degree v = 8 := by have h := hMin8 v; omega
  have hClosed : ∀ a, G.degree a = 8 → ∀ b, G.Adj a b → G.degree b = 8 := by
    intro a ha b hab
    exact twenty_four_d8_neighbors_are_eight hG hGc hMin8 hEdges ha b hab
  have hAll : ∀ x, G.degree x = 8 := by
    intro x
    exact four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide)
      hMin8 hv hClosed x
  have hDegreeSum : (∑ x : Fin 24, G.degree x) = 24 * 8 := by
    simp [hAll, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
  rw [G.sum_degrees_eq_twice_card_edges] at hDegreeSum
  omega

end Erdos151.Order67
