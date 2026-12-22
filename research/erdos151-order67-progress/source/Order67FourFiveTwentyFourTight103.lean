import Order67FourFiveRootWidthDensity
import Order67FourFiveWidth24TightD6Certificates
import Order67FourFiveWidth24TightD7Certificates
import Order67FourFiveWidth24TightD8Certificates
import Order67TriangleFreeAtlasEightComplete
import Order67ResidualFifteenFortyNineTripleCertificate
import Order67ResidualSixteenCheckedCached
import Order67FourFiveClosedDegree
import Order67FourFiveTwentyFourTight103D6Block0
import Order67FourFiveTwentyFourTight103D6Block16
import Order67FourFiveTwentyFourTight103D6Block32
import Order67FourFiveTwentyFourTight103D7Block0
import Order67FourFiveTwentyFourTight103D7Block16
import Order67FourFiveTwentyFourTight103D7Block32
import Order67FourFiveTwentyFourTight103D7Block48
import Order67FourFiveTwentyFourTight103D7Block64
import Order67FourFiveTwentyFourTight103D7Block80
import Order67FourFiveTwentyFourTight103D7Block96

/-! Pure root and degree reductions at the order-24, 103-edge cap. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem twentyfour_nonneighbors_size_le_17 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin 24) :
    (Gᶜ.neighborFinset v).card ≤ 17 :=
  clique_free_independence_three_card_le_seventeen hG
    (fun _ hSub hInd => four_five_root_nonneighbors_independence_le_three hGc v hSub hInd)

private theorem d6_obstruction_at_103 (i : Fin 38) :
    let n := atlasLevel6Rows[i.val]?.getD #[]
    ∃ o, fourFiveWidthObstructionCheck 17 6
      (fourFiveRootWidthBudget 6 68 103 n) n o = true := by
  by_cases h16 : i.val < 16
  · let j : Fin 16 := ⟨i.val, h16⟩
    have hj : j.val = i.val := rfl
    refine ⟨width24Obstructions_6_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa [hj] using d6_width24_checks_103_0 j
  by_cases h32 : i.val < 32
  · let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    refine ⟨width24Obstructions_6_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using d6_width24_checks_103_16 j
  let j : Fin 6 := ⟨i.val - 32, by omega⟩
  have hj : 32 + j.val = i.val := by dsimp [j]; omega
  refine ⟨width24Obstructions_6_32[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using d6_width24_checks_103_32 j

private theorem d7_obstruction_at_103 (i : Fin 107) :
    let n := atlasLevel7Rows[i.val]?.getD #[]
    i.val = 40 ∨ ∃ o, fourFiveWidthObstructionCheck 16 7
      (fourFiveRootWidthBudget 7 60 103 n) n o = true := by
  by_cases h16 : i.val < 16
  · let j : Fin 16 := ⟨i.val, h16⟩
    have hj : j.val = i.val := rfl
    refine Or.inr ⟨width24Obstructions_7_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa [hj] using d7_width24_checks_103_0 j
  by_cases h32 : i.val < 32
  · let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    refine Or.inr ⟨width24Obstructions_7_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using d7_width24_checks_103_16 j
  by_cases h48 : i.val < 48
  · let j : Fin 16 := ⟨i.val - 32, by omega⟩
    have hj : 32 + j.val = i.val := by dsimp [j]; omega
    by_cases h40 : i.val = 40
    · exact Or.inl h40
    · refine Or.inr ⟨width24Obstructions_7_32[j.val]?.getD (.independent ∅), ?_⟩
      simpa only [hj] using d7_width24_checks_103_32 j (by omega)
  by_cases h64 : i.val < 64
  · let j : Fin 16 := ⟨i.val - 48, by omega⟩
    have hj : 48 + j.val = i.val := by dsimp [j]; omega
    refine Or.inr ⟨width24Obstructions_7_48[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using d7_width24_checks_103_48 j
  by_cases h80 : i.val < 80
  · let j : Fin 16 := ⟨i.val - 64, by omega⟩
    have hj : 64 + j.val = i.val := by dsimp [j]; omega
    refine Or.inr ⟨width24Obstructions_7_64[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using d7_width24_checks_103_64 j
  by_cases h96 : i.val < 96
  · let j : Fin 16 := ⟨i.val - 80, by omega⟩
    have hj : 80 + j.val = i.val := by dsimp [j]; omega
    refine Or.inr ⟨width24Obstructions_7_80[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using d7_width24_checks_103_80 j
  let j : Fin 11 := ⟨i.val - 96, by omega⟩
  have hj : 96 + j.val = i.val := by dsimp [j]; omega
  refine Or.inr ⟨width24Obstructions_7_96[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using d7_width24_checks_103_96 j

private theorem twentyfour_d7_exception_rows :
    atlasLevel7Rows[40]?.getD #[] = #[2, 1, 24, 36, 68, 72, 48] := by decide

private theorem twentyfour_d7_exception_link_degree (i : Fin 7) :
    residualRootNeighborDegree 7 #[2, 1, 24, 36, 68, 72, 48] i.val =
      if i.val < 2 then 1 else 2 := by
  fin_cases i <;> decide

private theorem twentyfour_d7_exception_neighbors_are_seven {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 103) (hMin : ∀ x, 7 ≤ G.degree x)
    (v : Fin 24) (hv : G.degree v = 7) : ∀ y, G.Adj v y → G.degree y = 7 := by
  have hSide : (Gᶜ.neighborFinset v).card = 16 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide
    (fun _ _ => residual_sixteen_edges_ge_60)
  obtain ⟨i, eN, w, hN, hNear, hDegrees, hAdj, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc v hv hMin hSide hFloor hEdges
      atlasLevel7Rows atlasEightCover7
  have hCase := d7_obstruction_at_103 i
  dsimp only at hCase
  rcases hCase with hi | ⟨o, ho⟩
  · have hRows : atlasLevel7Rows[i.val]?.getD #[] = #[2, 1, 24, 36, 68, 72, 48] := by
      rw [hi]
      exact twentyfour_d7_exception_rows
    have hBudget : fourFiveRootWidthBudget 7 60 103 #[2, 1, 24, 36, 68, 72, 48] = 30 := by decide
    have hLowerSum : (∑ j : Fin 7, if j.val < 2 then 5 else 4) = 30 := by decide
    have hModel' : FourFiveRootWidthModel 16 7 30
        #[2, 1, 24, 36, 68, 72, 48] w := by
      simpa [hRows, hBudget] using hModel
    have hLow (j : Fin 7) : (if j.val < 2 then 5 else 4) ≤ w j := by
      have h := hModel'.rowLower j
      rw [twentyfour_d7_exception_link_degree] at h
      by_cases hj : j.val < 2 <;> simp [hj] at h ⊢ <;> omega
    have hSumEq : (∑ j : Fin 7, if j.val < 2 then 5 else 4) = ∑ j : Fin 7, w j := by
      have hle : (∑ j : Fin 7, if j.val < 2 then 5 else 4) ≤ ∑ j : Fin 7, w j :=
        sum_le_sum (s := (univ : Finset (Fin 7))) (fun j _ => hLow j)
      rw [hLowerSum] at hle
      have hu := hModel'.total
      omega
    have hPoint := (Finset.sum_eq_sum_iff_of_le (fun j _ => hLow j)).mp hSumEq
    intro y hxy
    have hy : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr hxy
    rw [← hN] at hy
    obtain ⟨j, _, hEq⟩ := mem_map.mp hy
    have : eN j = y := hEq
    subst y
    have hD := hDegrees j
    rw [hRows, twentyfour_d7_exception_link_degree] at hD
    rw [(hPoint j (mem_univ j)).symm] at hD
    split at hD <;> omega
  · exact (four_five_width_obstruction_excludes hModel o ho).elim

private theorem twentyfour_d6_root_impossible_at_103 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 103) (v : Fin 24) (hv : G.degree v = 6)
    (hMin : ∀ x, 6 ≤ G.degree x) : False := by
  have hSide : (Gᶜ.neighborFinset v).card = 17 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide
    (fun _ _ => four_four_seventeen_coarse_floor)
  exact four_five_root_width_budget_impossible (limit := 103) hG hGc v hv hMin hSide hFloor hEdges
    atlasLevel6Rows atlasEightCover6 (fun i => d6_obstruction_at_103 i)

private theorem twentyfour_d7_root_impossible_at_103 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hBase : 101 ≤ G.edgeFinset.card) (hEdges : G.edgeFinset.card ≤ 103)
    (v : Fin 24) (hv : G.degree v = 7) (hMin : ∀ x, 7 ≤ G.degree x) : False := by
  have hClosed : ∀ a, G.degree a = 7 → ∀ b, G.Adj a b → G.degree b = 7 := by
    intro a ha b hab
    exact twentyfour_d7_exception_neighbors_are_seven hG hGc hEdges hMin a ha b hab
  have hRegular := four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide)
    hMin hv hClosed
  have hSum := G.sum_degrees_eq_twice_card_edges
  simp only [hRegular, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hSum
  omega

open Classical in
/-- With a 101-edge lower floor and a 103-edge cap, the minimum degree is at least eight. -/
theorem sparse_twentyfour_min_degree_ge_eight_at_103 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hBase : 101 ≤ G.edgeFinset.card) (hEdges : G.edgeFinset.card ≤ 103) :
    ∀ x, 8 ≤ G.degree x := by
  obtain ⟨v, _, hvMin⟩ := exists_min_image (univ : Finset (Fin 24)) (fun x => G.degree x) univ_nonempty
  have hMin (x : Fin 24) : G.degree v ≤ G.degree x := hvMin x (mem_univ _)
  have hSide : (Gᶜ.neighborFinset v).card = 23 - G.degree v := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hSideSize := twentyfour_nonneighbors_size_le_17 hG hGc v
  have hLower : 6 ≤ G.degree v := by rw [hSide] at hSideSize; omega
  have hSum := sum_le_sum (s := (univ : Finset (Fin 24))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hSum
  have hUpper : G.degree v ≤ 8 := by omega
  interval_cases hd : G.degree v
  · exact False.elim (twentyfour_d6_root_impossible_at_103 hG hGc hEdges v hd
      (fun y => by have hy := hMin y; omega))
  · exact False.elim (twentyfour_d7_root_impossible_at_103 hG hGc hBase hEdges v hd
      (fun y => by have hy := hMin y; omega))
  · intro x
    have hx := hMin x
    omega

private theorem twentyfour_d8_root_neighbors_are_eight_from_far51 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 103) (hMin : ∀ x, 8 ≤ G.degree x)
    (v : Fin 24) (hv : G.degree v = 8)
    (hFar : 51 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card) :
    ∀ y, G.Adj v y → G.degree y = 8 := by
  have hSide : (Gᶜ.neighborFinset v).card = 15 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  obtain ⟨i, eN, w, hN, hLink, hDegrees, hAdj, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc v hv hMin hSide hFar hEdges
      atlasLevel8Rows atlasEightCover8
  have hBudgetEq (N : Array Nat) :
      fourFiveRootWidthBudget 8 51 103 N = fourFiveRootWidthBudget 8 50 102 N := by
    unfold fourFiveRootWidthBudget
    omega
  have hModelOld : FourFiveRootWidthModel 15 8
      (fourFiveRootWidthBudget 8 50 102 (atlasLevel8Rows[i.val]?.getD #[]))
      (atlasLevel8Rows[i.val]?.getD #[]) w := by
    simpa only [hBudgetEq] using hModel
  have hCase := four_five_width24_obstruction_degree8 i
  dsimp only at hCase
  rcases hCase with hi | ⟨o, ho⟩
  · have hProfile :
      (atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])).edgeFinset.card = 12 ∧
      (Finset.univ.sum (fun j : Fin 8 => 7 - residualRootNeighborDegree 8
        (atlasLevel8Rows[i.val]?.getD #[]) j.val)) = 32 := by
      rcases hi with hi | hi
      · rw [hi]; decide +kernel
      · rw [hi]; decide +kernel
    have hBudget : fourFiveRootWidthBudget 8 50 102
        (atlasLevel8Rows[i.val]?.getD #[]) = 32 := by
      have hCard := hProfile.1
      unfold fourFiveRootWidthBudget
      rw [hCard]
    have hLower : (Finset.univ.sum (fun j : Fin 8 => 7 - residualRootNeighborDegree 8
        (atlasLevel8Rows[i.val]?.getD #[]) j.val)) ≤ ∑ j : Fin 8, w j :=
      sum_le_sum (s := (univ : Finset (Fin 8))) (fun j _ => hModelOld.rowLower j)
    rw [hProfile.2] at hLower
    have hSumEq : (Finset.univ.sum (fun j : Fin 8 => 7 - residualRootNeighborDegree 8
        (atlasLevel8Rows[i.val]?.getD #[]) j.val)) = ∑ j : Fin 8, w j := by
      have hu := hModelOld.total
      rw [hBudget] at hu
      omega
    have hPoint := (Finset.sum_eq_sum_iff_of_le (fun j _ => hModelOld.rowLower j)).mp hSumEq
    intro y hxy
    have hy : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr hxy
    rw [← hN] at hy
    obtain ⟨j, _, hEq⟩ := mem_map.mp hy
    have : eN j = y := hEq
    subst y
    have hD := hDegrees j
    have hW := (hPoint j (mem_univ j)).symm
    rw [hW] at hD
    have hLinkSmall : residualRootNeighborDegree 8
        (atlasLevel8Rows[i.val]?.getD #[]) j.val < 8 := by
      rw [residual_root_neighbor_degree_count]
      exact (atlasGraphOfRows (n := 8)
        (atlasLevel8Rows[i.val]?.getD #[])).degree_lt_card_verts j
    omega
  · exact (four_five_width_obstruction_excludes hModelOld o ho).elim

/-- At the 103-edge equality case, a mixed degree-eight root must have an
exterior attaining the 50-edge order-15 floor. -/
theorem four_five_twentyfour_tight_root_has_exterior_50 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card = 103) :
    ∃ v y : Fin 24, G.degree v = 8 ∧ G.Adj v y ∧ 9 ≤ G.degree y ∧
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card = 50 := by
  have hMin := sparse_twentyfour_min_degree_ge_eight_at_103 hG hGc (by omega) (by omega)
  have hSome8 : ∃ v : Fin 24, G.degree v = 8 := by
    by_contra hNone
    have hAll (x : Fin 24) : 9 ≤ G.degree x := by
      have hx := hMin x
      have hne : G.degree x ≠ 8 := fun he => hNone ⟨x, he⟩
      omega
    have h := sum_le_sum (s := (univ : Finset (Fin 24))) (fun x _ => hAll x)
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h
    omega
  have hMixed : ∃ v y : Fin 24, G.degree v = 8 ∧ G.Adj v y ∧ 9 ≤ G.degree y := by
    by_contra hNoMixed
    obtain ⟨v, hv⟩ := hSome8
    have hClosed : ∀ a, G.degree a = 8 → ∀ b, G.Adj a b → G.degree b = 8 := by
      intro a ha b hab
      have hn : ¬ 9 ≤ G.degree b := by
        intro hb
        exact hNoMixed ⟨a, b, ha, ⟨hab, hb⟩⟩
      have h := hMin b
      omega
    have hRegular := four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide)
      hMin hv hClosed
    have hSum := G.sum_degrees_eq_twice_card_edges
    simp only [hRegular, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hSum
    omega
  obtain ⟨v, y, hv, hxy, hy⟩ := hMixed
  have hSide : (Gᶜ.neighborFinset v).card = 15 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFar := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide
    (fun _ _ => residual_fifteen_edges_ge_50)
  have hFarEq : (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card = 50 := by
    by_contra hNot
    have hFar51 : 51 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card := by omega
    have hNeighbors := twentyfour_d8_root_neighbors_are_eight_from_far51
      hG hGc (by simpa [hEdges]) hMin v hv hFar51
    have hEq := hNeighbors y hxy
    omega
  exact ⟨v, y, hv, hxy, hy, hFarEq⟩

end Erdos151.Order67
