import Order67FourFiveRootWidthDensity
import Order67FourFiveSparseMiddleMinimumDegree
import Order67FourFiveSparseMiddleDensity
import Order67FourFiveWidth21Certificates
import Order67FourFiveClosedDegree
import Order67ResidualFourteenTripleCertificate
import Order67TriangleFreeAtlasEightComplete
import Order67FourFiveTwentyOneTightD6Block0
import Order67FourFiveTwentyOneTightD6Block16
import Order67FourFiveTwentyOneTightD6Block32

/-! The order-21 edge lower bound and its tight root case. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem d6_width_obstruction_72 (i : Fin 38) (hi : i.val ≠ 9) :
    let neighbors := atlasLevel6Rows[i.val]?.getD #[]
    ∃ o, fourFiveWidthObstructionCheck 14 6
      (fourFiveRootWidthBudget 6 41 72 neighbors) neighbors o = true := by
  by_cases h0 : i.val < 16
  · have hUpper := h0
    let j : Fin 16 := ⟨i.val, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions21_6_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using d6_width_checks_72_block0 j (by simpa [j] using hi)
  by_cases h16 : i.val < 32
  · have hUpper := h16
    let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions21_6_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using d6_width_checks_72_block16 j
  have hLower : 32 ≤ i.val := by omega
  let j : Fin 6 := ⟨i.val - 32, by omega⟩
  have hj : 32 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions21_6_32[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using d6_width_checks_72_block32 j

private def d6ExceptionalRows : Array Nat := #[0, 12, 18, 34, 36, 24]

private theorem d6_exceptional_link_degrees (i : Fin 6) :
    residualRootNeighborDegree 6 d6ExceptionalRows i.val =
      if i.val = 0 then 0 else 2 := by
  fin_cases i <;> decide

private theorem d6_exceptional_profile (w : Fin 6 → Nat)
    (hModel : FourFiveRootWidthModel 14 6 20 d6ExceptionalRows w) :
    ∀ i : Fin 6, w i = if i.val = 0 then 5 else 3 := by
  have hDeg : ∀ i : Fin 6,
      residualRootNeighborDegree 6 d6ExceptionalRows i.val = if i.val = 0 then 0 else 2 := by
    decide
  have hLower (i : Fin 6) : (if i.val = 0 then 5 else 3) ≤ w i := by
    have h := hModel.rowLower i
    rw [hDeg] at h
    by_cases hz : i.val = 0 <;> simp [hz] at h ⊢ <;> omega
  have hSumLower : (∑ i : Fin 6, (if i.val = 0 then 5 else 3)) = 20 := by decide
  have hSumEq : (∑ i : Fin 6, (if i.val = 0 then 5 else 3)) = ∑ i : Fin 6, w i := by
    have hle : (∑ i : Fin 6, (if i.val = 0 then 5 else 3)) ≤ ∑ i : Fin 6, w i :=
      sum_le_sum fun i _ => hLower i
    have hu := hModel.total
    rw [hSumLower] at hle
    omega
  have hPoint := (Finset.sum_eq_sum_iff_of_le (fun i _ => hLower i)).mp hSumEq
  intro i
  exact (hPoint i (mem_univ _)).symm

private theorem d6_root_neighbors_have_degree_six {G : SimpleGraph (Fin 21)}
    [DecidableRel G.Adj] {floor limit : Nat} (hShift : limit = floor + 31)
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ limit) (hMin : ∀ x, 6 ≤ G.degree x)
    (x : Fin 21) (hx : G.degree x = 6)
    (hFar : floor ≤ (G.induce (Gᶜ.neighborFinset x : Set (Fin 21))).edgeFinset.card) :
    ∀ y, G.Adj x y → G.degree y = 6 := by
  have hSide : (Gᶜ.neighborFinset x).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  obtain ⟨i, eN, w, hN, hNear, hDegrees, hAdj, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc x hx hMin hSide hFar hEdges
      atlasLevel6Rows atlasEightCover6
  have hOldBudget (N : Array Nat) :
      fourFiveRootWidthBudget 6 floor limit N = fourFiveRootWidthBudget 6 41 72 N := by
    unfold fourFiveRootWidthBudget
    omega
  have hModelOld : FourFiveRootWidthModel 14 6
      (fourFiveRootWidthBudget 6 41 72 (atlasLevel6Rows[i.val]?.getD #[]))
      (atlasLevel6Rows[i.val]?.getD #[]) w := by
    simpa only [hOldBudget] using hModel
  by_cases hi : i.val = 9
  · have hRows : atlasLevel6Rows[i.val]?.getD #[] = d6ExceptionalRows := by
      have hi' : i = ⟨9, by decide⟩ := Fin.ext hi
      subst i
      decide
    have hBudget : fourFiveRootWidthBudget 6 41 72 d6ExceptionalRows = 20 := by decide
    have hModel' : FourFiveRootWidthModel 14 6 20 d6ExceptionalRows w := by
      simpa [hRows, hBudget] using hModelOld
    have hw := d6_exceptional_profile w hModel'
    intro y hxy
    have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    rw [← hN] at hy
    obtain ⟨j, hj, hEq⟩ := mem_map.mp hy
    have : eN j = y := hEq
    subst y
    have hD := hDegrees j
    rw [hRows] at hD
    have hLink := d6_exceptional_link_degrees j
    rw [hLink, hw j] at hD
    split at hD <;> omega
  · obtain ⟨o, ho⟩ := d6_width_obstruction_72 i hi
    exact (four_five_width_obstruction_excludes hModelOld o ho).elim

open Classical in
/-- Every order-21 `(4,5)` graph has at least 73 edges. -/
theorem four_five_twenty_one_edges_ge_73 {G : SimpleGraph (Fin 21)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) :
    73 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  have hEdges : G.edgeFinset.card ≤ 72 := by omega
  have hFloor : 72 ≤ G.edgeFinset.card :=
    residual_twenty_one_edges_ge_72_of_fourteen_density hG hGc
      (fun B _ hB hBc => residual_fourteen_edges_ge_41 (G := B) hB hBc)
  have hMin := sparse_twenty_one_min_degree_ge_six hG hGc (by omega)
  have hClosed : ∀ a, G.degree a = 6 → ∀ b, G.Adj a b → G.degree b = 6 := by
    intro a ha b hab
    have hS : (Gᶜ.neighborFinset a).card = 14 := by
      rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, ha]
    have hFar := four_five_root_nonneighbor_edge_floor_of hG hGc a hS
      (fun _ _ => residual_fourteen_edges_ge_41)
    exact d6_root_neighbors_have_degree_six (by norm_num) hG hGc hEdges hMin a ha hFar b hab
  obtain ⟨v, hv⟩ : ∃ v : Fin 21, G.degree v = 6 := by
    by_contra hNone
    have hSum := G.sum_degrees_eq_twice_card_edges
    have hAll (x : Fin 21) : 7 ≤ G.degree x := by
      have hx := hMin x
      have hn := hNone
      have hne : G.degree x ≠ 6 := by
        intro he
        exact hNone ⟨x, he⟩
      omega
    have h := sum_le_sum (s := (univ : Finset (Fin 21))) (fun x _ => hAll x)
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h
    omega
  have hRegular := four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide)
    hMin hv hClosed
  have hSum := G.sum_degrees_eq_twice_card_edges
  simp only [hRegular, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hSum
  omega

private theorem d6_higher_neighbor_far_side_eq_41 {G : SimpleGraph (Fin 21)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card = 73) (hMin : ∀ x, 6 ≤ G.degree x)
    (x y : Fin 21) (hx : G.degree x = 6) (hxy : G.Adj x y) (hy : 7 ≤ G.degree y) :
    (G.induce (Gᶜ.neighborFinset x : Set (Fin 21))).edgeFinset.card = 41 := by
  have hSide : (Gᶜ.neighborFinset x).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  have hFar := four_five_root_nonneighbor_edge_floor_of hG hGc x hSide
    (fun _ _ => residual_fourteen_edges_ge_41)
  by_contra hNot
  have hFar42 : 42 ≤ (G.induce (Gᶜ.neighborFinset x : Set (Fin 21))).edgeFinset.card := by omega
  have hNeighbors := d6_root_neighbors_have_degree_six (floor := 42) (limit := 73)
    (by norm_num) hG hGc (by simpa [hEdges]) hMin x hx hFar42
  have hEq := hNeighbors y hxy
  omega

/-- At the order-21 equality case, some degree-six root with a higher-degree
neighbor has a 14-vertex exterior attaining the exact 41-edge floor. -/
theorem four_five_twenty_one_tight_root_has_exterior_41 {G : SimpleGraph (Fin 21)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card = 73) :
    ∃ x y : Fin 21, G.degree x = 6 ∧ G.Adj x y ∧ 7 ≤ G.degree y ∧
      (G.induce (Gᶜ.neighborFinset x : Set (Fin 21))).edgeFinset.card = 41 := by
  have hMin := sparse_twenty_one_min_degree_ge_six hG hGc (by omega)
  have hSome6 : ∃ x : Fin 21, G.degree x = 6 := by
    by_contra hNone
    have hAll (x : Fin 21) : 7 ≤ G.degree x := by
      have hx := hMin x
      have hne : G.degree x ≠ 6 := fun he => hNone ⟨x, he⟩
      omega
    have h := sum_le_sum (s := (univ : Finset (Fin 21))) (fun x _ => hAll x)
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h
    omega
  have hMixed : ∃ x y : Fin 21, G.degree x = 6 ∧ G.Adj x y ∧ 7 ≤ G.degree y := by
    by_contra hNoMixed
    obtain ⟨v, hv⟩ := hSome6
    have hClosed : ∀ a, G.degree a = 6 → ∀ b, G.Adj a b → G.degree b = 6 := by
      intro a ha b hab
      have hn : ¬ 7 ≤ G.degree b := by
        intro hb
        exact hNoMixed ⟨a, b, ha, ⟨hab, hb⟩⟩
      have h := hMin b
      omega
    have hRegular := four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide)
      hMin hv hClosed
    have hSum := G.sum_degrees_eq_twice_card_edges
    simp only [hRegular, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hSum
    omega
  obtain ⟨x, y, hx, hxy, hy⟩ := hMixed
  exact ⟨x, y, hx, hxy, hy,
    d6_higher_neighbor_far_side_eq_41 hG hGc hEdges hMin x y hx hxy hy⟩

end Erdos151.Order67
