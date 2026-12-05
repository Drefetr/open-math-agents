import Order67FourFiveEighteenEdge48RootSelection

/-! Select an exterior of size 26 or 27 edges at the next order-18 density case. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem eighteen_edge49_excess_root {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) : ∃ v, G.degree v = 5 ∧ 27 ≤ ∑ y ∈ G.neighborFinset v, G.degree y := by
  by_contra! hNone
  let H := (univ : Finset (Fin 18)).filter fun x => 6 ≤ G.degree x
  let L := univ \ H
  have hDis : Disjoint H L := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hUnion : H ∪ L = univ := union_sdiff_of_subset (subset_univ H)
  have hCount : H.card + L.card = 18 := by
    rw [← card_union_of_disjoint hDis, hUnion, card_univ, Fintype.card_fin]
  have hHigh (x : Fin 18) (hx : x ∈ H) : 6 ≤ G.degree x := (mem_filter.mp hx).2
  have hLow (x : Fin 18) (hx : x ∈ L) : G.degree x = 5 := by
    have h := hMin x
    by_contra! hne
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have hLTotal : (∑ x ∈ L, G.degree x) = 5 * L.card := by
    rw [sum_congr rfl hLow, sum_const, smul_eq_mul, Nat.mul_comm]
  have hHTotal : (∑ x ∈ H, G.degree x) = 5 * H.card + 8 := by
    have hTotal := G.sum_degrees_eq_twice_card_edges
    rw [← hUnion, sum_union hDis, hLTotal, hEdges] at hTotal
    omega
  have hLowSum {x : Fin 18} (hx : x ∈ L) : ∑ y ∈ G.neighborFinset x, G.degree y ≤ 26 := by
    have := hNone x (hLow x hx)
    omega
  have hNeighborUpper {x y : Fin 18} (hx : x ∈ L) (hxy : G.Adj x y) : G.degree y ≤ 6 := by
    let N := G.neighborFinset x
    have hy : y ∈ N := (G.mem_neighborFinset _ _).mpr hxy
    have hN : N.card = 5 := (G.card_neighborFinset_eq_degree x).trans (hLow x hx)
    have hOthers := sum_le_sum (s := N.erase y) (fun z _ => hMin z)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hy, hN] at hOthers
    have hSplit := sum_erase_add (s := N) (fun z => G.degree z) hy
    have h := hLowSum hx
    change (∑ z ∈ N, G.degree z) ≤ 26 at h
    omega
  have hExactlySix (x : Fin 18) (hx : x ∈ H) : G.degree x = 6 := by
    have hLo := hHigh x hx
    by_contra! hne
    have hOther := sum_le_sum (s := H.erase x) (fun y hy => hHigh y (mem_of_mem_erase hy))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx] at hOther
    have hSplit := sum_erase_add (s := H) (fun z => G.degree z) hx
    have hSmall : H.card ≤ 7 := by omega
    have hSub : G.neighborFinset x ⊆ H.erase x := by
      intro y hy
      have hxy := (G.mem_neighborFinset _ _).mp hy
      refine mem_erase.mpr ⟨hxy.ne.symm, ?_⟩
      by_contra hn
      have hYL : y ∈ L := mem_sdiff.mpr ⟨mem_univ _, hn⟩
      have := hNeighborUpper hYL hxy.symm
      omega
    have h := card_le_card hSub
    rw [G.card_neighborFinset_eq_degree, card_erase_of_mem hx] at h
    omega
  have hHCard : H.card = 8 := by
    rw [sum_congr rfl hExactlySix, sum_const, smul_eq_mul] at hHTotal
    omega
  have hLCard : L.card = 10 := by omega
  have hCross (x : Fin 18) (hx : x ∈ L) : (H.filter (G.Adj x)).card ≤ 1 := by
    let N := G.neighborFinset x
    have hDegree (y : Fin 18) (_hy : y ∈ N) : G.degree y = 5 + (if y ∈ H then 1 else 0) := by
      by_cases h : y ∈ H
      · simp [h, hExactlySix y h]
      · simp [h, hLow y (mem_sdiff.mpr ⟨mem_univ _, h⟩)]
    have hEq : (N.filter fun y => y ∈ H) = H.filter (G.Adj x) := by
      ext y
      simp [N, G.mem_neighborFinset, and_comm]
    have h := hLowSum hx
    change (∑ z ∈ N, G.degree z) ≤ 26 at h
    rw [sum_congr rfl hDegree, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter,
      hEq, sum_const, smul_eq_mul] at h
    have hN : N.card = 5 := (G.card_neighborFinset_eq_degree x).trans (hLow x hx)
    omega
  have hCap := card_le_eight_of_independent_two hG (T := L) (by
    intro J hJL hJI
    by_contra! hLarge
    obtain ⟨P, hPJ, hP⟩ := exists_subset_card_eq (show 3 ≤ J.card by omega)
    have hPL := hPJ.trans hJL
    have h := four_five_independent_cut_width hG (R := univ)
      (fun _ _ => four_five_independent_card_le_four hGc) (subset_univ P) (subset_univ H)
      (hDis.symm.mono_left hPL) (hJI.mono (coe_subset.mpr hPJ)) (by omega) (by omega)
    rw [hP, hHCard, show fourFiveCommonMissCap 3 = 3 by rfl] at h
    have hSum := sum_le_sum (s := P) (fun x hx => hCross x (hPL hx))
    rw [sum_const, smul_eq_mul, hP] at hSum
    omega)
  omega

private abbrev edge49PartitionObstruction (i : Fin 14) : FourFiveWidthObstruction 5 :=
  if i.val = 11 then .width ⟨1, [(1, {1, 4}), (1, {0, 2, 3})], #[0, 0, 0, 0, 0]⟩
  else .width ⟨1, [(1, {3, 4}), (1, {0, 1, 2})], #[0, 0, 0, 0, 0]⟩

private theorem edge49_degree_five_dense_links : ∀ i : Fin 14,
    let rows := atlasLevel5Rows[i.val]?.getD #[]
    6 ≤ (atlasGraphOfRows (n := 5) rows).edgeFinset.card →
    fourFiveWidthObstructionCheck 12 5 (fourFiveRootWidthBudget 5 26 49 rows) rows (edge49PartitionObstruction i) = true := by
  decide +kernel

private theorem edge49_degree_five_far_27_links : ∀ i : Fin 14,
    let rows := atlasLevel5Rows[i.val]?.getD #[]
    5 ≤ (atlasGraphOfRows (n := 5) rows).edgeFinset.card → i.val ≠ 9 →
    fourFiveWidthObstructionCheck 12 5 (fourFiveRootWidthBudget 5 27 49 rows) rows (edge49PartitionObstruction i) = true := by
  decide +kernel

open Classical in
theorem eighteen_edge49_tight_root {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) :
    ∃ v : Fin 18, G.degree v = 5 ∧ 27 ≤ (∑ y ∈ G.neighborFinset v, G.degree y) ∧
      let far := (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card
      far = 26 ∨ (far = 27 ∧ Nonempty ((atlasGraphOfRows (n := 5) eighteenEdge48CycleRows) ≃g
        G.induce (G.neighborFinset v : Set (Fin 18)))) := by
  obtain ⟨v, hv, hExcess⟩ := eighteen_edge49_excess_root hG hGc hEdges hMin
  have hSide : (Gᶜ.neighborFinset v).card = 12 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_twelve_edges_ge_26)
  obtain ⟨i, _, _, _, hNear, _, hModel⟩ :=
    four_five_root_width_atlas hG hGc v hv hMin hSide hFloor hEdges.le atlasLevel5Rows atlasEightCover5
  have hLink : (G.induce (G.neighborFinset v : Set (Fin 18))).edgeFinset.card ≤ 5 := by
    by_contra! hLarge
    have hDense := hNear.symm ▸ hLarge
    exact four_five_width_obstruction_excludes hModel _ (edge49_degree_five_dense_links i hDense)
  refine ⟨v, hv, hExcess, ?_⟩
  dsimp only
  have hPart := residual_root_edge_partition G v
  have hSum := nine_anchor_root_neighbor_degree_sum (G := G) v
  dsimp only at hPart hSum
  rw [G.card_neighborFinset_eq_degree] at hSum
  by_cases hFar26 : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 26
  · exact Or.inl hFar26
  have hFar27 : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 27 := by omega
  obtain ⟨j, eN, _, hN, hNear', _, hAdj, hModel'⟩ :=
    four_five_root_width_labeled_atlas hG hGc v hv hMin hSide hFar27.ge hEdges.le atlasLevel5Rows atlasEightCover5
  have hDense' : 5 ≤ (atlasGraphOfRows (n := 5) (atlasLevel5Rows[j.val]?.getD #[])).edgeFinset.card := by omega
  have hj : j.val = 9 := by
    by_contra hne
    exact four_five_width_obstruction_excludes hModel' _ (edge49_degree_five_far_27_links j hDense' hne)
  refine Or.inr ⟨hFar27, ⟨residual_root_side_iso G _ eN hN _ ?_⟩⟩
  intro a b
  simpa only [hj] using hAdj a b

end Erdos151.Order67
