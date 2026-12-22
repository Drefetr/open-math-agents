import Order67FourFiveTwentyTwoEdge83

/-! An order-22 graph of size 83 has a degree-seven root with a tight exterior. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- If the exterior has at least 42 edges, the 82-edge width exclusions also
apply under the 83-edge cap. -/
theorem four_five_twenty_two_edge83_neighbor_sum_of_large_exterior {G : SimpleGraph (Fin 22)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 83) {v : Fin 22} (hv : G.degree v = 7)
    (hFloor : 42 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 22))).edgeFinset.card) :
    (∑ x ∈ G.neighborFinset v, G.degree x) ≤ 50 := by
  have hS : (Gᶜ.neighborFinset v).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hMin := four_five_twenty_two_edge83_min_degree hG hGc hEdges
  obtain ⟨i, _, _, _, hNE, _, hModel⟩ := four_five_root_width_atlas hG hGc v hv hMin hS hFloor hEdges
    atlasLevel7Rows atlasEightCover7
  have hBudget (rows : Array Nat) : fourFiveRootWidthBudget 7 42 83 rows = fourFiveRootWidthBudget 7 41 82 rows := by
    unfold fourFiveRootWidthBudget
    omega
  have hNear : (G.induce (G.neighborFinset v : Set (Fin 22))).edgeFinset.card ≤ 9 := by
    rcases twenty_two_edge82_degree_seven_width i with hNear | ⟨o, hCheck⟩
    · exact hNE.trans_le hNear
    · exact (four_five_width_obstruction_excludes (by simpa only [hBudget] using hModel) o hCheck).elim
  have hPart := residual_root_edge_partition G v
  have hSum := nine_anchor_root_neighbor_degree_sum (G := G) v
  dsimp only at hPart hSum
  rw [G.card_neighborFinset_eq_degree] at hSum
  omega

open Classical in
/-- At exactly 83 edges some degree-seven vertex has neighbor degree sum at least 51. -/
theorem four_five_twenty_two_edge83_large_neighbor_sum_root {G : SimpleGraph (Fin 22)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card = 83) :
    ∃ v : Fin 22, G.degree v = 7 ∧ 51 ≤ ∑ x ∈ G.neighborFinset v, G.degree x := by
  have hMin := four_five_twenty_two_edge83_min_degree hG hGc hEdges.le
  let H := (univ : Finset (Fin 22)).filter fun x => 8 ≤ G.degree x
  let L := univ \ H
  have hDis : Disjoint H L := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hUnion : H ∪ L = univ := union_sdiff_of_subset (subset_univ H)
  have hCount : H.card + L.card = 22 := by
    rw [← card_union_of_disjoint hDis, hUnion, card_univ, Fintype.card_fin]
  have hHigh (x : Fin 22) (hx : x ∈ H) : 8 ≤ G.degree x := (mem_filter.mp hx).2
  have hLow (x : Fin 22) (hx : x ∈ L) : G.degree x = 7 := by
    have h := hMin x
    by_contra! hne
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have hLtotal : (∑ x ∈ L, G.degree x) = 7 * L.card := by
    rw [sum_congr rfl hLow, sum_const, smul_eq_mul, Nat.mul_comm]
  have hTotal := G.sum_degrees_eq_twice_card_edges
  rw [← hUnion, sum_union hDis, hLtotal, hEdges] at hTotal
  have hHtotal : (∑ x ∈ H, G.degree x) = 7 * H.card + 12 := by omega
  have hHcap : H.card ≤ 12 := by
    have h := sum_le_sum hHigh
    rw [sum_const, smul_eq_mul, hHtotal] at h
    omega
  by_contra! hNone
  have hNear {x : Fin 22} (hx : x ∈ L) : (∑ y ∈ G.neighborFinset x, G.degree y) ≤ 50 := by
    have := hNone x (hLow x hx)
    omega
  have hNeighborUpper {x y : Fin 22} (hx : x ∈ L) (hxy : G.Adj x y) : G.degree y ≤ 8 := by
    let N := G.neighborFinset x
    have hy : y ∈ N := (G.mem_neighborFinset _ _).mpr hxy
    have hN : N.card = 7 := (G.card_neighborFinset_eq_degree x).trans (hLow x hx)
    have hOthers := sum_le_sum (s := N.erase y) (fun z _ => hMin z)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hy, hN] at hOthers
    have hSplit := sum_erase_add (s := N) (fun z => G.degree z) hy
    have h := hNear hx
    change (∑ z ∈ N, G.degree z) ≤ 50 at h
    omega
  have hCross (x : Fin 22) (hx : x ∈ L) : (H.filter (G.Adj x)).card ≤ 1 := by
    let N := G.neighborFinset x
    have hDegree (y : Fin 22) (hy : y ∈ N) : G.degree y = 7 + if y ∈ H then 1 else 0 := by
      by_cases h : y ∈ H
      · have hD := hHigh y h
        have hU := hNeighborUpper hx ((G.mem_neighborFinset _ _).mp hy)
        simp [h]
        omega
      · simp [h, hLow y (mem_sdiff.mpr ⟨mem_univ _, h⟩)]
    have hEq : (N.filter fun y => y ∈ H) = H.filter (G.Adj x) := by
      ext y
      simp [N, G.mem_neighborFinset, and_comm]
    have h := hNear hx
    change (∑ z ∈ N, G.degree z) ≤ 50 at h
    rw [sum_congr rfl hDegree, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter,
      hEq, sum_const, smul_eq_mul] at h
    have hN : N.card = 7 := (G.card_neighborFinset_eq_degree x).trans (hLow x hx)
    omega
  have hHupper : H.card ≤ 10 := by
    by_contra! hLarge
    have hPair : ∃ P ⊆ L, P.card = 2 ∧ G.IsIndepSet P := by
      by_contra hMiss
      have hLcap := card_le_three_of_independent_one (T := L) hG (fun T hTL hTI => by
        by_contra! hTwo
        obtain ⟨P, hPT, hP⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
        exact hMiss ⟨P, hPT.trans hTL, hP, hTI.mono (coe_subset.mpr hPT)⟩)
      omega
    obtain ⟨P, hPL, hP, hInd⟩ := hPair
    have hCut := four_five_independent_cut_width hG (R := univ) (S := H)
      (fun _ _ => four_five_independent_card_le_four hGc) (subset_univ P) (subset_univ H)
      (hDis.symm.mono_left hPL) hInd (by omega) (by omega)
    rw [hP, show fourFiveCommonMissCap 2 = 8 by rfl] at hCut
    have hSpend := sum_le_sum (s := P) (fun x hx => hCross x (hPL hx))
    rw [sum_const, smul_eq_mul, hP] at hSpend
    omega
  have hHcard : H.card = 10 := by
    by_contra! hNe
    have hTop (x : Fin 22) (hx : x ∈ H) : G.degree x = 8 := by
      have hD := hHigh x hx
      by_contra! hNot
      have hSubset : G.neighborFinset x ⊆ H.erase x := by
        intro y hy
        have hxy := (G.mem_neighborFinset _ _).mp hy
        refine mem_erase.mpr ⟨hxy.ne.symm, ?_⟩
        by_contra hY
        have hYL : y ∈ L := mem_sdiff.mpr ⟨mem_univ _, hY⟩
        have := hNeighborUpper hYL hxy.symm
        omega
      have hCard := card_le_card hSubset
      rw [G.card_neighborFinset_eq_degree, card_erase_of_mem hx] at hCard
      omega
    rw [sum_congr rfl hTop, sum_const, smul_eq_mul] at hHtotal
    omega
  have hLcard : L.card = 12 := by omega
  have hCrossSum := sum_le_sum hCross
  rw [sum_const, smul_eq_mul, hLcard] at hCrossSum
  have hSplit (x : Fin 22) : G.degree x = (H.filter (G.Adj x)).card + (L.filter (G.Adj x)).card := by
    have hEq : G.neighborFinset x = (univ : Finset (Fin 22)).filter (G.Adj x) := by
      ext y
      simp [G.mem_neighborFinset]
    rw [← G.card_neighborFinset_eq_degree, hEq, ← hUnion, filter_union,
      card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hLedger := sum_congr (rfl : H = H) (fun x _ => hSplit x)
  rw [hHtotal, hHcard, sum_add_distrib, residue_internal_degree_sum,
    sum_induced_cross_contacts_comm L H] at hLedger
  have hHFree : (G.induce (H : Set (Fin 22))).CliqueFree 4 :=
    (cliqueFree_induce_iff G _ _).mpr (fun C _ hC => hG C hC)
  have hTuran := CliqueFree.card_edgeFinset_le (r := 3) hHFree
  dsimp only at hTuran
  have hCard : Fintype.card (H : Set (Fin 22)) = 10 := (Fintype.card_coe H).trans hHcard
  rw [hCard] at hTuran
  change (G.induce (H : Set (Fin 22))).edgeFinset.card ≤ 33 at hTuran
  omega

open Classical in
theorem four_five_twenty_two_edge83_tight_root {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 83) :
    ∃ v : Fin 22, G.degree v = 7 ∧ (51 ≤ ∑ x ∈ G.neighborFinset v, G.degree x) ∧
      (Gᶜ.neighborFinset v).card = 14 ∧
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 22))).edgeFinset.card = 41 := by
  obtain ⟨v, hv, hNear⟩ := four_five_twenty_two_edge83_large_neighbor_sum_root hG hGc hEdges
  have hS : (Gᶜ.neighborFinset v).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hS
    (fun _ _ => residual_fourteen_edges_ge_41)
  refine ⟨v, hv, hNear, hS, ?_⟩
  by_contra! hNe
  have hLarge : 42 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 22))).edgeFinset.card := by omega
  have hUpper := four_five_twenty_two_edge83_neighbor_sum_of_large_exterior hG hGc hEdges.le hv hLarge
  omega

end Erdos151.Order67
