import Order67FourFiveTwentyOneEdge73NeighborCap
import Order67NineAnchorUntouchedDensity
import Order67FourFiveOutsideCut
import Order67TenAnchorSizeTwoCost

/-! Exclude 73 edges at order 21 by the weighted high/low cut. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem four_five_twenty_one_edges_ne_73 {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : G.edgeFinset.card ≠ 73 := by
  intro hEdges
  have hMin := sparse_twenty_one_min_degree_ge_six hG hGc (by omega)
  let H := (univ : Finset (Fin 21)).filter fun x => 7 ≤ G.degree x
  let L := univ \ H
  let excess (x : Fin 21) := G.degree x - 6
  have hDis : Disjoint H L := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hUnion : H ∪ L = univ := union_sdiff_of_subset (subset_univ _)
  have hCount : H.card + L.card = 21 := by
    rw [← card_union_of_disjoint hDis, hUnion, card_univ, Fintype.card_fin]
  have hHigh_iff (x : Fin 21) : x ∈ H ↔ 7 ≤ G.degree x := by simp [H]
  have hLow (x : Fin 21) (hx : x ∈ L) : G.degree x = 6 := by
    have hxH := (mem_sdiff.mp hx).2
    rw [hHigh_iff] at hxH
    have := hMin x
    omega
  have hTotalH : (∑ x ∈ H, G.degree x) = 6 * H.card + 20 := by
    have hLowSum : (∑ x ∈ L, G.degree x) = 6 * L.card := by
      rw [sum_congr rfl hLow, sum_const, smul_eq_mul, Nat.mul_comm]
    have hTotal := G.sum_degrees_eq_twice_card_edges
    rw [← hUnion, sum_union hDis, hEdges, hLowSum] at hTotal
    omega
  have hFactor (x : Fin 21) : 6 + excess x = G.degree x := Nat.add_sub_of_le (hMin x)
  have hCrossWeight (x : Fin 21) (hx : x ∈ L) :
      (∑ y ∈ H.filter (G.Adj x), excess y) ≤ 2 := by
    let N := G.neighborFinset x
    have hN : N.card = 6 := (G.card_neighborFinset_eq_degree x).trans (hLow x hx)
    have hSum := four_five_twenty_one_edge73_neighbor_degree_sum_le_38 hG hGc hEdges (hLow x hx)
    change (∑ y ∈ N, G.degree y) ≤ 38 at hSum
    have hE := sum_congr (rfl : N = N) (fun y _ => hFactor y)
    rw [sum_add_distrib, sum_const, smul_eq_mul, hN] at hE
    have hSub : H.filter (G.Adj x) ⊆ N := fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    exact (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)).trans (by omega)
  have hCrossCount (x : Fin 21) (hx : x ∈ L) : (H.filter (G.Adj x)).card ≤ 2 := by
    have h := sum_le_sum (s := H.filter (G.Adj x)) (f := fun _ => 1) (g := excess) (by
      intro y hy
      have hd := (hHigh_iff y).mp (mem_filter.mp hy).1
      have he := hFactor y
      omega)
    simpa using h.trans (hCrossWeight x hx)
  have hDegreePartition (x : Fin 21) : G.degree x =
      (H.filter (G.Adj x)).card + (L.filter (G.Adj x)).card := by
    have hN : G.neighborFinset x = (univ : Finset (Fin 21)).filter (G.Adj x) := by
      ext y
      simp [G.mem_neighborFinset]
    rw [← G.card_neighborFinset_eq_degree, hN, ← hUnion, filter_union,
      card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hLowExists : L.Nonempty := by
    by_contra hEmpty
    have hAll (x : Fin 21) : 7 ≤ G.degree x := by
      have hxH : x ∈ H := by
        by_contra hx
        exact hEmpty ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
      exact (hHigh_iff x).mp hxH
    have h := sum_le_sum (s := (univ : Finset (Fin 21))) (fun x _ => hAll x)
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges, hEdges] at h
    omega
  have hL5 : 5 ≤ L.card := by
    obtain ⟨x, hx⟩ := hLowExists
    have hPart := hDegreePartition x
    have hLowDeg := hLow x hx
    have hHighDeg := hCrossCount x hx
    have hSub : L.filter (G.Adj x) ⊆ L.erase x := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem hx] at h
    omega
  have hH12 : H.card ≤ 12 := by
    by_contra! hBig
    obtain ⟨T, hTL, hT, hInd⟩ := independent_pair_of_four_le hG (show 4 ≤ L.card by omega)
    have hCut := four_five_independent_cut_width hG (R := univ) (S := H)
      (fun _ _ => four_five_independent_card_le_four hGc) (subset_univ T) (subset_univ H)
      (hDis.symm.mono_left hTL) hInd (by omega) (by omega)
    rw [hT, show fourFiveCommonMissCap 2 = 8 by rfl] at hCut
    have hSpend := sum_le_sum (s := T) fun x hx => hCrossCount x (hTL hx)
    rw [sum_const, smul_eq_mul, hT] at hSpend
    omega
  have hH9 : H.card ≤ 9 := by
    by_contra! hBig
    have hTriple : ∃ T ⊆ L, T.card = 3 ∧ G.IsIndepSet T := by
      by_contra! hNone
      have hL8 := card_le_eight_of_independent_two (T := L) hG (fun S hSL hS => by
        by_contra! hLarge
        obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (show 3 ≤ S.card by omega)
        exact hNone T (hTS.trans hSL) hT (hS.mono (coe_subset.mpr hTS)))
      omega
    obtain ⟨T, hTL, hT, hInd⟩ := hTriple
    have hCut := four_five_independent_cut_width hG (R := univ) (S := H)
      (fun _ _ => four_five_independent_card_le_four hGc) (subset_univ T) (subset_univ H)
      (hDis.symm.mono_left hTL) hInd (by omega) (by omega)
    rw [hT, show fourFiveCommonMissCap 3 = 3 by rfl] at hCut
    have hSpend := sum_le_sum (s := T) fun x hx => hCrossCount x (hTL hx)
    rw [sum_const, smul_eq_mul, hT] at hSpend
    omega
  have hInside (y : Fin 21) (hy : y ∈ H) : (H.filter (G.Adj y)).card ≤ H.card - 1 := by
    have hSub : H.filter (G.Adj y) ⊆ H.erase y := fun z hz =>
      mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩
    exact (card_le_card hSub).trans_eq (card_erase_of_mem hy)
  have hMax (y : Fin 21) : G.degree y ≤ 8 := by
    by_contra! hLarge
    have hy : y ∈ H := (hHigh_iff y).mpr (by omega)
    have hEmpty : L.filter (G.Adj y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxL, hyx⟩ := mem_filter.mp hx
      have hym : y ∈ H.filter (G.Adj x) := mem_filter.mpr ⟨hy, hyx.symm⟩
      have hOne := single_le_sum (f := excess) (fun _ _ => Nat.zero_le _) hym
      have hTotal := hCrossWeight x hxL
      have he := hFactor y
      omega
    have hPart := hDegreePartition y
    rw [hEmpty, card_empty] at hPart
    have hi := hInside y hy
    omega
  have h := sum_le_sum (s := H) (fun x _ => hMax x)
  rw [sum_const, smul_eq_mul, hTotalH] at h
  omega

open Classical in
/-- Every order-21 `(4,5)` graph has at least 74 edges. -/
theorem four_five_twenty_one_edges_ge_74 {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 74 ≤ G.edgeFinset.card := by
  have hLower := four_five_twenty_one_edges_ge_73 hG hGc
  have hNot := four_five_twenty_one_edges_ne_73 hG hGc
  omega

end Erdos151.Order67
