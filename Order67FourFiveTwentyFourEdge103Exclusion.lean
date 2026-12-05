import Order67FourFiveTwentyFourEdge103NeighborCap
import Order67NineAnchorUntouchedDensity
import Order67FourFiveOutsideCut
import Order67TenAnchorResidueBudget

/-! A weighted-cut contradiction at the 103-edge order-24 endpoint. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem four_five_twentyfour_edges_ne_103_of_neighbor_caps
    {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card = 103)
    (hNeighborSum : ∀ x : Fin 24, G.degree x = 8 →
      (∑ y ∈ G.neighborFinset x, G.degree y) ≤ 66) : False := by
  have hMin := sparse_twentyfour_min_degree_ge_eight_at_103 hG hGc (by omega) (by omega)
  let H := (univ : Finset (Fin 24)).filter fun x => 9 ≤ G.degree x
  let L := univ \ H
  let excess (x : Fin 24) := G.degree x - 8
  have hDis : Disjoint H L := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hUnion : H ∪ L = univ := union_sdiff_of_subset (subset_univ _)
  have hCount : H.card + L.card = 24 := by
    rw [← card_union_of_disjoint hDis, hUnion, card_univ, Fintype.card_fin]
  have hHigh_iff (x : Fin 24) : x ∈ H ↔ 9 ≤ G.degree x := by simp [H]
  have hLow (x : Fin 24) (hx : x ∈ L) : G.degree x = 8 := by
    have hxH := (mem_sdiff.mp hx).2
    rw [hHigh_iff] at hxH
    have hd := hMin x
    omega
  have hTotalH : (∑ x ∈ H, G.degree x) = 8 * H.card + 14 := by
    have hLowSum : (∑ x ∈ L, G.degree x) = 8 * L.card := by
      rw [sum_congr rfl hLow, sum_const, smul_eq_mul, Nat.mul_comm]
    have hTotal := G.sum_degrees_eq_twice_card_edges
    rw [← hUnion, sum_union hDis, hEdges, hLowSum] at hTotal
    omega
  have hHUpper : H.card ≤ 14 := by
    have h := sum_le_sum (s := H) fun x hx => (hHigh_iff x).mp hx
    rw [sum_const, smul_eq_mul, hTotalH] at h
    omega
  have hLCard : 10 ≤ L.card := by have h := hCount; omega
  have hFactor (x : Fin 24) : 8 + excess x = G.degree x := by
    dsimp [excess]
    have hd := hMin x
    omega
  have hCrossWeight (x : Fin 24) (hx : x ∈ L) :
      (∑ y ∈ H.filter (G.Adj x), excess y) ≤ 2 := by
    let N := G.neighborFinset x
    have hN : N.card = 8 := (G.card_neighborFinset_eq_degree x).trans (hLow x hx)
    have hSum := hNeighborSum x (hLow x hx)
    change (∑ y ∈ N, G.degree y) ≤ 66 at hSum
    have hEq : (∑ y ∈ N, G.degree y) = 8 * N.card + ∑ y ∈ N, excess y := by
      calc
        (∑ y ∈ N, G.degree y) = ∑ y ∈ N, (8 + excess y) :=
          sum_congr rfl (fun y _ => (hFactor y).symm)
        _ = 8 * N.card + ∑ y ∈ N, excess y := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
          omega
    have hEx : (∑ y ∈ N, excess y) ≤ 2 := by rw [hEq, hN] at hSum; omega
    have hSub : H.filter (G.Adj x) ⊆ N := fun y hy =>
      (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    exact (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)).trans hEx
  have hCrossCount (x : Fin 24) (hx : x ∈ L) : (H.filter (G.Adj x)).card ≤ 2 := by
    have h := sum_le_sum (s := H.filter (G.Adj x)) (f := fun _ => 1)
      (g := excess) (by
        intro y hy
        have hd := (hHigh_iff y).mp (mem_filter.mp hy).1
        have he := hFactor y
        omega)
    simpa using h.trans (hCrossWeight x hx)
  have hTriple : ∃ T ⊆ L, T.card = 3 ∧ G.IsIndepSet T := by
    by_contra! hNone
    have hL8 := card_le_eight_of_independent_two (T := L) hG (fun S hSL hSI => by
      by_contra! hLarge
      obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (show 3 ≤ S.card by omega)
      exact hNone T (hTS.trans hSL) hT (hSI.mono (coe_subset.mpr hTS)))
    omega
  have hHUpper' : H.card ≤ 9 := by
    by_contra! hBig
    obtain ⟨T, hTL, hT, hTI⟩ := hTriple
    have hCut := four_five_independent_cut_width hG (R := univ) (S := H)
      (fun _ _ => four_five_independent_card_le_four hGc)
      (subset_univ T) (subset_univ H) (hDis.symm.mono_left hTL) hTI (by omega) (by omega)
    rw [hT, show fourFiveCommonMissCap 3 = 3 by rfl] at hCut
    have hSpend := sum_le_sum (s := T) fun x hx => hCrossCount x (hTL hx)
    rw [sum_const, smul_eq_mul, hT] at hSpend
    omega
  have hDegreePartition (x : Fin 24) : G.degree x =
      (H.filter (G.Adj x)).card + (L.filter (G.Adj x)).card := by
    have hN : G.neighborFinset x = (univ : Finset (Fin 24)).filter (G.Adj x) := by
      ext y
      simp [G.mem_neighborFinset]
    rw [← G.card_neighborFinset_eq_degree, hN, ← hUnion, filter_union,
      card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hInside (y : Fin 24) (hy : y ∈ H) : (H.filter (G.Adj y)).card ≤ H.card - 1 := by
    have hSub : H.filter (G.Adj y) ⊆ H.erase y := fun z hz =>
      mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩
    exact (card_le_card hSub).trans_eq (card_erase_of_mem hy)
  have hMax (y : Fin 24) : G.degree y ≤ 10 := by
    by_contra! hLarge
    have hy : y ∈ H := (hHigh_iff y).mpr (by omega)
    have hEmpty : L.filter (G.Adj y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxL, hxy⟩ := mem_filter.mp hx
      have hym : y ∈ H.filter (G.Adj x) := mem_filter.mpr ⟨hy, hxy.symm⟩
      have hOne := single_le_sum (f := excess) (fun _ _ => Nat.zero_le _) hym
      have hWeight := hCrossWeight x hxL
      have he := hFactor y
      omega
    have hPart := hDegreePartition y
    rw [hEmpty, card_empty] at hPart
    have hi := hInside y hy
    have hh := hHUpper'
    omega
  have hExcessH : (∑ x ∈ H, excess x) = 14 := by
    have h := sum_congr (rfl : H = H) (fun x _ => hFactor x)
    rw [sum_add_distrib, sum_const, smul_eq_mul, hTotalH] at h
    omega
  have hHBig : 14 ≤ 2 * H.card := by
    have h := sum_le_sum (s := H) (f := excess) (g := fun _ => 2) (fun x hx => by
      have hd := (hHigh_iff x).mp hx
      have hmax := hMax x
      have he := hFactor x
      omega)
    rw [sum_const, smul_eq_mul] at h
    rw [hExcessH] at h
    omega
  have hHLower : 7 ≤ H.card := by omega
  have hDegreeSumH : (∑ x ∈ H, G.degree x) = 8 * H.card + 14 := hTotalH
  let internalEdges := (G.induce (H : Set (Fin 24))).edgeFinset.card
  let cross (S : Finset (Fin 24)) := ∑ y ∈ S, (L.filter (G.Adj y)).card
  have hCrossEq : 2 * internalEdges + cross H = 8 * H.card + 14 := by
    have h := sum_congr (rfl : H = H) (fun y _ => hDegreePartition y)
    rw [hTotalH, sum_add_distrib, residue_internal_degree_sum] at h
    exact h.symm
  have hCrossUpper : cross H ≤ 2 * L.card := by
    have h := sum_le_sum (s := L) fun x hx => hCrossCount x hx
    rw [sum_induced_cross_contacts_comm H L, sum_const, smul_eq_mul, Nat.mul_comm] at h
    exact h
  have hLCardEq : L.card = 24 - H.card := by omega
  rw [hLCardEq] at hCrossUpper
  have hHFree : (G.induce (H : Set (Fin 24))).CliqueFree 4 :=
    (cliqueFree_induce_iff G _ _).mpr (fun C _ hC => hG C hC)
  have hTuran := CliqueFree.card_edgeFinset_le (r := 3) hHFree
  dsimp only at hTuran
  have hCardH : Fintype.card (H : Set (Fin 24)) = H.card := Fintype.card_coe H
  rw [hCardH] at hTuran
  change internalEdges ≤ fourCliqueFreeEdgeCap H.card at hTuran
  have hCrossLower : 8 * H.card + 14 - 2 * fourCliqueFreeEdgeCap H.card ≤ cross H := by omega
  have hCases : H.card = 7 ∨ H.card = 8 ∨ H.card = 9 := by omega
  rcases hCases with h | h | h
  · rw [h] at hCrossLower hCrossUpper
    norm_num [fourCliqueFreeEdgeCap] at hCrossLower hCrossUpper
    omega
  · rw [h] at hCrossLower hCrossUpper
    norm_num [fourCliqueFreeEdgeCap] at hCrossLower hCrossUpper
    omega
  · rw [h] at hCrossLower hCrossUpper
    norm_num [fourCliqueFreeEdgeCap] at hCrossLower hCrossUpper
    omega

open Classical in
theorem four_five_twentyfour_edges_ne_103 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card = 103) : False := by
  have hMin := sparse_twentyfour_min_degree_ge_eight_at_103 hG hGc (by omega) (by omega)
  apply four_five_twentyfour_edges_ne_103_of_neighbor_caps hG hGc hEdges
  intro x hx
  exact four_five_twenty_four_edge103_neighbor_degree_sum_le_66 hG hGc hEdges hx

end Erdos151.Order67
