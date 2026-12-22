import Order67FourFiveTwentyTwoEdge83NeighborCap
import Order67NineAnchorUntouchedDensity

/-! Exclude 83 edges at order 22 by counting the weighted cut above degree seven. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem nine_vertex_four_clique_free_high_degree_cap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hSize : Fintype.card V = 9)
    {v : V} (hv : 7 ≤ G.degree v) :
    G.edgeFinset.card ≤ if G.degree v = 8 then 24 else 26 := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  have hN : N.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hS : S.card + G.degree v = 8 := by
    change Gᶜ.degree v + G.degree v = 8
    rw [G.degree_compl, hSize]
    have h := G.degree_lt_card_verts v
    omega
  have hNFree : (G.induce (N : Set V)).CliqueFree 3 := by
    apply (cliqueFree_induce_iff G (N : Set V) 3).mpr
    intro T hT hClique
    exact hG _ (hClique.insert (a := v) fun x hx => (G.mem_neighborFinset v x).mp (hT hx))
  have hNVertices : Fintype.card (N : Set V) = G.degree v := (Fintype.card_coe N).trans hN
  have hSVertices : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  have hNEdges := CliqueFree.card_edgeFinset_le (r := 2) hNFree
  dsimp only at hNEdges
  rw [hNVertices] at hNEdges
  have hSNoEdge : (G.induce (S : Set V)).edgeFinset.card = 0 := by
    have h := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
    rw [hSVertices, Nat.choose_eq_zero_of_lt (by omega : S.card < 2)] at h
    omega
  have hCross : (∑ x ∈ N, (S.filter (G.Adj x)).card) ≤ N.card * S.card := by
    have h := sum_le_sum (s := N) fun x _ => card_le_card (filter_subset (G.Adj x) S)
    simpa only [sum_const, smul_eq_mul] using h
  have hPart := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v + (G.induce (N : Set V)).edgeFinset.card +
    (G.induce (S : Set V)).edgeFinset.card + ∑ x ∈ N, (S.filter (G.Adj x)).card at hPart
  rcases (show G.degree v = 7 ∨ G.degree v = 8 by omega) with h7 | h8
  · have hOne : S.card = 1 := by omega
    rw [hN, h7, hOne] at hCross
    norm_num [h7] at hNEdges ⊢
    omega
  · have hZero : S.card = 0 := by omega
    rw [hN, h8, hZero] at hCross
    norm_num [h8] at hNEdges ⊢
    omega

open Classical in
/-- A `(4,5)` graph on 22 vertices cannot have exactly 83 edges. -/
theorem four_five_twenty_two_edges_ne_83 {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : G.edgeFinset.card ≠ 83 := by
  intro hEdges
  have hMin := four_five_twenty_two_edge83_min_degree hG hGc hEdges.le
  let H := (univ : Finset (Fin 22)).filter fun x => 8 ≤ G.degree x
  let L := univ \ H
  let excess (x : Fin 22) := G.degree x - 7
  have hDis : Disjoint H L := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hUnion : H ∪ L = univ := union_sdiff_of_subset (subset_univ _)
  have hCount : H.card + L.card = 22 := by
    rw [← card_union_of_disjoint hDis, hUnion, card_univ, Fintype.card_fin]
  have hHigh_iff (x : Fin 22) : x ∈ H ↔ 8 ≤ G.degree x := by simp [H]
  have hLow (x : Fin 22) (hx : x ∈ L) : G.degree x = 7 := by
    have hxH := (mem_sdiff.mp hx).2
    rw [hHigh_iff] at hxH
    have := hMin x
    omega
  have hTotalH : (∑ x ∈ H, G.degree x) = 7 * H.card + 12 := by
    have hLowSum : (∑ x ∈ L, G.degree x) = 7 * L.card := by
      rw [sum_congr rfl hLow, sum_const, smul_eq_mul, Nat.mul_comm]
    have hTotal := G.sum_degrees_eq_twice_card_edges
    rw [← hUnion, sum_union hDis, hEdges, hLowSum] at hTotal
    omega
  have hH12 : H.card ≤ 12 := by
    have h := sum_le_sum (s := H) fun x hx => (hHigh_iff x).mp hx
    rw [sum_const, smul_eq_mul, hTotalH] at h
    omega
  have hFactor (x : Fin 22) : 7 + excess x = G.degree x := Nat.add_sub_of_le (hMin x)
  have hCrossWeight (x : Fin 22) (hx : x ∈ L) :
      (∑ y ∈ H.filter (G.Adj x), excess y) ≤ 2 := by
    let N := G.neighborFinset x
    have hN : N.card = 7 := (G.card_neighborFinset_eq_degree x).trans (hLow x hx)
    have hSum := four_five_twenty_two_edge83_neighbor_degree_sum_le_51 hG hGc hEdges (hLow x hx)
    change (∑ y ∈ N, G.degree y) ≤ 51 at hSum
    have hE := sum_congr (rfl : N = N) (fun y _ => hFactor y)
    rw [sum_add_distrib, sum_const, smul_eq_mul, hN] at hE
    have hSub : H.filter (G.Adj x) ⊆ N := fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    exact (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)).trans (by omega)
  have hCrossCount (x : Fin 22) (hx : x ∈ L) : (H.filter (G.Adj x)).card ≤ 2 := by
    have h := sum_le_sum (s := H.filter (G.Adj x)) (f := fun _ => 1) (g := excess) (by
      intro y hy
      have hd := (hHigh_iff y).mp (mem_filter.mp hy).1
      have he := hFactor y
      omega)
    simpa using h.trans (hCrossWeight x hx)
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
  have hDegreePartition (x : Fin 22) : G.degree x =
      (H.filter (G.Adj x)).card + (L.filter (G.Adj x)).card := by
    have hN : G.neighborFinset x = (univ : Finset (Fin 22)).filter (G.Adj x) := by
      ext y
      simp [G.mem_neighborFinset]
    rw [← G.card_neighborFinset_eq_degree, hN, ← hUnion, filter_union,
      card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hInside (y : Fin 22) (hy : y ∈ H) : (H.filter (G.Adj y)).card ≤ H.card - 1 := by
    have hSub : H.filter (G.Adj y) ⊆ H.erase y := fun z hz =>
      mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩
    exact (card_le_card hSub).trans_eq (card_erase_of_mem hy)
  have hMax (y : Fin 22) : G.degree y ≤ 9 := by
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
  let Q := H.filter fun y => G.degree y = 9
  have hQDegree (y : Fin 22) (hy : y ∈ Q) : G.degree y = 9 := (mem_filter.mp hy).2
  have hDegreeH (y : Fin 22) (hy : y ∈ H) : G.degree y = 8 + if y ∈ Q then 1 else 0 := by
    have hd := (hHigh_iff y).mp hy
    have hmax := hMax y
    by_cases h : y ∈ Q
    · simp [h, hQDegree y h]
    · have hne : G.degree y ≠ 9 := fun he => h (mem_filter.mpr ⟨hy, he⟩)
      simp only [if_neg h]
      omega
  have hQCard : H.card + Q.card = 12 := by
    have h := sum_congr (rfl : H = H) hDegreeH
    rw [hTotalH, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul] at h
    have hFilter : (H.filter fun y => y ∈ Q) = Q := by
      ext y
      exact mem_filter.trans ⟨And.right, fun hy => ⟨(mem_filter.mp hy).1, hy⟩⟩
    rw [hFilter] at h
    omega
  let internalEdges := (G.induce (H : Set (Fin 22))).edgeFinset.card
  let cross (P : Finset (Fin 22)) := ∑ y ∈ P, (L.filter (G.Adj y)).card
  have hCrossH : 2 * internalEdges + cross H = 7 * H.card + 12 := by
    have h := sum_congr (rfl : H = H) (fun y _ => hDegreePartition y)
    rw [hTotalH, sum_add_distrib, residue_internal_degree_sum] at h
    exact h.symm
  have hWeighted : cross H + cross Q ≤ 2 * L.card := by
    have hCrossPoint (x : Fin 22) (hx : x ∈ L) :
        (H.filter (G.Adj x)).card + (Q.filter (G.Adj x)).card ≤ 2 := by
      let T := H.filter (G.Adj x)
      have hVal (y : Fin 22) (hy : y ∈ T) : excess y = 1 + if y ∈ Q then 1 else 0 := by
        have he := hFactor y
        have h := hDegreeH y (mem_filter.mp hy).1
        omega
      have h := hCrossWeight x hx
      change (∑ y ∈ T, excess y) ≤ 2 at h
      rw [sum_congr rfl hVal, sum_add_distrib, sum_const, smul_eq_mul,
        ← sum_filter, sum_const, smul_eq_mul] at h
      have hFilter : (T.filter fun y => y ∈ Q) = Q.filter (G.Adj x) := by
        ext y
        simp only [T, mem_filter]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(mem_filter.mp h.1).1, h.2⟩, h.1⟩⟩
      simpa [T, hFilter] using h
    have h := sum_le_sum hCrossPoint
    rw [sum_add_distrib, sum_induced_cross_contacts_comm H L,
      sum_induced_cross_contacts_comm Q L, sum_const, smul_eq_mul, Nat.mul_comm] at h
    exact h
  have hQCross (cap : Nat) (hCap : ∀ y ∈ Q, (H.filter (G.Adj y)).card ≤ cap) :
      Q.card * (9 - cap) ≤ cross Q := by
    have h := sum_le_sum (s := Q) (f := fun _ => 9 - cap) (g := fun y => (L.filter (G.Adj y)).card) (by
      intro y hy
      have hp := hDegreePartition y
      rw [hQDegree y hy] at hp
      have h := hCap y hy
      omega)
    simpa only [sum_const, smul_eq_mul] using h
  have hBasic := hQCross (H.card - 1) (fun y hy => hInside y (mem_filter.mp hy).1)
  have hHFree : (G.induce (H : Set (Fin 22))).CliqueFree 4 :=
    (cliqueFree_induce_iff G _ _).mpr (fun C _ hC => hG C hC)
  have hTuran := CliqueFree.card_edgeFinset_le (r := 3) hHFree
  dsimp only at hTuran
  have hCard : Fintype.card (H : Set (Fin 22)) = H.card := Fintype.card_coe H
  rw [hCard] at hTuran
  change internalEdges ≤ fourCliqueFreeEdgeCap H.card at hTuran
  have hH6 : 6 ≤ H.card := by
    have hSubset : Q ⊆ H := filter_subset _ _
    have := card_le_card hSubset
    omega
  have hHCard : H.card = 9 := by
    rcases (show H.card = 6 ∨ H.card = 7 ∨ H.card = 8 ∨ H.card = 9 by omega) with h | h | h | h
    · norm_num [h, fourCliqueFreeEdgeCap] at hTuran hBasic hCrossH hCount hQCard
      omega
    · norm_num [h, fourCliqueFreeEdgeCap] at hTuran hBasic hCrossH hCount hQCard
      omega
    · norm_num [h, fourCliqueFreeEdgeCap] at hTuran hBasic hCrossH hCount hQCard
      omega
    · exact h
  have hCardQ : Q.card = 3 := by omega
  have hCardL : L.card = 13 := by omega
  norm_num [hHCard, hCardQ, fourCliqueFreeEdgeCap] at hTuran hCrossH hBasic
  rw [hCardL] at hWeighted
  have hHEdges : 26 ≤ internalEdges := by omega
  have hNine : Fintype.card (H : Set (Fin 22)) = 9 := (Fintype.card_coe H).trans hHCard
  have hLocal (y : Fin 22) (hy : y ∈ Q) (hd : 7 ≤ (H.filter (G.Adj y)).card) :
      internalEdges ≤ if (H.filter (G.Adj y)).card = 8 then 24 else 26 := by
    let x : (H : Set (Fin 22)) := ⟨y, (mem_filter.mp hy).1⟩
    have hDeg : (G.induce (H : Set (Fin 22))).degree x = (H.filter (G.Adj y)).card :=
      induced_degree_eq_card_filter G H x
    have h := nine_vertex_four_clique_free_high_degree_cap hHFree hNine (v := x) (hDeg.symm ▸ hd)
    rw [hDeg] at h
    exact h
  have hH7 (y : Fin 22) (hy : y ∈ Q) : (H.filter (G.Adj y)).card ≤ 7 := by
    by_contra! h8
    have hTop := hInside y (mem_filter.mp hy).1
    have hd : (H.filter (G.Adj y)).card = 8 := by omega
    have h := hLocal y hy (by omega)
    rw [if_pos hd] at h
    omega
  by_cases h26 : internalEdges = 26
  · have h := hQCross 7 hH7
    rw [hCardQ] at h
    omega
  · have hH6' (y : Fin 22) (hy : y ∈ Q) : (H.filter (G.Adj y)).card ≤ 6 := by
      by_contra! hd
      have hTop := hH7 y hy
      have h := hLocal y hy hd
      rw [if_neg (by omega)] at h
      omega
    have h := hQCross 6 hH6'
    rw [hCardQ] at h
    omega

theorem four_five_twenty_two_edges_ge_84 {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 84 ≤ G.edgeFinset.card := by
  have hFloor := residual_twenty_two_edges_ge_83 hG hGc
  have hNe := four_five_twenty_two_edges_ne_83 hG hGc
  omega

end Erdos151.Order67
