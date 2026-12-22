import Order67TwoIsolateAllTBalance
import Order67TwoIsolateAllTLeafMates
import Order67TwoIsolateAllTRowProfiles

/-! The balanced high-graph obstruction at two isolated eight-spoke marks. -/

namespace Erdos151.Order67

open Finset

variable {Vertex : Type*} [DecidableEq Vertex]

/-- A row choosing another center must choose the other isolated mark.
Three of four leaves already give two common choices. -/
theorem two_isolate_all_t_terminal_partition
    {J V T : Finset Vertex} {row : Vertex → Finset Vertex}
    (hJ : J.card = 2) (hV : V.card = 4) (hT : T.card = 8) (hJV : Disjoint J V)
    (hRowJ : ∀ x ∈ T, (row x ∩ J).card = 1)
    (hRowV : ∀ x ∈ T, (row x ∩ V).card = 3)
    (hRowT : ∀ x ∈ T, (row x ∩ T).card = 3)
    (hOverlap : ∀ x ∈ T, ∀ y ∈ row x ∩ T, ((row x ∩ row y) ∩ (J ∪ V)).card ≤ 2) :
    ∃ A B : Finset Vertex, Disjoint A B ∧ A ∪ B = T ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x ∈ A, row x ∩ T ⊆ B) ∧ (∀ x ∈ B, row x ∩ T ⊆ A) := by
  have hNoCommon : ∀ x ∈ T, ∀ y ∈ row x ∩ T, ∀ j ∈ J, j ∈ row x → j ∉ row y := by
    intro x hx y hy j hj hjx hjy
    have hyT := (mem_inter.mp hy).2
    have hUnion := card_le_card
      (union_subset inter_subset_right inter_subset_right : (row x ∩ V) ∪ (row y ∩ V) ⊆ V)
    have hSum := card_union_add_card_inter (row x ∩ V) (row y ∩ V)
    rw [hV] at hUnion
    rw [hRowV x hx, hRowV y hyT] at hSum
    let common := (row x ∩ V) ∩ (row y ∩ V)
    have hjOut : j ∉ common := by
      intro h
      exact (disjoint_left.mp hJV) hj (mem_inter.mp (mem_inter.mp h).1).2
    have hInsert : insert j common ⊆ (row x ∩ row y) ∩ (J ∪ V) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hCommon
      · exact mem_inter.mpr ⟨mem_inter.mpr ⟨hjx, hjy⟩, mem_union_left _ hj⟩
      · obtain ⟨hzx, hzy⟩ := mem_inter.mp hCommon
        obtain ⟨hzRow, hzV⟩ := mem_inter.mp hzx
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨hzRow, (mem_inter.mp hzy).1⟩, mem_union_right _ hzV⟩
    have hCount := (card_le_card hInsert).trans (hOverlap x hx y hy)
    rw [card_insert_of_notMem hjOut] at hCount
    change _ + common.card = _ at hSum
    omega
  obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < J.card)
  have hOtherCard : (J.erase j).card = 1 := by rw [card_erase_of_mem hj, hJ]
  obtain ⟨other, hOther⟩ := card_eq_one.mp hOtherCard
  have hOtherMem : other ∈ J.erase j := by simp [hOther]
  have hOtherJ : other ∈ J := mem_of_mem_erase hOtherMem
  have hChooseOther : ∀ x ∈ T, j ∉ row x → other ∈ row x := by
    intro x hx hNot
    obtain ⟨mark, hMark⟩ := card_pos.mp (by rw [hRowJ x hx]; decide)
    obtain ⟨hRow, hInJ⟩ := mem_inter.mp hMark
    have hErase : mark ∈ J.erase j := mem_erase.mpr ⟨fun h => hNot (h ▸ hRow), hInJ⟩
    have hEq : mark = other := by simpa [hOther] using hErase
    exact hEq ▸ hRow
  let A := T.filter (fun x => j ∈ row x)
  let B := T \ A
  have hDisjoint : Disjoint A B := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hPartition : A ∪ B = T := union_sdiff_of_subset (filter_subset _ _)
  have hA : ∀ x ∈ A, row x ∩ T ⊆ B := by
    intro x hx y hy
    obtain ⟨hxT, hxJ⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun h => hNoCommon x hxT y hy j hj hxJ
      (mem_filter.mp h).2⟩
  have hB : ∀ x ∈ B, row x ∩ T ⊆ A := by
    intro x hx y hy
    obtain ⟨hxT, hxNotA⟩ := mem_sdiff.mp hx
    have hxOther := hChooseOther x hxT (fun h => hxNotA (mem_filter.mpr ⟨hxT, h⟩))
    have hyT := (mem_inter.mp hy).2
    refine mem_filter.mpr ⟨hyT, ?_⟩
    by_contra hNot
    exact hNoCommon x hxT y hy other hOtherJ hxOther (hChooseOther y hyT hNot)
  have hSizes : A.card + B.card = 8 := by rw [← card_union_of_disjoint hDisjoint, hPartition, hT]
  have hA3 : 3 ≤ A.card := by
    by_contra! hSmall
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < B.card)
    have h := card_le_card (hB x hx)
    rw [hRowT x (mem_sdiff.mp hx).1] at h
    omega
  have hB3 : 3 ≤ B.card := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < A.card)
    simpa only [hRowT x (mem_filter.mp hx).1] using card_le_card (hA x hx)
  exact ⟨A, B, hDisjoint, hPartition, hA3, hB3, hA, hB⟩

private theorem free_vertices_share_omitted_neighbor
    {A B attachedA attachedB : Finset Vertex} {neighbors row : Vertex → Finset Vertex}
    (hAttachedA : attachedA ⊆ A) (hAttachedB : attachedB ⊆ B)
    (hSizeA : attachedA.card = 2) (hSizeB : attachedB.card = 2)
    (hFreeB : (B \ attachedB).card = 2)
    (hSymm : ∀ x ∈ A, ∀ y ∈ B, x ∈ neighbors y ↔ y ∈ neighbors x)
    (hRetain : ∀ x ∈ A, neighbors x ⊆ row x ∩ B)
    (hFreeDegree : ∀ x ∈ A \ attachedA, (neighbors x).card = 3)
    (hRow : ∀ x ∈ A, ∃ b ∈ attachedB, row x ∩ B = insert b (B \ attachedB))
    (hContact : ∀ x ∈ attachedA, ∀ y ∈ A \ attachedA,
      (neighbors y ∩ row x).card ≤ 2) :
    ∃ b ∈ attachedB, A \ attachedA ⊆ neighbors b := by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < attachedA.card)
  obtain ⟨chosen, hChosen, hRowX⟩ := hRow x (hAttachedA hx)
  have hOmittedCard : (attachedB.erase chosen).card = 1 := by
    rw [card_erase_of_mem hChosen, hSizeB]
  obtain ⟨omitted, hOmitted⟩ := card_eq_one.mp hOmittedCard
  have hOmittedMem : omitted ∈ attachedB.erase chosen := by simp [hOmitted]
  refine ⟨omitted, mem_of_mem_erase hOmittedMem, ?_⟩
  intro y hy
  have hyA := (mem_sdiff.mp hy).1
  obtain ⟨b, hb, hRowY⟩ := hRow y hyA
  have hDegree := hFreeDegree y hy
  have hNeighbors : neighbors y = insert b (B \ attachedB) := by
    apply eq_of_subset_of_card_le
    · simpa only [hRowY] using hRetain y hyA
    · rw [card_insert_of_notMem (by simp [hb]), hFreeB, hDegree]
  have hNotChosen : b ≠ chosen := by
    intro heq
    have hAll : neighbors y ⊆ row x := by
      rw [hNeighbors, heq, ← hRowX]
      exact inter_subset_left
    have hBound := hContact x hx y hy
    rw [inter_eq_left.mpr hAll, hDegree] at hBound
    omega
  have hMem : b ∈ attachedB.erase chosen := mem_erase.mpr ⟨hNotChosen, hb⟩
  have hbO : b = omitted := by simpa [hOmitted] using hMem
  apply (hSymm y hyA omitted (hAttachedB (mem_of_mem_erase hOmittedMem))).mpr
  simp [hNeighbors, hbO]

/-- Each terminal row chooses both free vertices and one attached vertex of
the opposite class. Retention fixes all three old neighbors of a free center.
At an attached center the off-center contact bound forces the two free
vertices on its side to share the opposite attached vertex omitted by its row. -/
theorem two_isolate_all_t_balanced_obstruction
    {A B attachedA attachedB : Finset Vertex} {neighbors row : Vertex → Finset Vertex}
    (hA : A.card = 4) (hB : B.card = 4)
    (hAttachedA : attachedA ⊆ A) (hAttachedB : attachedB ⊆ B)
    (hSizeA : attachedA.card = 2) (hSizeB : attachedB.card = 2)
    (hSymm : ∀ x ∈ A, ∀ y ∈ B, x ∈ neighbors y ↔ y ∈ neighbors x)
    (hRetainA : ∀ x ∈ A, neighbors x ⊆ row x ∩ B)
    (hRetainB : ∀ x ∈ B, neighbors x ⊆ row x ∩ A)
    (hDegreeFreeA : ∀ x ∈ A \ attachedA, (neighbors x).card = 3)
    (hDegreeFreeB : ∀ x ∈ B \ attachedB, (neighbors x).card = 3)
    (hDegreeAttachedA : ∀ x ∈ attachedA, (neighbors x).card = 2)
    (hDegreeAttachedB : ∀ x ∈ attachedB, (neighbors x).card = 2)
    (hRowA : ∀ x ∈ A, ∃ b ∈ attachedB, row x ∩ B = insert b (B \ attachedB))
    (hRowB : ∀ x ∈ B, ∃ a ∈ attachedA, row x ∩ A = insert a (A \ attachedA))
    (hContactA : ∀ x ∈ attachedA, ∀ y ∈ A \ attachedA,
      (neighbors y ∩ row x).card ≤ 2)
    (hContactB : ∀ x ∈ attachedB, ∀ y ∈ B \ attachedB,
      (neighbors y ∩ row x).card ≤ 2) : False := by
  have hFreeA : (A \ attachedA).card = 2 := by
    rw [card_sdiff_of_subset hAttachedA, hA, hSizeA]
  have hFreeB : (B \ attachedB).card = 2 := by
    rw [card_sdiff_of_subset hAttachedB, hB, hSizeB]
  obtain ⟨b, hb, hBothA⟩ := free_vertices_share_omitted_neighbor hAttachedA hAttachedB
    hSizeA hSizeB hFreeB hSymm hRetainA hDegreeFreeA hRowA hContactA
  obtain ⟨a, ha, hBothB⟩ := free_vertices_share_omitted_neighbor hAttachedB hAttachedA
    hSizeB hSizeA hFreeA (fun y hy x hx => (hSymm x hx y hy).symm)
    hRetainB hDegreeFreeB hRowB hContactB
  have hNb : neighbors b = A \ attachedA :=
    (eq_of_subset_of_card_le hBothA (by rw [hDegreeAttachedB b hb, hFreeA])).symm
  have hNa : neighbors a = B \ attachedB :=
    (eq_of_subset_of_card_le hBothB (by rw [hDegreeAttachedA a ha, hFreeB])).symm
  have hOtherB : 0 < (attachedB.erase b).card := by
    rw [card_erase_of_mem hb, hSizeB]
    decide
  obtain ⟨other, hOther⟩ := card_pos.mp hOtherB
  obtain ⟨hOtherNe, hOtherAttached⟩ := mem_erase.mp hOther
  have hOtherBmem := hAttachedB hOtherAttached
  have hOtherOnly : neighbors other ⊆ attachedA.erase a := by
    intro y hy
    have hyA := (mem_inter.mp (hRetainB other hOtherBmem hy)).2
    have hyAttached : y ∈ attachedA := by
      by_contra hFree
      have hyFree : y ∈ A \ attachedA := mem_sdiff.mpr ⟨hyA, hFree⟩
      obtain ⟨chosen, hChosen, hChoice⟩ := hRowA y hyA
      have hSelected z (hz : z ∈ neighbors y) (hza : z ∈ attachedB) : z = chosen := by
        have hzRow := hRetainA y hyA hz
        rw [hChoice, mem_insert, mem_sdiff] at hzRow
        exact hzRow.resolve_right (fun h => h.2 hza)
      exact hOtherNe ((hSelected other ((hSymm y hyA other hOtherBmem).mp hy) hOtherAttached).trans
        (hSelected b ((hSymm y hyA b (hAttachedB hb)).mp (by rwa [hNb])) hb).symm)
    have hNe : y ≠ a := by
      intro heq
      subst y
      have hBad : other ∈ neighbors a := (hSymm a (hAttachedA ha) other hOtherBmem).mp hy
      rw [hNa, mem_sdiff] at hBad
      exact hBad.2 hOtherAttached
    exact mem_erase.mpr ⟨hNe, hyAttached⟩
  have hSmall := card_le_card hOtherOnly
  rw [hDegreeAttachedB other hOtherAttached, card_erase_of_mem ha, hSizeA] at hSmall
  omega

open Classical in
/-- The whole two-isolate, all-`T` contradiction at the high-graph interface.
The six marks consist of two isolated marks `J` and four degree-one marks `V`.
The eight degree-three nonmarks `T` have terminal rows with one `J`, three `V`,
and three `T` choices. Degrees count only high neighbors. The overlap is charged
on shared marks, and the off-center contact bound counts only chosen `T` vertices. -/
theorem six_mark_two_isolate_all_t_graph_contradiction {n : Nat}
    (G : SimpleGraph (Fin n)) (J V T : Finset (Fin n)) (row : Fin n → Finset (Fin n))
    (hJ : J.card = 2) (hV : V.card = 4) (hT : T.card = 8)
    (hJV : Disjoint J V) (hTV : Disjoint T V)
    (hLeafDegree : ∀ v ∈ V, ((V ∪ T).filter (G.Adj v)).card = 1)
    (hTDegree : ∀ x ∈ T, ((V ∪ T).filter (G.Adj x)).card = 3)
    (hInd : ∀ x ∈ T, G.IsIndepSet (row x))
    (hRetain : ∀ x ∈ T, ∀ y ∈ V ∪ T, G.Adj x y → y ∈ row x)
    (hRowJ : ∀ x ∈ T, (row x ∩ J).card = 1)
    (hRowV : ∀ x ∈ T, (row x ∩ V).card = 3)
    (hRowT : ∀ x ∈ T, (row x ∩ T).card = 3)
    (hOverlap : ∀ x ∈ T, ∀ y ∈ row x ∩ T, ((row x ∩ row y) ∩ (J ∪ V)).card ≤ 2)
    (hContact : ∀ x ∈ T, ∀ y ∈ T, y ≠ x → ((T.filter (G.Adj y)) ∩ row x).card ≤ 2) :
    False := by
  have hMate := six_mark_two_isolate_all_t_leaf_mates (G := G) V T row hV hT hTV.symm
    hLeafDegree hTDegree hInd hRowV hRetain
  obtain ⟨A, B, hAB, hPartition, hA3, hB3, hRowA, hRowB⟩ :=
    two_isolate_all_t_terminal_partition hJ hV hT hJV hRowJ hRowV hRowT hOverlap
  have hAT : A ⊆ T := hPartition ▸ subset_union_left
  have hBT : B ⊆ T := hPartition ▸ subset_union_right
  have hRetainT : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → y ∈ row x :=
    fun x hx y hy => hRetain x hx y (mem_union_right _ hy)
  let neighbors := fun x => T.filter (G.Adj x)
  have hCrossA : ∀ x ∈ A, neighbors x ⊆ row x ∩ B := by
    intro x hx y hy
    obtain ⟨hyT, hxy⟩ := mem_filter.mp hy
    have hChosen := hRetainT x (hAT hx) y hyT hxy
    exact mem_inter.mpr ⟨hChosen, hRowA x hx (mem_inter.mpr ⟨hChosen, hyT⟩)⟩
  have hCrossB : ∀ x ∈ B, neighbors x ⊆ row x ∩ A := by
    intro x hx y hy
    obtain ⟨hyT, hxy⟩ := mem_filter.mp hy
    have hChosen := hRetainT x (hBT hx) y hyT hxy
    exact mem_inter.mpr ⟨hChosen, hRowB x hx (mem_inter.mpr ⟨hChosen, hyT⟩)⟩
  have hIndA : G.IsIndepSet A := by
    intro x hx y hy _ hxy
    exact (disjoint_left.mp hAB) hy ((mem_inter.mp (hCrossA x hx (mem_filter.mpr
      ⟨hAT hy, hxy⟩))).2)
  have hIndB : G.IsIndepSet B := by
    intro x hx y hy _ hxy
    exact (disjoint_left.mp hAB) ((mem_inter.mp (hCrossB x hx (mem_filter.mpr
      ⟨hBT hy, hxy⟩))).2) hy
  have hSizes : A.card + B.card = 8 := by rw [← card_union_of_disjoint hAB, hPartition, hT]
  have hDegreeUnion : ∀ x ∈ T, ((T ∪ V).filter (G.Adj x)).card = 3 := by
    simpa only [union_comm] using hTDegree
  obtain ⟨hA, hB, hIncA, hIncB⟩ := two_isolate_eight_t_balance G A B V hAB
    (hTV.mono_left hAT) (hTV.mono_left hBT) hSizes hA3 hB3 hV hIndA hIndB
    (by simpa only [hPartition] using hDegreeUnion)
    (by simpa only [hPartition] using hMate)
  have hLeafCap : ∀ x ∈ T, (V.filter (G.Adj x)).card ≤ 2 := by
    simpa only [hPartition] using balanced_classes_leaf_cap G A B V hIncA hIncB
  have hLeafRow : ∀ x ∈ T, 3 ≤ (V ∩ row x).card := by
    intro x hx
    rw [inter_comm, hRowV x hx]
  have hSingle : ∀ x ∈ T, (V.filter (G.Adj x)).card ≤ 1 := by
    intro x hx
    apply card_le_one.mpr
    intro u hu v hv
    by_contra hne
    exact all_t_four_leaves_distinct_mates G T V row hV hTV hInd hLeafRow hRetainT hDegreeUnion
      hLeafCap hx (mem_filter.mp hu).1 (mem_filter.mp hv).1 hne
      (mem_filter.mp hu).2 (mem_filter.mp hv).2
  let attached := fun S : Finset (Fin n) => S.filter fun x => (V.filter (G.Adj x)).Nonempty
  have hAttachSub (S : Finset (Fin n)) : attached S ⊆ S := filter_subset _ _
  have hSizeA : (attached A).card = 2 := all_t_attached_card G A V hIncA
    (fun x hx => hSingle x (hAT hx))
  have hSizeB : (attached B).card = 2 := all_t_attached_card G B V hIncB
    (fun x hx => hSingle x (hBT hx))
  have hHasLeaf (S : Finset (Fin n)) (x : Fin n) (hx : x ∈ attached S) :
      ∃ v ∈ V, G.Adj v x := by
    obtain ⟨v, hv⟩ := (mem_filter.mp hx).2
    exact ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2.symm⟩
  have hDegreeSum (x : Fin n) (hx : x ∈ T) :
      (neighbors x).card + (V.filter (G.Adj x)).card = 3 := by
    rw [← hDegreeUnion x hx, filter_union, card_union_of_disjoint
      (hTV.mono (filter_subset _ _) (filter_subset _ _))]
  have hFreeDegree (S : Finset (Fin n)) (hST : S ⊆ T) (x : Fin n) (hx : x ∈ S \ attached S) :
      (neighbors x).card = 3 := by
    obtain ⟨hxS, hxNot⟩ := mem_sdiff.mp hx
    have hNone : ¬ (V.filter (G.Adj x)).Nonempty := fun h => hxNot (mem_filter.mpr ⟨hxS, h⟩)
    have hZero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hNone)
    simpa only [hZero, Nat.add_zero] using hDegreeSum x (hST hxS)
  have hAttachedDegree (S : Finset (Fin n)) (hST : S ⊆ T) (x : Fin n) (hx : x ∈ attached S) :
      (neighbors x).card = 2 := by
    have hxT := hST (hAttachSub S hx)
    have hNonzero := card_pos.mpr (mem_filter.mp hx).2
    have hCap := hSingle x hxT
    have hSum := hDegreeSum x hxT
    omega
  have hContact' (S : Finset (Fin n)) (hST : S ⊆ T) (x : Fin n) (hx : x ∈ attached S)
      (y : Fin n) (hy : y ∈ S \ attached S) : (neighbors y ∩ row x).card ≤ 2 := by
    apply hContact x (hST (hAttachSub S hx)) y (hST (mem_sdiff.mp hy).1)
    rintro rfl
    exact (mem_sdiff.mp hy).2 hx
  exact two_isolate_all_t_balanced_obstruction hA hB (hAttachSub A) (hAttachSub B) hSizeA hSizeB
    (fun x hx y hy => by simp only [neighbors, mem_filter, hAT hx, hBT hy, true_and, G.adj_comm])
    hCrossA hCrossB (hFreeDegree A hAT) (hFreeDegree B hBT)
    (hAttachedDegree A hAT) (hAttachedDegree B hBT)
    (fun x hx => all_t_opposite_row_profile G V T B (attached B) (row x) hBT (hAttachSub B)
      hB hSizeB hV (hRowV x (hAT hx)) (hRowT x (hAT hx)) (hRowA x hx) (hInd x (hAT hx))
      (hHasLeaf B) hMate)
    (fun x hx => all_t_opposite_row_profile G V T A (attached A) (row x) hAT (hAttachSub A)
      hA hSizeA hV (hRowV x (hBT hx)) (hRowT x (hBT hx)) (hRowB x hx) (hInd x (hBT hx))
      (hHasLeaf A) hMate)
    (hContact' A hAT) (hContact' B hBT)

end Erdos151.Order67
