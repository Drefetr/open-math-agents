import Order67AtMostFiveHighCommon

/-! The ordinary low-anchor argument applies uniformly through seven highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- If every independent nine uses at least three highs, each high has at
most six bare low neighbors when there are at least sixty lows. -/
theorem nine_high_rank_three_forces_six_low_spokes {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hG : G.CliqueFree 4) (hH : H.card ≤ 7)
    (hDegree : ∀ v, G.degree v ≤ 13)
    (hRank : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 → 3 ≤ (I ∩ H).card) :
    ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 6 := by
  let L := lows H
  have hPart : L.card + H.card = 67 := by
    simpa [L, lows] using card_sdiff_add_card_inter (univ : Finset (Fin 67)) H
  have hMeet {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJL : J ⊆ L) (hJ8 : J.card = 8) :
      ∀ v ∈ H, 0 < ordinaryContacts G J v := by
    intro v hv
    by_contra! hZero
    have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
      intro hadj
      have hPos : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hadj⟩⟩
      omega
    have hvOut : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
    have hI := indep_insert_of_misses hJ hMiss
    have hI9 : (insert v J).card = 9 := by rw [card_insert_of_notMem hvOut, hJ8]
    have hSub : insert v J ∩ H ⊆ {v} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxJ
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (hJL hxJ)).2 hxH).elim
    have hWidth := hRank _ hI hI9
    have hCap := card_le_card hSub
    rw [card_singleton] at hCap
    omega
  have hLowBound {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJL : J ⊆ L) : J.card ≤ 8 := by
    by_contra! hLarge
    obtain ⟨I, hIJ, hI9⟩ := exists_subset_card_eq (show 9 ≤ J.card by omega)
    have hWidth := hRank I (hJ.mono (coe_subset.mpr hIJ)) hI9
    rw [low_inter_empty (hIJ.trans hJL), card_empty] at hWidth
    omega
  have hLowEight {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJL : J ⊆ L)
      (hJ8 : J.card = 8) : ∀ v ∈ H, ordinaryContacts G J v ≤ 4 := by
    have hNo : ¬ enlargesIn G J L := by
      rintro ⟨K, hKL, hK, hCard, _⟩
      have h := hLowBound hK hKL
      omega
    obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJL hNo
    have hInc := induced_incidence_bound hJ hJL hDom
    let F := oneContact G J (L \ J)
    let S := oneContact G J H
    let cnt := ordinaryContacts G J
    have hCombined : F.card + S.card ≤ 16 := by
      have hAt (a : Fin 67) (ha : a ∈ J) :
          (fiber G J (L \ J) a).card + (fiber G J H a).card ≤ 2 := by
        let P := fiber G J (L \ J) a
        let Q := fiber G J H a
        have hP := hFib a ha
        have hQ : G.IsClique (Q : Set (Fin 67)) := by
          intro x hx y hy hne
          by_contra hMiss
          have hxOut : x ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 (mem_filter.mp hx).1
          have hyOut : y ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 (mem_filter.mp hy).1
          obtain ⟨hK, hCard⟩ := swap_two hJ ha (fiber_private hx hxOut) (fiber_private hy hyOut) hne hMiss
          let K := insert x (insert y (J.erase a))
          have hK9 : K.card = 9 := hCard.trans (by rw [hJ8])
          have hSub : K ∩ H ⊆ {x, y} := by
            intro z hz
            obtain ⟨hzK, hzH⟩ := mem_inter.mp hz
            rcases mem_insert.mp hzK with rfl | h
            · exact mem_insert_self _ _
            · rcases mem_insert.mp h with rfl | hzJ
              · exact mem_insert_of_mem (mem_singleton_self _)
              · exact ((mem_sdiff.mp (hJL (mem_of_mem_erase hzJ))).2 hzH).elim
          have hSmall := (card_le_card hSub).trans card_le_two
          have hWidth := hRank K hK hK9
          omega
        have hAdjacent (u : Fin 67) (hu : u ∈ Q) (l : Fin 67) (hl : l ∈ P) : G.Adj u l :=
          low_holder_seen hJ hJL hJ8 ha hu hl (fun K hKL hK hK8 _ =>
            hMeet hK hKL hK8 u (mem_filter.mp hu).1)
        have hPCap : P.card ≤ 2 := fiber_card_le_two hG hP
        have hQCap : Q.card ≤ 2 := fiber_card_le_two hG hQ
        change P.card + Q.card ≤ 2
        by_contra! hLarge
        have hPPos : 0 < P.card := by omega
        have hQPos : 0 < Q.card := by omega
        by_cases hP2 : 1 < P.card
        · obtain ⟨u, hu⟩ := card_pos.mp hQPos
          obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp hP2
          exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
            (hP hx hy hne) (fiber_contact hu).2 (hAdjacent u hu x hx) (hAdjacent u hu y hy)
        · obtain ⟨l, hl⟩ := card_pos.mp hPPos
          obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < Q.card by omega)
          exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
            (hQ hx hy hne) (fiber_contact hl).2 (hAdjacent x hx l hl).symm (hAdjacent y hy l hl).symm
      have h := sum_le_sum (s := J) hAt
      rw [sum_add_distrib, sum_fiber_sizes G J (L \ J), sum_fiber_sizes G J H,
        sum_const, smul_eq_mul, hJ8] at h
      exact h
    have hTotal : (∑ a ∈ J, G.degree a) ≤ 104 := by
      simpa [hJ8] using (sum_le_sum (s := J) (fun v _ => hDegree v))
    have hSplit : (∑ a ∈ J, ordinaryContacts G L a) + (∑ v ∈ H, cnt v) = ∑ a ∈ J, G.degree a := by
      have hSwap : (∑ a ∈ J, ordinaryContacts G H a) = ∑ v ∈ H, cnt v := by
        calc
          _ = ∑ a ∈ J, (H.bipartiteAbove G.Adj a).card := by simp [ordinaryContacts, bipartiteAbove]
          _ = ∑ v ∈ H, (J.bipartiteBelow G.Adj v).card :=
            sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
          _ = _ := by
            apply sum_congr rfl
            intro v _
            change (J.bipartiteBelow G.Adj v).card = (J.filter (G.Adj v)).card
            congr 1
            ext a
            simp [G.adj_comm v a]
      rw [← hSwap, ← sum_add_distrib]
      exact sum_congr rfl (fun v _ => ordinary_degree_high_low_partition G H v)
    change 2 * (L.card - J.card) ≤ (∑ a ∈ J, ordinaryContacts G L a) + F.card at hInc
    intro v hv
    change cnt v ≤ 4
    by_contra! hLarge
    have hOthers := sum_le_sum (s := H.erase v) (fun x hx =>
      show 2 ≤ cnt x + (if cnt x = 1 then 1 else 0) by
        have hPos := hMeet hJ hJL hJ8 x (mem_of_mem_erase hx)
        change 0 < cnt x at hPos
        split <;> omega)
    simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, mul_one] at hOthers
    have hFiltered : (H.erase v).filter (fun x => cnt x = 1) = S := by
      ext x
      simp only [S, oneContact, mem_filter, mem_erase]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · rintro ⟨hx, hx1⟩
        change cnt x = 1 at hx1
        exact ⟨⟨fun h => by subst x; omega, hx⟩, hx1⟩
    rw [card_erase_of_mem hv, hFiltered] at hOthers
    have hEraseSum := sum_erase_add H cnt hv
    omega
  intro u hu
  by_contra! hBig
  let B := L.filter (Bare G u)
  obtain ⟨C, hCB, hC7⟩ := exists_subset_card_eq (show 7 ≤ B.card from hBig)
  have hCL := hCB.trans (filter_subset _ _)
  have hC := (bareNeighbors_independent G L u).mono (coe_subset.mpr hCB)
  have hEnlarge : enlargesIn G C L := by
    by_contra hNo
    obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hC hCL hNo
    have hInc := induced_incidence_bound hC hCL hDom
    have hPriv : (oneContact G C (L \ C)).card ≤ 14 := by
      rw [← sum_fiber_sizes]
      simpa [hC7] using (sum_le_sum (s := C) (fun a ha => fiber_card_le_two hG (hFib a ha)))
    have hDegrees : (∑ a ∈ C, ordinaryContacts G L a) ≤ 91 := by
      have h := sum_le_sum (s := C) (g := fun _ => (13 : Nat)) fun a _ =>
        (show ordinaryContacts G L a ≤ G.degree a by
          have hSplit := ordinary_degree_high_low_partition G H a
          change ordinaryContacts G L a + ordinaryContacts G H a = G.degree a at hSplit
          omega).trans (hDegree a)
      simpa [hC7] using h
    omega
  obtain ⟨J, hJL, hJ, hJCard, hLost⟩ := hEnlarge
  have hJ8 : J.card = 8 := by omega
  have hKeep := card_sdiff_add_card_inter C J
  have hSub : C ∩ J ⊆ J.filter (G.Adj u) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (hCB (mem_inter.mp hx).1)).2.1⟩
  have hLower := card_le_card hSub
  have hUpper := hLowEight hJ hJL hJ8 u hu
  change (J.filter (G.Adj u)).card ≤ 4 at hUpper
  omega

#print axioms nine_high_rank_three_forces_six_low_spokes

end Erdos151.Order67
