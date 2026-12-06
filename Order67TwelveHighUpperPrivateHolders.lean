import Order67AtMostFiveHighCommon
import Order67DominatingEightPrivate
import Order67TenAnchorLinkCaps

/-! A weighted bound for low privates and high singleton holders at an eight-set. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H C A : Finset (Fin 67)}

open Classical in
/-- A private slot can hold five other highs when empty, two when half full,
and none when full. The combined private count contradicts a common neighbor. -/
theorem weighted_private_holder_contradiction (hFourFree : G.CliqueFree 4)
    (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hCL : C ⊆ lows H) (hAH : A ⊆ H)
    (hOther : (H \ A).card ≤ 6)
    (hIso : ∀ v ∈ A, ∀ w ∈ H, ¬ G.Adj v w)
    (hPure : ∀ v ∈ A, ∀ x ∈ lows H, G.Adj v x → Bare G v x)
    (hDegree : ∀ x ∈ C, G.degree x ≤ 13)
    {u : Fin 67} (hu : u ∈ H) (hCenter : ∀ x ∈ C, G.Adj u x)
    (hNoLow : ¬ enlargesIn G C (lows H))
    (hMeet : ∀ v ∈ H, ∀ J ⊆ lows H, G.IsIndepSet J → J.card = 8 →
      7 ≤ (C ∩ J).card → 0 < ordinaryContacts G J v)
    (hNoTriple : ∀ a ∈ C, ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False) : False := by
  let L := lows H
  let W := L \ C
  let O := H \ A
  let P (a : Fin 67) := fiber G C W a
  let E (a : Fin 67) := fiber G C A a
  let B (a : Fin 67) := fiber G C O a
  obtain ⟨hDomLow, hClique⟩ := induced_local_of_no_enlargement hC hCL hNoLow
  have hEH (a : Fin 67) : E a ⊆ fiber G C H a := filter_subset_filter _ hAH
  have hBH (a : Fin 67) : B a ⊆ fiber G C H a := filter_subset_filter _ sdiff_subset
  have hCross (a : Fin 67) (ha : a ∈ C) (v : Fin 67) (hv : v ∈ fiber G C H a)
      (x : Fin 67) (hx : x ∈ P a) : G.Adj v x :=
    low_holder_seen hC hCL hC8 ha hv hx (hMeet v (mem_filter.mp hv).1)
  have hEInd {a : Fin 67} {T : Finset (Fin 67)} (hT : T ⊆ E a) : G.IsIndepSet T :=
    fun v hv w hw _ => hIso v (mem_filter.mp (hT hv)).1 w (hAH (mem_filter.mp (hT hw)).1)
  have hP2 (a : Fin 67) (ha : a ∈ C) : (P a).card ≤ 2 := fiber_card_le_two hFourFree (hClique a ha)
  have hE2 (a : Fin 67) (ha : a ∈ C) : (E a).card ≤ 2 := by
    by_contra! hBig
    obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (show 3 ≤ (E a).card by omega)
    exact hNoTriple a ha T (hT.trans (hEH a)) hT3 (hEInd hT)
  have hPE (a : Fin 67) (ha : a ∈ C) (hPos : 0 < (E a).card) : (P a).card = 0 := by
    obtain ⟨v, hv⟩ := card_pos.mp hPos
    have hva := hPure v (mem_filter.mp hv).1 a (hCL ha) (fiber_contact hv).2
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hva.2 ⟨x, (hCross a ha v (hEH a hv) x hx).symm, (fiber_contact hx).2⟩
  have hSlot (a : Fin 67) (ha : a ∈ C) : (P a).card + (E a).card ≤ 2 := by
    have hp := hP2 a ha
    have he := hE2 a ha
    by_cases hPos : 0 < (E a).card
    · have := hPE a ha hPos
      omega
    · omega
  have hStrict (a : Fin 67) (ha : a ∈ C) (v : Fin 67) (hv : v ∈ B a) :
      (P a).card + (E a).card ≤ 1 := by
    obtain ⟨hvH, hvA⟩ := mem_sdiff.mp (mem_filter.mp hv).1
    have hvF := hBH a hv
    have hP1 : (P a).card ≤ 1 := by
      by_contra! hLarge
      obtain ⟨T, hT, hT2⟩ := exists_subset_card_eq (show 2 ≤ (P a).card by omega)
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hT2
      have hx : x ∈ P a := hT (by simp)
      have hy : y ∈ P a := hT (by simp)
      exact four_clique_absurd hFourFree (fiber_contact hx).2.symm (fiber_contact hy).2.symm
        (hClique a ha hx hy hxy) (fiber_contact hv).2 (hCross a ha v hvF x hx) (hCross a ha v hvF y hy)
    have hE1 : (E a).card ≤ 1 := by
      by_contra! hLarge
      obtain ⟨T, hT, hT2⟩ := exists_subset_card_eq (show 2 ≤ (E a).card by omega)
      have hvT : v ∉ T := fun h => hvA (mem_filter.mp (hT h)).1
      have hInsert : G.IsIndepSet (insert v T : Finset (Fin 67)) :=
        indep_insert_of_misses (hEInd hT) fun w hw hadj => hIso w (mem_filter.mp (hT hw)).1 v hvH hadj.symm
      exact hNoTriple a ha _ (insert_subset hvF (hT.trans (hEH a))) (by simp [hvT, hT2]) hInsert
    by_cases hPos : 0 < (E a).card
    · have := hPE a ha hPos
      omega
    · omega
  have hB5 (a : Fin 67) (ha : a ∈ C) : (B a).card ≤ 5 := by
    have hTri : G.CliqueFreeOn (B a : Set (Fin 67)) 3 := by
      intro T hTB hTC
      exact hFourFree _ (hTC.insert (a := a) fun v hv => (fiber_contact (hTB hv)).2.symm)
    apply triangleFree_independentTwo_card_le_five hTri
    intro T hTB hTI
    by_contra! hBig
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    exact hNoTriple a ha R (hRT.trans (hTB.trans (hBH a))) hR3 (hTI.mono (coe_subset.mpr hRT))
  have hB2 (a : Fin 67) (ha : a ∈ C) (hUsed : 0 < (P a).card + (E a).card) : (B a).card ≤ 2 := by
    by_cases hPPos : 0 < (P a).card
    · obtain ⟨x, hx⟩ := card_pos.mp hPPos
      have hBInd : G.IsIndepSet (B a : Set (Fin 67)) := by
        intro v hv w hw _ hvw
        exact four_clique_absurd hFourFree (fiber_contact hv).2.symm (fiber_contact hw).2.symm hvw
          (fiber_contact hx).2 (hCross a ha v (hBH a hv) x hx).symm (hCross a ha w (hBH a hw) x hx).symm
      by_contra! hBig
      obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (show 3 ≤ (B a).card by omega)
      exact hNoTriple a ha T (hT.trans (hBH a)) hT3 (hBInd.mono (coe_subset.mpr hT))
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (E a).card by omega)
      have hxA := (mem_filter.mp hx).1
      have hBClique : G.IsClique (B a : Set (Fin 67)) := by
        intro v hv w hw hvw
        by_contra hNot
        let T : Finset (Fin 67) := {v, w}
        have hT : T ⊆ B a := insert_subset hv (singleton_subset_iff.mpr hw)
        have hTI : G.IsIndepSet T := indep_insert_of_misses (by simp : G.IsIndepSet ({w} : Finset (Fin 67)))
          (fun y hy => by rw [mem_singleton.mp hy]; exact hNot)
        have hxT : x ∉ T := fun h => (mem_sdiff.mp (mem_filter.mp (hT h)).1).2 hxA
        have hInsert : G.IsIndepSet (insert x T : Finset (Fin 67)) :=
          indep_insert_of_misses hTI fun y hy => hIso x hxA y (mem_sdiff.mp (mem_filter.mp (hT hy)).1).1
        have hThree : (insert x T).card = 3 := by rw [card_insert_of_notMem hxT]; simp [T, hvw]
        exact hNoTriple a ha _ (insert_subset (hEH a hx) (hT.trans (hBH a))) hThree hInsert
      exact fiber_card_le_two hFourFree hBClique
  have hWeighted (a : Fin 67) (ha : a ∈ C) : 2 * (B a).card + 5 * ((P a).card + (E a).card) ≤ 10 := by
    by_cases hPos : 0 < (B a).card
    · obtain ⟨v, hv⟩ := card_pos.mp hPos
      have hOne := hStrict a ha v hv
      by_cases hUsed : 0 < (P a).card + (E a).card
      · have := hB2 a ha hUsed
        omega
      · have := hB5 a ha
        omega
    · have := hSlot a ha
      omega
  have hDom (v : Fin 67) (hv : v ∉ C) : ∃ a ∈ C, G.Adj v a := by
    have hPos : 0 < ordinaryContacts G C v := by
      by_cases hvH : v ∈ H
      · exact hMeet v hvH C hCL hC hC8 (by simp [hC8])
      · exact hDomLow v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvH⟩, hv⟩)
    obtain ⟨a, ha⟩ := card_pos.mp hPos
    exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hu
  have hPrivate := dominating_eight_private_holders hC8 hC huC hDom hCenter hDegree
  change 20 ≤ (oneContact G C (univ \ C)).card at hPrivate
  have hCover : oneContact G C (univ \ C) ⊆ oneContact G C W ∪ oneContact G C A ∪ oneContact G C O := by
    intro v hv
    obtain ⟨hvOut, hvOne⟩ := mem_filter.mp hv
    by_cases hvH : v ∈ H
    · by_cases hvA : v ∈ A
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvA, hvOne⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvH, hvA⟩, hvOne⟩)
    · have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvH⟩, (mem_sdiff.mp hvOut).2⟩
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvW, hvOne⟩))
  have hCoverCard := (card_le_card hCover).trans (card_union_le _ _)
  have hPairCard := card_union_le (oneContact G C W) (oneContact G C A)
  have hOtherCard : (oneContact G C O).card ≤ 6 := (card_le_card (filter_subset _ _)).trans hOther
  have hCap := sum_le_sum hWeighted
  change (∑ a ∈ C, (2 * (fiber G C O a).card + 5 * ((fiber G C W a).card + (fiber G C A a).card))) ≤
    ∑ _a ∈ C, 10 at hCap
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_fiber_sizes, sum_fiber_sizes,
    sum_fiber_sizes, sum_const, smul_eq_mul, hC8] at hCap
  omega

open Classical in
/-- The near-nine and near-ten exclusions provide all retention hypotheses for the weighted ledger. -/
theorem retained_private_holder_contradiction (hFourFree : G.CliqueFree 4)
    (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hCL : C ⊆ lows H) (hAH : A ⊆ H)
    (hOther : (H \ A).card ≤ 6)
    (hIso : ∀ v ∈ A, ∀ w ∈ H, ¬ G.Adj v w)
    (hPure : ∀ v ∈ A, ∀ x ∈ lows H, G.Adj v x → Bare G v x)
    (hDegree : ∀ x ∈ C, G.degree x ≤ 13)
    {u : Fin 67} (hu : u ∈ H) (hCenter : ∀ x ∈ C, G.Adj u x)
    (hNoNine : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 9 → (J ∩ H).card ≤ 1 →
      7 ≤ (C ∩ J).card → False)
    (hNoTen : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 10 → (J ∩ H).card ≤ 3 →
      6 ≤ (C ∩ J).card → False) : False := by
  refine weighted_private_holder_contradiction hFourFree hC hC8 hCL hAH hOther hIso hPure hDegree hu
    hCenter ?_ ?_ ?_
  · rintro ⟨J, hJL, hJ, hSize, hLost⟩
    have hPart := card_sdiff_add_card_inter C J
    have hEmpty := low_inter_empty hJL
    exact hNoNine J hJ (by omega) (by simp [hEmpty]) (by omega)
  · intro v hv J hJL hJ hJ8 hRetain
    by_contra! hNone
    have hvJ : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
    have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
      intro hvx
      have hPos : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
      omega
    have hNew : G.IsIndepSet (insert v J : Finset (Fin 67)) := indep_insert_of_misses hJ hMiss
    have hSize : (insert v J).card = 9 := by simp [hvJ, hJ8]
    have hWidth : ((insert v J) ∩ H).card ≤ 1 := by
      have hEmpty := low_inter_empty hJL
      simp [hv, hEmpty]
    have hKeep := card_le_card (show C ∩ J ⊆ C ∩ insert v J from
      inter_subset_inter Subset.rfl (subset_insert v J))
    exact hNoNine _ hNew hSize hWidth (hRetain.trans hKeep)
  · intro a ha T hT hT3 hTI
    let J := C.erase a ∪ T
    have hTH : T ⊆ H := hT.trans (filter_subset _ _)
    have hDis : Disjoint (C.erase a) T := disjoint_left.mpr fun v hv hw =>
      (mem_sdiff.mp (hCL (mem_of_mem_erase hv))).2 (hTH hw)
    have hPriv (v : Fin 67) (hv : v ∈ T) (w : Fin 67) (hw : w ∈ C.erase a) : ¬ G.Adj v w := by
      have hvOut : v ∉ C := fun hvC => (mem_sdiff.mp (hCL hvC)).2 (hTH hv)
      exact (fiber_private (hT hv) hvOut).2.2 w (mem_of_mem_erase hw) (ne_of_mem_erase hw)
    have hJ : G.IsIndepSet J := by
      intro v hv w hw hNe
      rcases mem_union.mp hv with hvC | hvT <;> rcases mem_union.mp hw with hwC | hwT
      · exact hC (mem_of_mem_erase hvC) (mem_of_mem_erase hwC) hNe
      · exact fun h => hPriv w hwT v hvC h.symm
      · exact hPriv v hvT w hwC
      · exact hTI hvT hwT hNe
    have hJ10 : J.card = 10 := by
      change (C.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hC8, hT3]
    have hWidth : (J ∩ H).card ≤ 3 := by
      rw [← hT3]
      apply card_le_card
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      rcases mem_union.mp hvJ with hvC | hvT
      · exact False.elim ((mem_sdiff.mp (hCL (mem_of_mem_erase hvC))).2 hvH)
      · exact hvT
    have hKeep : C.erase a ⊆ C ∩ J := fun v hv => mem_inter.mpr ⟨mem_of_mem_erase hv, mem_union_left _ hv⟩
    have hKept := card_le_card hKeep
    rw [card_erase_of_mem ha, hC8] at hKept
    exact hNoTen J hJ hJ10 hWidth (by omega)

#print axioms retained_private_holder_contradiction

end Erdos151.Order67.TwelveHighUpper
