import Order67ElevenHighThirteenInitial
import Order67AtMostFiveHighCommon

/-! The private-fiber contradiction for seven ordinarily isolated eight-spoke highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts oneContact fiber fiber_contact fiber_private
  sum_fiber_sizes induced_local_of_no_enlargement enlargesIn fiber_card_le_two
  low_holder_seen four_clique_absurd)

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Low private vertices and eight-spoke holders have two slots per anchor.
A holder from the four other highs makes its anchor's bound strict. -/
theorem Context.twelve_seven_eight_spokes_private_fiber_impossible (c : Context G H)
    (hSeven : (H.filter (fun v => spokes G H v = 8)).card = 7)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ G.Adj v w)
    (hPureLow : ∀ v ∈ H, spokes G H v = 8 → ∀ x ∈ lows H, G.Adj v x → Bare G v x)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hNoNine : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 9 → (J ∩ H).card ≤ 1 →
      7 ≤ (((lows H).filter (Bare G u)) ∩ J).card → False)
    (hNoTen : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 10 → (J ∩ H).card ≤ 3 →
      6 ≤ (((lows H).filter (Bare G u)) ∩ J).card → False) : False := by
  let L := lows H
  let C := L.filter (Bare G u)
  let A := H.filter (fun v => spokes G H v = 8)
  let O := H \ A
  let W := L \ C
  let P (a : Fin 67) := fiber G C W a
  let E (a : Fin 67) := fiber G C A a
  have hC : G.IsIndepSet C := bareNeighbors_independent G L u
  have hCL : C ⊆ L := filter_subset _ _
  have hC8 : C.card = 8 := hu8
  have hAH : A ⊆ H := filter_subset _ _
  have hA7 : A.card = 7 := hSeven
  have hO4 : O.card = 4 := by simp [O, card_sdiff_of_subset hAH, c.eleven, hA7]
  have hIso (v : Fin 67) (hv : v ∈ A) (w : Fin 67) (hw : w ∈ H) : ¬ G.Adj v w := by
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hv
    exact hIsolated v hvH hv8 w hw
  have hNoLow : ¬ enlargesIn G C L := by
    rintro ⟨J, hJL, hJ, hSize, hLost⟩
    have hPart := card_sdiff_add_card_inter C J
    have hEmpty := low_inter_empty hJL
    apply hNoNine J hJ (by omega) (by simp [hEmpty])
    change 7 ≤ (C ∩ J).card
    omega
  obtain ⟨hDomLow, hClique⟩ := induced_local_of_no_enlargement hC hCL hNoLow
  have hMeet (v : Fin 67) (hv : v ∈ H) : ∀ J ⊆ L, G.IsIndepSet J → J.card = 8 →
      7 ≤ (C ∩ J).card → 0 < ordinaryContacts G J v := by
    intro J hJL hJ hJ8 hRetain
    by_contra! hNone
    have hvJ : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
    have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
      intro hvx
      have hPos : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
      omega
    have hI : G.IsIndepSet (insert v J : Finset (Fin 67)) := indep_insert_of_misses hJ hMiss
    have hI9 : (insert v J).card = 9 := by simp [hvJ, hJ8]
    have hWidth : ((insert v J) ∩ H).card ≤ 1 := by
      have hEmpty := low_inter_empty hJL
      simp [hv, hEmpty]
    have hKeep := card_le_card (show C ∩ J ⊆ C ∩ insert v J from
      inter_subset_inter Subset.rfl (subset_insert v J))
    exact hNoNine _ hI hI9 hWidth (hRetain.trans hKeep)
  have hCross (a : Fin 67) (ha : a ∈ C) (v : Fin 67) (hv : v ∈ fiber G C H a)
      (x : Fin 67) (hx : x ∈ P a) : G.Adj v x :=
    low_holder_seen hC hCL hC8 ha hv hx (hMeet v (mem_filter.mp hv).1)
  have hNoTriple (a : Fin 67) (ha : a ∈ C) (T : Finset (Fin 67))
      (hT : T ⊆ fiber G C H a) (hT3 : T.card = 3) (hTI : G.IsIndepSet T) : False := by
    let J := C.erase a ∪ T
    have hTH : T ⊆ H := hT.trans (filter_subset _ _)
    have hDis : Disjoint (C.erase a) T := disjoint_left.mpr fun v hv hw =>
      (mem_sdiff.mp (hCL (mem_of_mem_erase hv))).2 (hTH hw)
    have hPriv (v : Fin 67) (hv : v ∈ T) (w : Fin 67) (hw : w ∈ C.erase a) : ¬ G.Adj v w := by
      have hvOut : v ∉ C := fun hvC => (mem_sdiff.mp (hCL hvC)).2 (hTH hv)
      exact (fiber_private (hT hv) hvOut).2.2 w (mem_of_mem_erase hw) (ne_of_mem_erase hw)
    have hJ : G.IsIndepSet J := by
      intro v hv w hw hNe
      change v ∈ J at hv
      change w ∈ J at hw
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
    apply hNoTen J hJ hJ10 hWidth
    change 6 ≤ (C ∩ J).card
    omega
  have hEtoH (a : Fin 67) : E a ⊆ fiber G C H a := filter_subset_filter _ hAH
  have hPE (a : Fin 67) (ha : a ∈ C) (hPos : 0 < (E a).card) : (P a).card = 0 := by
    obtain ⟨v, hv⟩ := card_pos.mp hPos
    have hvA : v ∈ A := (mem_filter.mp hv).1
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hvA
    have hva := hPureLow v hvH hv8 a (hCL ha) (fiber_contact hv).2
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hva.2 ⟨x, (hCross a ha v (hEtoH a hv) x hx).symm, (fiber_contact hx).2⟩
  have hE2 (a : Fin 67) (ha : a ∈ C) : (E a).card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (show 3 ≤ (E a).card by omega)
    have hTI : G.IsIndepSet T := fun v hv w hw _ =>
      hIso v (mem_filter.mp (hT hv)).1 w (hAH (mem_filter.mp (hT hw)).1)
    exact hNoTriple a ha T (hT.trans (hEtoH a)) hT3 hTI
  have hSlot (a : Fin 67) (ha : a ∈ C) : (P a).card + (E a).card ≤ 2 := by
    have hP := fiber_card_le_two c.fourFree (hClique a ha)
    change (P a).card ≤ 2 at hP
    have hE := hE2 a ha
    by_cases hn : 0 < (E a).card
    · have hZero := hPE a ha hn
      omega
    · omega
  have hStrict (a : Fin 67) (ha : a ∈ C) (v : Fin 67) (hv : v ∈ fiber G C O a) :
      (P a).card + (E a).card < 2 := by
    obtain ⟨hvH, hvA⟩ := mem_sdiff.mp (mem_filter.mp hv).1
    have hvF : v ∈ fiber G C H a := filter_subset_filter _ sdiff_subset hv
    have hP1 : (P a).card ≤ 1 := by
      by_contra! hLarge
      obtain ⟨T, hT, hT2⟩ := exists_subset_card_eq (show 2 ≤ (P a).card by omega)
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hT2
      have hx : x ∈ P a := hT (by simp)
      have hy : y ∈ P a := hT (by simp)
      exact four_clique_absurd c.fourFree (fiber_contact hx).2.symm (fiber_contact hy).2.symm
        (hClique a ha hx hy hxy) (fiber_contact hv).2 (hCross a ha v hvF x hx) (hCross a ha v hvF y hy)
    have hE1 : (E a).card ≤ 1 := by
      by_contra! hLarge
      obtain ⟨T, hT, hT2⟩ := exists_subset_card_eq (show 2 ≤ (E a).card by omega)
      have hvT : v ∉ T := fun h => hvA (mem_filter.mp (hT h)).1
      have hTI : G.IsIndepSet T := fun x hx y hy _ =>
        hIso x (mem_filter.mp (hT hx)).1 y (hAH (mem_filter.mp (hT hy)).1)
      have hInsert : G.IsIndepSet (insert v T : Finset (Fin 67)) :=
        indep_insert_of_misses hTI fun w hw hadj => hIso w (mem_filter.mp (hT hw)).1 v hvH hadj.symm
      exact hNoTriple a ha (insert v T) (insert_subset hvF (hT.trans (hEtoH a)))
        (by simp [hvT, hT2]) hInsert
    by_cases hPos : 0 < (E a).card
    · have hZero := hPE a ha hPos
      omega
    · omega
  have hDom (v : Fin 67) (hv : v ∉ C) : ∃ a ∈ C, G.Adj v a := by
    have hPos : 0 < ordinaryContacts G C v := by
      by_cases hvH : v ∈ H
      · exact hMeet v hvH C hCL hC hC8 (by simp [hC8])
      · exact hDomLow v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvH⟩, hv⟩)
    obtain ⟨a, ha⟩ := card_pos.mp hPos
    exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  have hLedger := ordinary_private_card_add_degree_sum hC hDom
  change (∑ v ∈ C, G.degree v) + (oneContact G C (univ \ C)).card =
    2 * (67 - C.card) + (∑ v ∈ univ \ C, (ordinaryContacts G C v - 2)) at hLedger
  have hDegrees : (∑ v ∈ C, G.degree v) ≤ 104 := by
    simpa [hC8] using (sum_le_sum (s := C) (fun v _ => c.degree v))
  have hContact : ordinaryContacts G C u = 8 := by
    change (C.filter (G.Adj u)).card = 8
    rw [filter_eq_self.mpr (fun v hv => (mem_filter.mp hv).2.1), hC8]
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hu
  have hExcess := single_le_sum (s := univ \ C) (f := fun v => ordinaryContacts G C v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huC⟩)
  have hCount : 20 ≤ (oneContact G C (univ \ C)).card := by omega
  have hCover : oneContact G C (univ \ C) ⊆
      oneContact G C W ∪ oneContact G C A ∪ oneContact G C O := by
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
  have hOtherCard : (oneContact G C O).card ≤ 4 := (card_le_card (filter_subset _ _)).trans_eq hO4
  have hCap := sum_le_sum (s := C) hSlot
  change (∑ a ∈ C, ((fiber G C W a).card + (fiber G C A a).card)) ≤ ∑ _a ∈ C, 2 at hCap
  rw [sum_add_distrib, sum_fiber_sizes, sum_fiber_sizes, sum_const, smul_eq_mul, hC8] at hCap
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (oneContact G C O).card by omega)
  obtain ⟨hvO, hvOne⟩ := mem_filter.mp hv
  obtain ⟨a, haUnique⟩ := card_eq_one.mp hvOne
  have hvFiber : v ∈ fiber G C O a := mem_filter.mpr ⟨hvO, haUnique⟩
  have ha := (fiber_contact hvFiber).1
  have hLess := sum_lt_sum (s := C) hSlot ⟨a, ha, hStrict a ha v hvFiber⟩
  change (∑ a ∈ C, ((fiber G C W a).card + (fiber G C A a).card)) < ∑ _a ∈ C, 2 at hLess
  rw [sum_add_distrib, sum_fiber_sizes, sum_fiber_sizes, sum_const, smul_eq_mul, hC8] at hLess
  omega

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_seven_eight_spokes_private_fiber_impossible
