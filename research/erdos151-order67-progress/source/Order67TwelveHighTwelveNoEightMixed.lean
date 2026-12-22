import Order67TwelveHighTwelveNoEightTen
import Order67TwelveHighTwelveNoEightMixedWeights

/-! Retained rows around a seven-spoke high with a high bare neighbor. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound bare_grade_spoke_split)
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def sevenHighs (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  H.filter fun v => spokes G H v = 7

open Classical in
noncomputable def sevenHighsWithHighBareNeighbor (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  (sevenHighs G H).filter fun v => bareDegree G v = 8

private theorem reverse_bare {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzy, hzx⟩ => h.2 ⟨z, hzx, hzy⟩⟩

open Classical in
private theorem Context.no_eight_eleven_local_of_positive_successor_retention (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {I : Finset (Fin 67)} {v : Fin 67} (hv : v ∈ H) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hKeep : 2 ≤ bareContacts G (I \ H) v) : OrdinaryLocal G I := by
  by_contra hNo
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
  have hJSize := hStep.size
  have hJKeep := low_contacts_drop_at_most_one (H := H) v hStep
  have hvJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hNone := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hJ (by omega)).2 v
    (mem_sdiff.mpr ⟨hv, hvJ⟩)
  omega

open Classical in
private theorem Context.no_eight_no_eleven_width_six_retaining_four (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hSeven : ∀ x ∈ H, spokes G H x = 7 → bareDegree G x ≤ 8)
    (hEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≤ 3)
    {I : Finset (Fin 67)} {v : Fin 67} (hv : v ∈ H) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hKeep : 4 ≤ bareContacts G (I \ H) v) : False := by
  have hvI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLocal := c.no_eight_eleven_local_of_positive_successor_retention hAlpha hSpokes hv hI hSize (by omega)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hSize
  have hMark := c.no_eight_marked_budget hSpokes hI (mem_sdiff.mpr ⟨hv, hvI⟩)
  have hRaw := c.no_eight_raw_seven_deficit hAlpha hSpokes hSeven hEleven I
  have hCenter := effective_add_center_excess_le_raw (H := H) hI hvI
  omega

open Classical in
theorem Context.no_eight_no_ten_width_four_retaining_five (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hSeven : ∀ x ∈ H, spokes G H x = 7 → bareDegree G x ≤ 8)
    (hEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≤ 3)
    {I : Finset (Fin 67)} {v : Fin 67} (hv : v ∈ H) (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hKeep : 5 ≤ bareContacts G (I \ H) v) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNo
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
    have hJSize := hStep.size
    have hJWidth := step_high_bound (H := H) hStep
    have hJKeep := low_contacts_drop_at_most_one (H := H) v hStep
    exact c.no_eight_no_eleven_width_six_retaining_four hAlpha hSpokes hSeven hEleven hv hJ
      (by omega) (by omega) (by omega)
  let M := sevenHighs G H
  have hvI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal hSize
  have hMark := c.no_eight_marked_budget_with_seven_omissions hSpokes hSeven hI (mem_sdiff.mpr ⟨hv, hvI⟩)
  change effective G I + bareContacts G (I \ H) v + sevenSpokeLoss G H I + ((M \ I).erase v).card ≤ _ at hMark
  have hM8 := c.no_eight_seven_class_card_ge_eight hAlpha hSpokes hSeven
  change 8 ≤ M.card at hM8
  have hCut := card_sdiff_add_card_inter M I
  rw [inter_comm M I] at hCut
  have hSub : (I ∩ M).card ≤ (I ∩ H).card := card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
  have hErase : (M \ I).card ≤ ((M \ I).erase v).card + 1 := by
    by_cases h : v ∈ M \ I
    · rw [card_erase_of_mem h]
      omega
    · simp [h]
  have hRaw := c.no_eight_raw_seven_deficit hAlpha hSpokes hSeven hEleven I
  have hCenter := effective_add_center_excess_le_raw (H := H) hI hvI
  omega

open Classical in
private theorem Context.no_eight_no_nine_width_two_retaining_six (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hSeven : ∀ x ∈ H, spokes G H x = 7 → bareDegree G x ≤ 8)
    (hEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≤ 3)
    {I : Finset (Fin 67)} {v : Fin 67} (hv : v ∈ H) (hI : G.IsIndepSet I) (hSize : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 2) (hKeep : 6 ≤ bareContacts G (I \ H) v) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNo
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
    have hJSize := hStep.size
    have hJWidth := step_high_bound (H := H) hStep
    have hJKeep := low_contacts_drop_at_most_one (H := H) v hStep
    exact c.no_eight_no_ten_width_four_retaining_five hAlpha hSpokes hSeven hEleven hv hJ
      (by omega) (by omega) (by omega)
  have hvI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hSize
  have hRaw := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade (r := 10) (fun w hw =>
    c.no_eight_grade_le_ten hAlpha hSpokes hSeven hEleven (mem_inter.mp hw).2)
  have hCut := card_sdiff_add_card_inter I H
  have hCenter := effective_add_center_excess_le_raw (H := H) hI hvI
  omega

open Classical in
theorem Context.no_eight_nonseven_has_two_seven_neighbors (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hSeven : ∀ x ∈ H, spokes G H x = 7 → bareDegree G x ≤ 8)
    {v : Fin 67} (hv : v ∈ H \ sevenHighs G H) : 2 ≤ bareContacts G (sevenHighs G H) v := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hSize := hMax.card_eq.trans hAlpha
  have hM : I ∩ H = sevenHighs G H := (c.no_eight_maximum_high_support hAlpha hSpokes hSeven hI hSize).1
  obtain ⟨hvH, hvM⟩ := mem_sdiff.mp hv
  have hvI : v ∉ I := fun h => hvM (hM ▸ mem_inter.mpr ⟨h, hvH⟩)
  rw [← hM]
  exact c.no_eight_twelve_cut_saturated hSpokes hAlpha hI hSize (mem_sdiff.mpr ⟨hvH, hvI⟩)

open Classical in
private theorem seven_high_bare_neighbors_in_grade_eight
    (hSeven : ∀ x ∈ H, spokes G H x = 7 → bareDegree G x ≤ 8)
    {v : Fin 67} (hv : v ∈ H) : (sevenHighs G H).filter (Bare G v) ⊆ sevenHighsWithHighBareNeighbor G H := by
  intro w hw
  obtain ⟨hwM, hvw⟩ := mem_filter.mp hw
  have hwH := (mem_filter.mp hwM).1
  have hw7 := (mem_filter.mp hwM).2
  have hUpper := hSeven w hwH hw7
  have hSplit := bare_grade_spoke_split (G := G) (H := H) w
  have hOne : 0 < bareContacts G H w := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, reverse_bare hvw⟩⟩
  exact mem_filter.mpr ⟨hwM, by omega⟩

open Classical in
private theorem Context.no_eight_spoke_mixed_small_grade_caps (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hSeven : ∀ x ∈ H, spokes G H x = 7 → bareDegree G x ≤ 8)
    (hEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≤ 3)
    (hSmall : (sevenHighsWithHighBareNeighbor G H).card ≤ 4) :
    (H \ sevenHighs G H).card ≤ 2 ∧ ∀ v ∈ H, bareDegree G v ≤ 9 := by
  let M := sevenHighs G H
  let X := H \ M
  let P := sevenHighsWithHighBareNeighbor G H
  let F (v : Fin 67) := M.filter (Bare G v)
  change P.card ≤ 4 at hSmall
  have hF (v : Fin 67) (hv : v ∈ X) : F v ⊆ P := seven_high_bare_neighbors_in_grade_eight hSeven (mem_sdiff.mp hv).1
  have hTwo (v : Fin 67) (hv : v ∈ X) : 2 ≤ (F v).card :=
    c.no_eight_nonseven_has_two_seven_neighbors hAlpha hSpokes hSeven hv
  have hDis : (X : Set (Fin 67)).PairwiseDisjoint F := by
    intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro x hxv hxw
    obtain ⟨hxM, hvx⟩ := mem_filter.mp hxv
    have hxH := (mem_filter.mp hxM).1
    have hx7 := (mem_filter.mp hxM).2
    have hGrade := hSeven x hxH hx7
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    have hCap : (H.filter (Bare G x)).card ≤ 1 := by
      change bareContacts G H x ≤ 1
      omega
    exact hne (card_le_one.mp hCap v (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, reverse_bare hvx⟩)
      w (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, reverse_bare (mem_filter.mp hxw).2⟩))
  have hSum := card_le_card (show X.biUnion F ⊆ P from fun w hw => by
    obtain ⟨v, hv, hwv⟩ := mem_biUnion.mp hw
    exact hF v hv hwv)
  rw [card_biUnion hDis] at hSum
  have hAtLeast := sum_le_sum hTwo
  rw [sum_const, smul_eq_mul] at hAtLeast
  have hX2 : X.card ≤ 2 := by omega
  change X.card ≤ 2 ∧ _
  refine ⟨hX2, ?_⟩
  intro v hv
  by_cases hvM : v ∈ M
  · exact (hSeven v hv (mem_filter.mp hvM).2).trans (by decide)
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv, hvM⟩
  let B := H.filter (Bare G v)
  have hSub : F v ⊆ B := filter_subset_filter _ (filter_subset _ _)
  have hB : B \ F v ⊆ X.erase v := by
    intro w hw
    obtain ⟨hwB, hwF⟩ := mem_sdiff.mp hw
    obtain ⟨hwH, hvw⟩ := mem_filter.mp hwB
    exact mem_erase.mpr ⟨hvw.1.ne.symm, mem_sdiff.mpr ⟨hwH, fun hwM => hwF (mem_filter.mpr ⟨hwM, hvw⟩)⟩⟩
  have hCut := card_sdiff_add_card_eq_card hSub
  have hRest := card_le_card hB
  rw [card_erase_of_mem hvX] at hRest
  have hSplit := bare_grade_spoke_split (G := G) (H := H) v
  change bareDegree G v = spokes G H v + B.card at hSplit
  have hMore := hSpokes v hv
  have hNot : spokes G H v ≠ 7 := fun h => hvM (mem_filter.mpr ⟨hv, h⟩)
  by_cases hX1 : X.card ≤ 1
  · have hMCap := card_le_card (hF v hvX)
    have hGrade := c.no_eight_grade_le_ten hAlpha hSpokes hSeven hEleven hv
    by_contra! h10
    have hSpoke := c.no_eight_grade_ten_spokes_le_three hAlpha hSpokes hSeven hEleven hv (by omega)
    omega
  · obtain ⟨w, hwX, hwv⟩ : ∃ w ∈ X, w ≠ v := by
      by_contra! hNo
      have hXSub : X ⊆ {v} := fun w hw => mem_singleton.mpr (hNo w hw)
      have hCount := card_le_card hXSub
      simp only [card_singleton] at hCount
      omega
    have hUnion := card_le_card (union_subset (hF v hvX) (hF w hwX))
    rw [card_union_of_disjoint (hDis hvX hwX hwv.symm)] at hUnion
    have := hTwo w hwX
    omega

open Classical in
private theorem Context.no_eight_raw_with_small_complement_and_grade_seven (c : Context G H)
    (hSeven : ∀ x ∈ H, spokes G H x = 7 → bareDegree G x ≤ 8)
    (hNine : ∀ x ∈ H, bareDegree G x ≤ 9) (hX2 : (H \ sevenHighs G H).card ≤ 2)
    {I : Finset (Fin 67)} {w : Fin 67} (hw : w ∈ I ∩ H) (hw7 : bareDegree G w ≤ 7) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 3 * (I ∩ H).card + 1 := by
  let X := H \ sevenHighs G H
  let S := I ∩ H
  let U := S.erase w
  change X.card ≤ 2 at hX2
  have hEach (v : Fin 67) (hv : v ∈ U) : bareDegree G v ≤ 8 + (if v ∈ X then 1 else 0) := by
    have hvH := (mem_inter.mp (mem_of_mem_erase hv)).2
    by_cases hvX : v ∈ X
    · simpa only [if_pos hvX] using hNine v hvH
    · have hvM : v ∈ sevenHighs G H := by by_contra h; exact hvX (mem_sdiff.mpr ⟨hvH, h⟩)
      simpa only [if_neg hvX, add_zero] using hSeven v hvH (mem_filter.mp hvM).2
  have hBound := sum_le_sum hEach
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one] at hBound
  have hCount : (U.filter (· ∈ X)).card ≤ X.card := card_le_card (fun v hv => (mem_filter.mp hv).2)
  have hSum := sum_erase_add S (bareDegree G) hw
  change (∑ x ∈ U, bareDegree G x) + bareDegree G w = ∑ x ∈ S, bareDegree G x at hSum
  have hCard := card_erase_add_one (show w ∈ S from hw)
  change U.card + 1 = S.card at hCard
  have hRaw := c.many.raw_partition_bound I
  have hCut := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCut
  change _ ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hRaw
  change _ ≤ 5 * I.card + 3 * S.card + 1
  omega

open Classical in
private theorem Context.no_eight_no_mixed_nine_with_grade_seven (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hSeven : ∀ x ∈ H, spokes G H x = 7 → bareDegree G x ≤ 8)
    (hEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≤ 3)
    (hNine : ∀ x ∈ H, bareDegree G x ≤ 9) (hX2 : (H \ sevenHighs G H).card ≤ 2)
    {J : Finset (Fin 67)} {v p w : Fin 67} (hv : v ∈ sevenHighs G H) (hp : p ∈ H \ sevenHighs G H)
    (hvp : Bare G v p) (hpJ : p ∈ J) (hwJ : w ∈ J ∩ H) (hw7 : bareDegree G w ≤ 7)
    (hJ : G.IsIndepSet J) (hJ9 : J.card = 9) (hJWidth : (J ∩ H).card ≤ 3)
    (hJKeep : 6 ≤ bareContacts G (J \ H) v) : False := by
  let M := sevenHighs G H
  have hvH := (mem_filter.mp hv).1
  have hJNo : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hvJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine c.many.fourFree c.many.no14 hJ hLocal hJ9
    have hCenter := effective_add_center_excess_le_raw (H := H) hJ hvJ
    have hRaw := c.no_eight_raw_with_small_complement_and_grade_seven hSeven hNine hX2 hwJ hw7
    omega
  obtain ⟨K, hK, hJK⟩ := exists_ordinary_enlargement_step hJ hJNo
  have hK10 : K.card = 10 := hJK.size.trans (by rw [hJ9])
  have hQ := low_contacts_drop_at_most_one (H := H) v hJK
  have hKKeep : 5 ≤ bareContacts G (K \ H) v := by omega
  have hChain : EnlargementChain J K 1 := .step hJK.size hJK.lost (.refl K)
  have hW := enlargement_chain_high_count (H := H) hChain
  have hK5 : (K ∩ H).card = 5 := by
    by_contra hNot
    exact c.no_eight_no_ten_width_four_retaining_five hAlpha hSpokes hSeven hEleven hvH hK hK10 (by omega) hKKeep
  have hRetain : J ∩ H ⊆ K := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hpK := hRetain (mem_inter.mpr ⟨hpJ, (mem_sdiff.mp hp).1⟩)
  have hwK := hRetain hwJ
  have hvK := omitted_of_positive_low_contacts hK (by omega : 0 < bareContacts G (K \ H) v)
  have hKLocal : OrdinaryLocal G K := by
    by_contra hNo
    obtain ⟨I, hI, hKI⟩ := exists_ordinary_enlargement_step hK hNo
    have hI11 : I.card = 11 := hKI.size.trans (by rw [hK10])
    have hIQL := low_contacts_drop_at_most_one (H := H) v hKI
    have hIKeep : 4 ≤ bareContacts G (I \ H) v := by omega
    have hNext : EnlargementChain K I 1 := .step hKI.size hKI.lost (.refl I)
    have hWidth := enlargement_chain_high_count (H := H) hNext
    have hI7 : (I ∩ H).card = 7 := by
      by_contra hNot
      exact c.no_eight_no_eleven_width_six_retaining_four hAlpha hSpokes hSeven hEleven hvH hI hI11
        (by omega) hIKeep
    have hRet : K ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have hpS : p ∈ I ∩ H := mem_inter.mpr ⟨hRet (mem_inter.mpr ⟨hpK, (mem_sdiff.mp hp).1⟩), (mem_sdiff.mp hp).1⟩
    have hvI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
    have hLocal := c.no_eight_eleven_local_of_positive_successor_retention hAlpha hSpokes hvH hI hI11 (by omega)
    have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
    have hMark := c.no_eight_marked_budget_with_seven_omissions hSpokes hSeven hI (mem_sdiff.mpr ⟨hvH, hvI⟩)
    change effective G I + bareContacts G (I \ H) v + sevenSpokeLoss G H I + ((M \ I).erase v).card ≤ _ at hMark
    have hLoss := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hpS
    change 7 - spokes G H p ≤ sevenSpokeLoss G H I at hLoss
    have hpSpokes := hSpokes p (mem_sdiff.mp hp).1
    have hpNe7 : spokes G H p ≠ 7 := fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, h⟩)
    have hM8 := c.no_eight_seven_class_card_ge_eight hAlpha hSpokes hSeven
    change 8 ≤ M.card at hM8
    have hCut := card_sdiff_add_card_inter M I
    rw [inter_comm M I] at hCut
    have hSub : I ∩ M ⊆ (I ∩ H).erase p := fun z hz => mem_erase.mpr
      ⟨fun h => (mem_sdiff.mp hp).2 (h ▸ (mem_inter.mp hz).2),
        mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).1⟩⟩
    have hCap := card_le_card hSub
    rw [card_erase_of_mem hpS, hI7] at hCap
    have hErase := card_erase_add_one (show v ∈ M \ I from mem_sdiff.mpr ⟨hv, hvI⟩)
    omega
  have hFloor : 63 ≤ effective G K := effective_floor_at_local_ten c.many.fourFree c.many.no14 hK hKLocal hK10
  have hRaw := c.no_eight_raw_with_small_complement_and_grade_seven hSeven hNine hX2
    (mem_inter.mpr ⟨hwK, (mem_inter.mp hwJ).2⟩) hw7
  have hContact : 0 < bareContacts G (K ∩ H) v := card_pos.mpr
    ⟨p, mem_filter.mpr ⟨mem_inter.mpr ⟨hpK, (mem_sdiff.mp hp).1⟩, hvp⟩⟩
  have hCenter := centered_raw_bound hK hvK
  have hSplit := bareContacts_partition (G := G) (I := K) (H := H) v
  omega

open Classical in
theorem Context.no_eight_all_highs_seven_spokes (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hSeven : ∀ x ∈ H, spokes G H x = 7 → bareDegree G x ≤ 8)
    (hEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≤ 3) {p : Fin 67} (hp : p ∈ H) :
    spokes G H p = 7 := by
  by_contra hp7
  let M := sevenHighs G H
  let P := sevenHighsWithHighBareNeighbor G H
  let X := H \ M
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hp, fun h => hp7 (mem_filter.mp h).2⟩
  have hPH : P ⊆ H := (filter_subset _ _).trans (filter_subset _ _)
  have hpP : p ∉ P := fun h => (mem_sdiff.mp hpX).2 (mem_filter.mp h).1
  have hTwo := c.no_eight_nonseven_has_two_seven_neighbors hAlpha hSpokes hSeven hpX
  change 2 ≤ bareContacts G M p at hTwo
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < bareContacts G M p)
  obtain ⟨hvM, hpv⟩ := mem_filter.mp hv
  obtain ⟨hvH, hv7⟩ := mem_filter.mp hvM
  have hvp := reverse_bare hpv
  let C := (lows H).filter (Bare G v)
  let A := insert p C
  let O := univ \ A
  have hC7 : C.card = 7 := hv7
  have hCH (x : Fin 67) (hx : x ∈ C) : x ∉ H := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hpA : p ∈ A := mem_insert_self _ _
  have hCSub : C ⊆ A := subset_insert p C
  have hA8 : A.card = 8 := by
    change (insert p C).card = 8
    rw [card_insert_of_notMem (fun h => hCH p h hp), hC7]
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G v x := (mem_insert.mp hx).elim
    (fun h => h.symm ▸ hvp) (fun h => (mem_filter.mp h).2)
  have hA : G.IsIndepSet A := (bare_row_independent (G := G) v).mono
    (coe_subset.mpr fun x hx => mem_filter.mpr ⟨mem_univ x, hOld x hx⟩)
  have hHigh (x : Fin 67) (hx : x ∈ A) (hxH : x ∈ H) : x = p := (mem_insert.mp hx).resolve_right
    (fun hxC => hCH x hxC hxH)
  have hKeep {D J : Finset (Fin 67)} (hDC : D ⊆ C) (hDJ : D ⊆ J) : D.card ≤ bareContacts G (J \ H) v :=
    card_le_card (show D ⊆ (J \ H).filter (Bare G v) from fun x hx =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hDJ hx, hCH x (hDC hx)⟩, (mem_filter.mp (hDC hx)).2⟩)
  have hErase (a : Fin 67) : 6 ≤ (C.erase a).card := by
    by_cases h : a ∈ C
    · rw [card_erase_of_mem h, hC7]
    · simpa [erase_eq_of_notMem h, hC7] using (show 6 ≤ 7 by decide)
  have hDom (x : Fin 67) (hx : x ∉ A) : ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hMiss
    have hSize : J.card = 9 := by change (insert x A).card = 9; rw [card_insert_of_notMem hx, hA8]
    have hSub : J ∩ H ⊆ {x, p} := by
      intro y hy
      obtain ⟨hyJ, hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyJ with h | h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_singleton.mpr (hHigh y h hyH))
    have hBound := (card_le_card hSub).trans (card_insert_le _ _)
    rw [card_singleton] at hBound
    have hOld := hKeep (D := C) (J := J) Subset.rfl (fun _ h => mem_insert_of_mem (hCSub h))
    exact c.no_eight_no_nine_width_two_retaining_six hAlpha hSpokes hSeven hEleven hvH hJ hSize (by omega) (by omega)
  have hSwapRetain (a x y : Fin 67) :
      6 ≤ bareContacts G ((insert x (insert y (A.erase a))) \ H) v :=
    (hErase a).trans (hKeep (erase_subset _ _) (fun z hz => mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨ne_of_mem_erase hz, hCSub (mem_of_mem_erase hz)⟩))))
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y) (hne : x ≠ y)
      (hCase : a = p ∨ x ∉ H) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := AtMostFiveHigh.swap_two hA ha hx hy hne hMiss
    have hJ9 : J.card = 9 := hSize.trans (by omega)
    have hJWidth : (J ∩ H).card ≤ 2 := by
      rcases hCase with hap | hxH
      · have hSub : J ∩ H ⊆ {x, y} := by
          intro z hz
          obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
          rcases mem_insert.mp hzJ with h | hzJ
          · exact mem_insert.mpr (Or.inl h)
          rcases mem_insert.mp hzJ with h | hzJ
          · exact mem_insert_of_mem (mem_singleton.mpr h)
          exact (ne_of_mem_erase hzJ ((hHigh z (mem_of_mem_erase hzJ) hzH).trans hap.symm)).elim
        calc
          _ ≤ ({x, y} : Finset (Fin 67)).card := card_le_card hSub
          _ ≤ ({y} : Finset (Fin 67)).card + 1 := card_insert_le _ _
          _ = 2 := by simp
      · have hSub : J ∩ H ⊆ {y, p} := by
          intro z hz
          obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
          rcases mem_insert.mp hzJ with h | hzJ
          · exact (hxH (h ▸ hzH)).elim
          rcases mem_insert.mp hzJ with h | hzJ
          · exact mem_insert.mpr (Or.inl h)
          exact mem_insert_of_mem (mem_singleton.mpr (hHigh z (mem_of_mem_erase hzJ) hzH))
        calc
          _ ≤ ({y, p} : Finset (Fin 67)).card := card_le_card hSub
          _ ≤ ({p} : Finset (Fin 67)).card + 1 := card_insert_le _ _
          _ = 2 := by simp
    exact c.no_eight_no_nine_width_two_retaining_six hAlpha hSpokes hSeven hEleven hvH hJ hJ9 hJWidth (hSwapRetain a x y)
  have hMixed (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hxH : x ∉ H) (hne : x ≠ y) : G.Adj x y := hPair a ha x y hx hy hne (Or.inr hxH)
  have hNoTriple (a : Fin 67) (ha : a ∈ A) (T : Finset (Fin 67)) (hT3 : T.card = 3)
      (hPriv : ∀ x ∈ T, OrdinaryPrivateAt G A a x) (hTI : G.IsIndepSet T) : False := by
    let J := A.erase a ∪ T
    have hDis : Disjoint (A.erase a) T := Finset.disjoint_left.mpr fun x hx hxt => (hPriv x hxt).1 (mem_of_mem_erase hx)
    have hJ : G.IsIndepSet J := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hxA | hxT <;> rcases mem_union.mp hy with hyA | hyT
      · exact hA (mem_of_mem_erase hxA) (mem_of_mem_erase hyA) hne
      · exact fun h => (hPriv y hyT).2.2 x (mem_of_mem_erase hxA) (ne_of_mem_erase hxA) h.symm
      · exact (hPriv x hxT).2.2 y (mem_of_mem_erase hyA) (ne_of_mem_erase hyA)
      · exact hTI hxT hyT hne
    have hJ10 : J.card = 10 := by
      change (A.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hA8, hT3]
    have hSub : J ∩ H ⊆ insert p T := by
      intro x hx
      obtain ⟨hxJ, hxH⟩ := mem_inter.mp hx
      exact (mem_union.mp hxJ).elim
        (fun h => mem_insert.mpr (Or.inl (hHigh x (mem_of_mem_erase h) hxH))) mem_insert_of_mem
    have hWidth := (card_le_card hSub).trans (card_insert_le _ _)
    have hRetain : 6 ≤ bareContacts G (J \ H) v := (hErase a).trans (hKeep (erase_subset _ _)
      (fun x hx => mem_union_left _ (mem_erase.mpr ⟨ne_of_mem_erase hx, hCSub (mem_of_mem_erase hx)⟩)))
    exact c.no_eight_no_ten_width_four_retaining_five hAlpha hSpokes hSeven hEleven hvH hJ hJ10 (by omega) (by omega)
  have hPure (x : Fin 67) (hx : x ∈ P) (y : Fin 67) (hxy : G.Adj x y) : Bare G x y := by
    obtain ⟨hxM, hx8⟩ := mem_filter.mp hx
    obtain ⟨hxH, hx7⟩ := mem_filter.mp hxM
    exact c.no_eight_seven_spoke_grade_eight_pure hAlpha hSpokes hSeven hEleven hxH hx8 hx7 hxy
  have hvA : v ∉ A := fun h => G.irrefl (hOld v h).1
  have hCount := dominating_eight_private_holders hA8 hA hvA hDom (fun x hx => (hOld x hx).1)
    (fun x _ => c.degree_le_thirteen x)
  change 20 ≤ (oneContact G A O).card at hCount
  have hWeight := private_nonpure_weight_total c.many.fourFree hPH hPure hMixed hNoTriple
  change 5 * (oneContact G A O).card ≤ 10 * A.card + 3 * (oneContact G A (O ∩ (H \ P))).card at hWeight
  have hOutside : (oneContact G A (O ∩ (H \ P))).card ≤ ((H \ P).erase p).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hxO, hxHP⟩ := mem_inter.mp (mem_filter.mp hx).1
    exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hxO).2 (h.symm ▸ hpA), hxHP⟩
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨hp, hpP⟩), card_sdiff_of_subset hPH, c.twelve] at hOutside
  have hP4 : P.card ≤ 4 := by omega
  obtain ⟨hX2, hNine⟩ := c.no_eight_spoke_mixed_small_grade_caps hAlpha hSpokes hSeven hEleven hP4
  change X.card ≤ 2 at hX2
  have hNewPair (a : Fin 67) (ha : a ∈ A) (hap : a ≠ p) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y) (hne : x ≠ y)
      (hxH : x ∈ H) (hyH : y ∈ H) (hxP : x ∉ P) (hyP : y ∉ P) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := AtMostFiveHigh.swap_two hA ha hx hy hne hMiss
    have hJ9 : J.card = 9 := hSize.trans (by omega)
    have hpJ : p ∈ J := mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hap h.symm, hpA⟩))
    have hJSub : J ∩ H ⊆ {x, y, p} := by
      intro z hz
      obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzJ with h | hzJ
      · exact mem_insert.mpr (Or.inl h)
      rcases mem_insert.mp hzJ with h | hzJ
      · exact mem_insert_of_mem (mem_insert.mpr (Or.inl h))
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (hHigh z (mem_of_mem_erase hzJ) hzH)))
    have hJWidth : (J ∩ H).card ≤ 3 := by
      calc
        _ ≤ ({x, y, p} : Finset (Fin 67)).card := card_le_card hJSub
        _ ≤ ({y, p} : Finset (Fin 67)).card + 1 := card_insert_le _ _
        _ ≤ (({p} : Finset (Fin 67)).card + 1) + 1 := Nat.add_le_add_right (card_insert_le _ _) _
        _ = 3 := by simp
    have hMHit : ∃ w ∈ ({x, y} : Finset (Fin 67)), w ∈ M := by
      by_contra! hNone
      have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH, hNone x (mem_insert_self _ _)⟩
      have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH, hNone y (mem_insert_of_mem (mem_singleton_self _))⟩
      have hxp : x ≠ p := fun h => hx.1 (h.symm ▸ hpA)
      have hyp : y ≠ p := fun h => hy.1 (h.symm ▸ hpA)
      have hSub : ({x, y, p} : Finset (Fin 67)) ⊆ X :=
        insert_subset hxX (insert_subset hyX (singleton_subset_iff.mpr hpX))
      have hBig := card_le_card hSub
      simp [hne, hxp, hyp] at hBig
      omega
    obtain ⟨w, hwPair, hwM⟩ := hMHit
    have hwP : w ∉ P := (mem_insert.mp hwPair).elim (fun h => h.symm ▸ hxP)
      (fun h => (mem_singleton.mp h).symm ▸ hyP)
    have hwH := (mem_filter.mp hwM).1
    have hwJ : w ∈ J := (mem_insert.mp hwPair).elim (fun h => mem_insert.mpr (Or.inl h))
      (fun h => mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp h))))
    have hw7 : bareDegree G w ≤ 7 := by
      have hGrade := hSeven w hwH (mem_filter.mp hwM).2
      have hNot : bareDegree G w ≠ 8 := fun h => hwP (mem_filter.mpr ⟨hwM, h⟩)
      omega
    exact c.no_eight_no_mixed_nine_with_grade_seven hAlpha hSpokes hSeven hEleven hNine hX2 hvM hpX hvp hpJ
      (mem_inter.mpr ⟨hwJ, hwH⟩) hw7 hJ hJ9 hJWidth (hSwapRetain a x y)
  let Q := P.filter (fun x => ¬ G.Adj x p)
  have hQ2 : Q.card ≤ 2 := by
    let E := M.filter (Bare G p)
    have hEP : E ⊆ P := seven_high_bare_neighbors_in_grade_eight hSeven hp
    have hDis : Disjoint Q E := Finset.disjoint_left.mpr fun x hx hxE =>
      (mem_filter.mp hx).2 (mem_filter.mp hxE).2.1.symm
    have hBoth := card_le_card (union_subset (show Q ⊆ P from filter_subset _ _) hEP)
    rw [card_union_of_disjoint hDis] at hBoth
    change 2 ≤ E.card at hTwo
    omega
  have hSlot (a : Fin 67) (ha : a ∈ A) :
      (fiber G A O a).card ≤ 2 + (fiber G A (O ∩ Q) a).card := by
    let F := fiber G A O a
    have hPriv (x : Fin 67) (hx : x ∈ F) : OrdinaryPrivateAt G A a x :=
      fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
    change F.card ≤ 2 + _
    by_cases hap : a = p
    · have hClique : G.IsClique (F : Set (Fin 67)) := fun x hx y hy hne =>
        hPair a ha x y (hPriv x hx) (hPriv y hy) hne (Or.inl hap)
      have hF2 := AtMostFiveHigh.fiber_card_le_two c.many.fourFree hClique
      change F.card ≤ 2 at hF2
      omega
    by_cases hPureHit : (F ∩ P).Nonempty
    · have hF3 := (private_fiber_pure_and_nonpure_bounds c.many.fourFree hPH hPure hMixed hNoTriple ha).2 hPureHit
      change F.card ≤ 3 at hF3
      obtain ⟨x, hx⟩ := hPureHit
      obtain ⟨hxF, hxP⟩ := mem_inter.mp hx
      have hxQ : x ∈ Q := mem_filter.mpr ⟨hxP, (hPriv x hxF).2.2 p hpA (fun h => hap h.symm)⟩
      have hPos : 0 < (fiber G A (O ∩ Q) a).card := card_pos.mpr ⟨x, mem_filter.mpr
        ⟨mem_inter.mpr ⟨(mem_filter.mp hxF).1, hxQ⟩, (mem_filter.mp hxF).2⟩⟩
      omega
    · have hClique : G.IsClique (F : Set (Fin 67)) := by
        intro x hx y hy hne
        by_cases hxH : x ∈ H
        · by_cases hyH : y ∈ H
          · exact hNewPair a ha hap x y (hPriv x hx) (hPriv y hy) hne hxH hyH
              (fun h => hPureHit ⟨x, mem_inter.mpr ⟨hx, h⟩⟩) (fun h => hPureHit ⟨y, mem_inter.mpr ⟨hy, h⟩⟩)
          · exact (hMixed a ha y x (hPriv y hy) (hPriv x hx) hyH hne.symm).symm
        · exact hMixed a ha x y (hPriv x hx) (hPriv y hy) hxH hne
      have hF2 := AtMostFiveHigh.fiber_card_le_two c.many.fourFree hClique
      change F.card ≤ 2 at hF2
      omega
  have hTotal := sum_le_sum hSlot
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_fiber_sizes, sum_fiber_sizes] at hTotal
  have hCap : (oneContact G A (O ∩ Q)).card ≤ Q.card :=
    card_le_card ((filter_subset _ _).trans inter_subset_right)
  omega

#print axioms Context.no_eight_all_highs_seven_spokes

end Erdos151.Order67.TwelveHighUpper
