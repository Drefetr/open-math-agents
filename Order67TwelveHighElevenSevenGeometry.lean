import Order67TwelveHighElevenSevenGradeTenFive
import Order67TenHighGradeSixRetainedEight
import Order67TwelveHighUpperIsolation

/-! Local restrictions around a twelve-high seven-spoke center at independence eleven. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two four_clique_absurd
  enlargesIn induced_local_of_no_enlargement swap_one fiber_card_le_two
  induced_incidence_bound ordinaryContacts)
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  step_high_bound center_omitted_of_positive_low_bare_contacts retained_center_contact)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

structure SevenContext (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) extends Context G H where
  spokesCap : ∀ w ∈ H, spokes G H w ≤ 7
  highGrade : ∀ w ∈ H, bareDegree G w ≤ 10
  sevenGrade : ∀ w ∈ H, spokes G H w = 7 → bareDegree G w ≤ 8
  tenSpokes : ∀ w ∈ H, bareDegree G w = 10 → spokes G H w ≤ 4

def Context.seven_context (c : Context G H) (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7)
    {v : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7) : SevenContext G H := by
  let limits := c.seven_initial_grade_caps hSpokes
  have hTen (w : Fin 67) (hw : w ∈ H) (hb : bareDegree G w = 10) : spokes G H w ≤ 5 :=
    c.seven_ten_spokes_le_five hSpokes hw hb
  have hTop (w : Fin 67) (hw : w ∈ H) : bareDegree G w ≤ 10 :=
    c.seven_bare_grade_le_ten hSpokes limits.2 hTen limits.1 hw
  exact ⟨c, hSpokes, hTop, limits.2, fun _ hw hb =>
    c.seven_bare_grade_ten_spokes_le_four hSpokes hTop limits.2 hTen hv hv7 hw hb⟩

theorem SevenContext.raw_term (c : SevenContext G H) {w : Fin 67} (hw : w ∈ H) :
    bareDegree G w ≤ 8 + (7 - spokes G H w) :=
  c.toContext.seven_grade_add_spokes c.spokesCap c.sevenGrade
    (fun w hw hb => (c.tenSpokes w hw hb).trans (by decide))
    (fun w hw hb => by have := c.highGrade w hw; omega) hw

open Classical in
theorem SevenContext.raw_bound (c : SevenContext G H) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 3 * (I ∩ H).card + sevenSpokeLoss G H I := by
  simpa using c.toContext.seven_raw_sum_add_loss c.spokesCap I (fun _ => 0)
    (fun w hw => by simpa using c.raw_term (mem_inter.mp hw).2)

open Classical in
theorem SevenContext.raw_ten_bound (c : SevenContext G H) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 5 * (I ∩ H).card := by
  have hRaw := independent_bare_sum_high_low_cap (I := I) c.lowGrade
    (fun w hw => c.highGrade w (mem_inter.mp hw).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem SevenContext.unmarked_budget (c : SevenContext G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) : effective G I + sevenSpokeLoss G H I ≤ 5 * I.card + 24 := by
  have hMany := (c.toContext.seven_upper c.spokesCap).many.unmarked_budget hI
  have hDef : spokeDeficit G H I = sevenSpokeLoss G H I + (I ∩ H).card := by
    calc
      _ = ∑ v ∈ I ∩ H, ((7 - spokes G H v) + 1) := sum_congr rfl (fun v hv => by
        have := c.spokesCap v (mem_inter.mp hv).2
        omega)
      _ = _ := by simp [sevenSpokeLoss, sum_add_distrib]
  rw [c.twelve, hDef] at hMany
  omega

open Classical in
theorem SevenContext.eleven_retained_budget (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hKeep : 0 < bareContacts G (I \ H) v) :
    74 + bareContacts G (I \ H) v + sevenSpokeLoss G H I ≤ 79 ∧
      74 + (bareContacts G I v - 2) ≤ 55 + 3 * (I ∩ H).card + sevenSpokeLoss G H I := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hvI := center_omitted_of_positive_low_bare_contacts hI hKeep
  have hMark := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hI
    (mem_sdiff.mpr ⟨hv, hvI⟩)
  have hRaw := c.raw_bound I
  have hExcess := centered_excess hI hvI
  omega

open Classical in
theorem SevenContext.no_eleven_retaining_five (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hKeep : 5 ≤ bareContacts G (I \ H) v) : False := by
  have hLow : bareContacts G (I \ H) v ≤ (I \ H).card := card_filter_le _ _
  have hPart := card_sdiff_add_card_inter I H
  obtain ⟨hMarked, hRaw⟩ := c.eleven_retained_budget hv hI hI11 (by omega)
  omega

open Classical in
theorem SevenContext.no_ten_retaining_six (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hKeep : 6 ≤ bareContacts G (I \ H) v) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by have := hStep.size; omega
    have hKeepJ := low_bare_contacts_after_enlargement (H := H) v hStep
    exact c.no_eleven_retaining_five hv hJ hJ11 (by omega)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hvI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hMark := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hI
    (mem_sdiff.mpr ⟨hv, hvI⟩)
  have hLow : bareContacts G (I \ H) v ≤ (I \ H).card := card_filter_le _ _
  have hTotal : bareContacts G (I \ H) v ≤ bareContacts G I v :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hPart := card_sdiff_add_card_inter I H
  have hExcess := centered_excess hI hvI
  have hRaw := c.raw_bound I
  have hWidth : (I ∩ H).card = 4 := by omega
  have hLoss : sevenSpokeLoss G H I = 5 := by omega
  have hDeficit (w : Fin 67) (hw : w ∈ I ∩ H) : 7 - spokes G H w ≤ 1 := by
    by_contra! hBig
    have hwH := (mem_inter.mp hw).2
    have hTop := c.highGrade w hwH
    have hStrictW : bareDegree G w + 1 ≤ 8 + (7 - spokes G H w) := by
      by_cases h10 : bareDegree G w = 10
      · have := c.tenSpokes w hwH h10
        omega
      · omega
    have hEach (x : Fin 67) (hx : x ∈ I ∩ H) :
        bareDegree G x + (if x = w then 1 else 0) ≤ 8 + (7 - spokes G H x) := by
      by_cases he : x = w
      · subst x
        simpa using hStrictW
      · simpa [he] using c.raw_term (mem_inter.mp hx).2
    have hStrict := c.toContext.seven_raw_sum_add_loss c.spokesCap I (fun x => if x = w then 1 else 0) hEach
    simp only [sum_ite_eq', hw, if_true] at hStrict
    omega
  have hSum := sum_le_sum hDeficit
  change sevenSpokeLoss G H I ≤ ∑ w ∈ I ∩ H, (1 : Nat) at hSum
  simp [hWidth] at hSum
  omega

open Classical in
theorem SevenContext.no_nine_retaining_seven (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hKeep : 7 ≤ bareContacts G (I \ H) v) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ10 : J.card = 10 := by have := hStep.size; omega
    have hKeepJ := low_bare_contacts_after_enlargement (H := H) v hStep
    exact c.no_ten_retaining_six hv hJ hJ10 (by omega)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hvI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLow : bareContacts G (I \ H) v ≤ (I \ H).card := card_filter_le _ _
  have hTotal : bareContacts G (I \ H) v ≤ bareContacts G I v :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hPart := card_sdiff_add_card_inter I H
  have hExcess := centered_excess hI hvI
  have hRaw := c.raw_ten_bound I
  omega

open Classical in
theorem SevenContext.grade_nine_six_pure (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6) :
    ∀ x, G.Adj v x → Bare G v x := by
  intro x hx
  by_contra hNot
  let A := bareRow G v
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hA9 : A.card = 9 := hv9
  have hxA : x ∉ A := fun h => hNot (mem_filter.mp h).2
  let I := insert x A
  have hI : G.IsIndepSet I := indep_insert_of_misses hA (fun w hw h =>
    (mem_filter.mp hw).2.2 ⟨x, hx.symm, h⟩)
  have hI10 : I.card = 10 := by rw [show I = insert x A from rfl, card_insert_of_notMem hxA, hA9]
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := v)
  change spokes G H v ≤ bareContacts G (A \ H) v at hKeep
  have hBound : bareContacts G (A \ H) v ≤ bareContacts G (I \ H) v :=
    card_le_card (filter_subset_filter _ (sdiff_subset_sdiff_left _ (subset_insert x A)))
  exact c.no_ten_retaining_six hv hI hI10 (by omega)

open Classical in
theorem SevenContext.grade_eight_seven_pure (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) :
    ∀ x, G.Adj v x → Bare G v x := by
  intro x hx
  by_contra hNot
  let A := bareRow G v
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hA8 : A.card = 8 := hv8
  have hxA : x ∉ A := fun h => hNot (mem_filter.mp h).2
  let I := insert x A
  have hI : G.IsIndepSet I := indep_insert_of_misses hA (fun w hw h =>
    (mem_filter.mp hw).2.2 ⟨x, hx.symm, h⟩)
  have hI9 : I.card = 9 := by rw [show I = insert x A from rfl, card_insert_of_notMem hxA, hA8]
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := v)
  change spokes G H v ≤ bareContacts G (A \ H) v at hKeep
  have hBound : bareContacts G (A \ H) v ≤ bareContacts G (I \ H) v :=
    card_le_card (filter_subset_filter _ (sdiff_subset_sdiff_left _ (subset_insert x A)))
  exact c.no_nine_retaining_seven hv hI hI9 (by omega)

open Classical in
theorem SevenContext.no_nine_width_one_retaining_five (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 1) (hKeep : 5 ≤ bareContacts G (I \ H) v) : False := by
  by_cases hLocal : OrdinaryLocal G I
  · have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    have hvI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
    have hCenter := centered_excess hI hvI
    have hRaw := c.raw_ten_bound I
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hLocal
  have hJ10 : J.card = 10 := by have := hStep.size; omega
  have hWidthJ := step_high_bound (H := H) hStep
  have hKeepJ := low_bare_contacts_after_enlargement (H := H) v hStep
  have hJLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨K, hK, hMore⟩ := exists_ordinary_enlargement_step hJ hNot
    have hK11 : K.card = 11 := by have := hMore.size; omega
    have hWidthK := step_high_bound (H := H) hMore
    have hKeepK := low_bare_contacts_after_enlargement (H := H) v hMore
    obtain ⟨hMark, hRaw⟩ := c.eleven_retained_budget hv hK hK11 (by omega)
    omega
  have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hJLocal hJ10
  have hvJ := center_omitted_of_positive_low_bare_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hMark := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hJ
    (mem_sdiff.mpr ⟨hv, hvJ⟩)
  have hTotal : bareContacts G (J \ H) v ≤ bareContacts G J v :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hExcess := centered_excess hJ hvJ
  have hRaw := c.raw_ten_bound J
  have hWidth3 : (J ∩ H).card = 3 := by omega
  have hGrade10 (w : Fin 67) (hw : w ∈ J ∩ H) : bareDegree G w = 10 := by
    have hTop := c.highGrade w (mem_inter.mp hw).2
    by_contra hNot
    have hCap (x : Fin 67) (hx : x ∈ J ∩ H) := c.highGrade x (mem_inter.mp hx).2
    have hSum : (∑ x ∈ J ∩ H, bareDegree G x) < 30 := by
      simpa [hWidth3] using sum_lt_sum (s := J ∩ H) hCap ⟨w, hw, by omega⟩
    have hRawBound := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound J
    have hPart := card_sdiff_add_card_inter J H
    omega
  have hDef (w : Fin 67) (hw : w ∈ J ∩ H) : 3 ≤ 7 - spokes G H w := by
    have := c.tenSpokes w (mem_inter.mp hw).2 (hGrade10 w hw)
    omega
  have hSum := sum_le_sum hDef
  change (∑ _w ∈ J ∩ H, (3 : Nat)) ≤ sevenSpokeLoss G H J at hSum
  simp [hWidth3] at hSum
  omega

open Classical in
theorem SevenContext.no_low_nine (c : SevenContext G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hIL : I ⊆ lows H) : False := by
  have hIHigh : (I ∩ H).card = 0 := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
    exact disjoint_left.mpr (fun w hw hwH => (mem_sdiff.mp (hIL hw)).2 hwH)
  obtain ⟨J, n, hJ, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hSize := (enlargement_chain_bounds hChain).1
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hMax := hJ.card_le_indepNum.trans_eq c.eleven
  have hRaw := c.raw_bound J
  have hRough := c.raw_ten_bound J
  have hE := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ w ∈ J, bareDegree G w) = effective G J + _ at hE
  have hBudget := c.unmarked_budget hJ
  have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hCases with h | h | h
  · have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLocal h
    omega
  · have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal h
    omega
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal h
    omega

open Classical in
private theorem low_contacts_of_drop_one {v : Fin 67} {I J : Finset (Fin 67)}
    (hLost : (I \ J).card ≤ 1) :
    bareContacts G (I \ H) v - 1 ≤ bareContacts G (J \ H) v := by
  let C := (I \ H).filter (Bare G v)
  have hSub : C \ J ⊆ I \ J := sdiff_subset_sdiff_left _ ((filter_subset _ _).trans sdiff_subset)
  have hC := (card_le_card hSub).trans hLost
  have hPart := card_sdiff_add_card_inter C J
  have hCJ : C ∩ J ⊆ (J \ H).filter (Bare G v) := by
    intro w hw
    obtain ⟨hwC, hwJ⟩ := mem_inter.mp hw
    obtain ⟨hwL, he⟩ := mem_filter.mp hwC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwJ, (mem_sdiff.mp hwL).2⟩, he⟩
  have hKeep := card_le_card hCJ
  change (C ∩ J).card ≤ bareContacts G (J \ H) v at hKeep
  change C.card - 1 ≤ bareContacts G (J \ H) v
  omega

open Classical in
theorem SevenContext.low_eight_meets_every_high (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI8 : I.card = 8)
    (hIL : I ⊆ lows H) (hKeep : 5 ≤ bareContacts G (I \ H) v)
    {w : Fin 67} (hw : w ∈ H) : ∃ a ∈ I, G.Adj w a := by
  by_contra! hMiss
  let J := insert w I
  have hwI : w ∉ I := fun h => (mem_sdiff.mp (hIL h)).2 hw
  have hJ : G.IsIndepSet J := indep_insert_of_misses hI hMiss
  have hJ9 : J.card = 9 := by rw [show J = insert w I from rfl, card_insert_of_notMem hwI, hI8]
  have hH : J ∩ H ⊆ {w} := by
    intro x hx
    obtain ⟨hxJ, hxH⟩ := mem_inter.mp hx
    exact (mem_insert.mp hxJ).elim mem_singleton.mpr (fun hy => ((mem_sdiff.mp (hIL hy)).2 hxH).elim)
  have hWidth : (J ∩ H).card ≤ 1 := by simpa using card_le_card hH
  have hSub : (I \ H).filter (Bare G v) ⊆ (J \ H).filter (Bare G v) :=
    filter_subset_filter _ (sdiff_subset_sdiff_left _ (subset_insert w I))
  exact c.no_nine_width_one_retaining_five hv hJ hJ9 hWidth (hKeep.trans (card_le_card hSub))

open Classical in
theorem SevenContext.seven_spoke_low_eight (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) (hv7 : spokes G H v = 7) :
    ∃ I ⊆ lows H, G.IsIndepSet I ∧ I.card = 8 ∧ 6 ≤ bareContacts G (I \ H) v := by
  by_contra hNone
  let L := lows H
  let C := L.filter (Bare G v)
  have hC : G.IsIndepSet C := bareNeighbors_independent G L v
  have hCL : C ⊆ L := filter_subset _ _
  have hC7 : C.card = 7 := hv7
  have hOld (w : Fin 67) (hw : w ∈ C) : Bare G v w := (mem_filter.mp hw).2
  have hNo : ¬ enlargesIn G C L := by
    rintro ⟨I, hIL, hI, hSize, hLost⟩
    have hRetain := low_contacts_of_drop_one (G := G) (H := H) (v := v) hLost
    have hEq : (C \ H).filter (Bare G v) = C := by
      ext x
      constructor
      · exact fun h => (mem_sdiff.mp (mem_filter.mp h).1).1
      · exact fun h => mem_filter.mpr ⟨mem_sdiff.mpr ⟨h, (mem_sdiff.mp (hCL h)).2⟩, hOld x h⟩
    change ((C \ H).filter (Bare G v)).card - 1 ≤ bareContacts G (I \ H) v at hRetain
    rw [hEq, hC7] at hRetain
    exact hNone ⟨I, hIL, hI, by omega, by omega⟩
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hC hCL hNo
  have hInc := induced_incidence_bound hC hCL hDom
  have hL55 : L.card = 55 := by simp [L, lows, card_sdiff, c.twelve]
  have hPriv : (oneContact G C (L \ C)).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hC7] using sum_le_sum (s := C) (fun a ha => fiber_card_le_two c.fourFree (hFib a ha))
  have hSplit : (∑ a ∈ C, ordinaryContacts G L a) + (∑ a ∈ C, ordinaryContacts G H a) =
      ∑ a ∈ C, G.degree a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun a _ => ordinary_degree_high_low_partition G H a)
  have hDCap : (∑ a ∈ C, G.degree a) ≤ 91 := by
    simpa [hC7] using sum_le_sum (s := C) (fun a _ => (c.toContext.seven_upper c.spokesCap).degree_le_thirteen a)
  let R := H.erase v
  let M := R.filter fun w => 0 < ordinaryContacts G C w
  let W := R \ M
  have hRoot : ordinaryContacts G C v = 7 := by
    change (C.filter (G.Adj v)).card = 7
    rw [filter_eq_self.mpr (fun w (hw : w ∈ C) => (hOld w hw).1), hC7]
  have hCross : (∑ w ∈ R, ordinaryContacts G C w) + 7 = ∑ a ∈ C, ordinaryContacts G H a := by
    rw [sum_ordinary_contacts_comm C H, ← hRoot]
    exact sum_erase_add H (ordinaryContacts G C) hv
  have hHit : M.card ≤ ∑ w ∈ R, ordinaryContacts G C w := by
    have hOne (w : Fin 67) (hw : w ∈ M) : 1 ≤ ordinaryContacts G C w := (mem_filter.mp hw).2
    have hCount : M.card ≤ ∑ w ∈ M, ordinaryContacts G C w := by simpa using sum_le_sum hOne
    exact hCount.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have hPart : W.card + M.card = R.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hR : R.card = 11 := by rw [show R = H.erase v from rfl, card_erase_of_mem hv, c.twelve]
  have hW9 : 9 ≤ W.card := by omega
  have hTriple : ∃ T ⊆ W, G.IsIndepSet T ∧ T.card = 3 := by
    by_contra hAbsent
    have hTri : (Gᶜ).CliqueFreeOn (W : Set (Fin 67)) 3 := by
      intro T hSub hCl
      exact hAbsent ⟨T, coe_subset.mp hSub, by simpa only [isClique_compl] using hCl.1, hCl.2⟩
    have hBound := card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine
      (by simpa using c.fourFree) hTri
    omega
  obtain ⟨T, hTW, hT, hT3⟩ := hTriple
  have hTH : T ⊆ H := hTW.trans (sdiff_subset.trans (erase_subset _ _))
  have hBetween (a : Fin 67) (ha : a ∈ C) (w : Fin 67) (hw : w ∈ T) : ¬ G.Adj a w := by
    intro hAdj
    have hwW := hTW hw
    exact (mem_sdiff.mp hwW).2 (mem_filter.mpr ⟨(mem_sdiff.mp hwW).1,
      card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hAdj.symm⟩⟩⟩)
  let I := C ∪ T
  have hI : G.IsIndepSet I := by
    intro a ha b hb hne he
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hC ha hb hne he
    · exact hBetween a ha b hb he
    · exact hBetween b hb a ha he.symm
    · exact hT ha hb hne he
  have hDis : Disjoint C T := disjoint_left.mpr (fun a ha haT => (mem_sdiff.mp (hCL ha)).2 (hTH haT))
  have hI10 : I.card = 10 := by
    change (C ∪ T).card = 10
    rw [card_union_of_disjoint hDis, hC7, hT3]
  have hKeep : C ⊆ (I \ H).filter (Bare G v) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left T ha, (mem_sdiff.mp (hCL ha)).2⟩, hOld a ha⟩
  have hCount := card_le_card hKeep
  change C.card ≤ bareContacts G (I \ H) v at hCount
  exact c.no_ten_retaining_six hv hI hI10 (by omega)

open Classical in
theorem SevenContext.nine_from_low_eight_private_pair (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI8 : I.card = 8)
    (hIL : I ⊆ lows H) (hKeep : 6 ≤ bareContacts G (I \ H) v) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 9 ∧ (J ∩ H).card ≤ 2 ∧ 5 ≤ bareContacts G (J \ H) v := by
  have hDom (x : Fin 67) (hx : x ∉ I) : ∃ a ∈ I, G.Adj x a := by
    by_cases hxH : x ∈ H
    · exact c.low_eight_meets_every_high hv hI hI8 hIL (by omega) hxH
    · by_contra! hMiss
      let J := insert x I
      have hJ := indep_insert_of_misses hI hMiss
      have hJ9 : J.card = 9 := by rw [show J = insert x I from rfl, card_insert_of_notMem hx, hI8]
      exact c.no_low_nine hJ hJ9 (insert_subset (mem_sdiff.mpr ⟨mem_univ _, hxH⟩) hIL)
  have hMixed (a : Fin 67) (ha : a ∈ I) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G I a x) (hy : OrdinaryPrivateAt G I a y)
      (hxH : x ∈ H) (hyH : y ∉ H) : G.Adj x y := by
    by_contra he
    let J := insert y (I.erase a)
    obtain ⟨hJ, hSize⟩ := swap_one hI ha hy
    have hJ8 : J.card = 8 := hSize.trans hI8
    have hJL : J ⊆ lows H := insert_subset (mem_sdiff.mpr ⟨mem_univ _, hyH⟩)
      ((erase_subset _ _).trans hIL)
    have hLost : I \ J ⊆ {a} := by
      intro w hw
      obtain ⟨hwI, hwJ⟩ := mem_sdiff.mp hw
      apply mem_singleton.mpr
      by_contra hNe
      exact hwJ (mem_insert_of_mem (mem_erase.mpr ⟨hNe, hwI⟩))
    have hKeepJ := low_contacts_of_drop_one (G := G) (H := H) (v := v) (show (I \ J).card ≤ 1 by
      simpa using card_le_card hLost)
    have hKeepJ5 : 5 ≤ bareContacts G (J \ H) v := by omega
    obtain ⟨w, hwJ, hEdge⟩ := c.low_eight_meets_every_high hv hJ hJ8 hJL hKeepJ5 hxH
    rcases mem_insert.mp hwJ with rfl | hwJ
    · exact he hEdge
    · exact hx.2.2 w (mem_of_mem_erase hwJ) (ne_of_mem_erase hwJ) hEdge
  have hPair : ∃ a ∈ I, ∃ x ∈ H, ∃ y ∈ H,
      OrdinaryPrivateAt G I a x ∧ OrdinaryPrivateAt G I a y ∧ x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hAbsent
    let O := univ \ I
    have hFiber (a : Fin 67) (ha : a ∈ I) : G.IsClique (fiber G I O a : Set (Fin 67)) := by
      intro x hx y hy hNe
      have hxP := fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hyP := fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2
      by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
      · by_contra he
        exact hAbsent ⟨a, ha, x, hxH, y, hyH, hxP, hyP, hNe, he⟩
      · exact hMixed a ha x y hxP hyP hxH hyH
      · exact (hMixed a ha y x hyP hxP hyH hxH).symm
      · by_contra he
        obtain ⟨hJ, hSize⟩ := swap_two hI ha hxP hyP hNe he
        have hJL : insert x (insert y (I.erase a)) ⊆ lows H :=
          insert_subset (mem_sdiff.mpr ⟨mem_univ _, hxH⟩)
            (insert_subset (mem_sdiff.mpr ⟨mem_univ _, hyH⟩) ((erase_subset _ _).trans hIL))
        exact c.no_low_nine hJ (by omega) hJL
    have hPrivate : (oneContact G I O).card ≤ 16 := by
      rw [← sum_fiber_sizes]
      simpa [hI8] using sum_le_sum (s := I) (fun a ha => fiber_card_le_two c.fourFree (hFiber a ha))
    have hDegree : (∑ a ∈ I, G.degree a) ≤ 104 := by
      simpa [hI8] using sum_le_sum (s := I) (fun a _ => (c.toContext.seven_upper c.spokesCap).degree_le_thirteen a)
    have hInc := ordinary_private_card_add_degree_sum hI hDom
    change (∑ a ∈ I, G.degree a) + (oneContact G I O).card =
      2 * (67 - I.card) + ∑ w ∈ O, ((I.filter (G.Adj w)).card - 2) at hInc
    have hvI : v ∉ I := fun h => (mem_sdiff.mp (hIL h)).2 hv
    have hCenter := single_le_sum (s := O) (f := fun w => (I.filter (G.Adj w)).card - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ v, hvI⟩)
    have hSub : (I \ H).filter (Bare G v) ⊆ I.filter (G.Adj v) := fun x hx =>
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2.1⟩
    have hContacts := card_le_card hSub
    change bareContacts G (I \ H) v ≤ (I.filter (G.Adj v)).card at hContacts
    omega
  obtain ⟨a, ha, x, hxH, y, hyH, hxP, hyP, hNe, he⟩ := hPair
  let J := insert x (insert y (I.erase a))
  obtain ⟨hJ, hSize⟩ := swap_two hI ha hxP hyP hNe he
  have hJ9 : J.card = 9 := by change J.card = I.card + 1 at hSize; omega
  have hWidth : (J ∩ H).card ≤ 2 := by
    apply (card_le_card (t := {x, y}) ?_).trans card_le_two
    intro w hw
    obtain ⟨hwJ, hwH⟩ := mem_inter.mp hw
    rcases mem_insert.mp hwJ with rfl | hwJ
    · exact mem_insert_self _ _
    rcases mem_insert.mp hwJ with rfl | hwJ
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exact ((mem_sdiff.mp (hIL (mem_of_mem_erase hwJ))).2 hwH).elim
  have hLost : I \ J ⊆ {a} := by
    intro w hw
    obtain ⟨hwI, hwJ⟩ := mem_sdiff.mp hw
    apply mem_singleton.mpr
    by_contra hNeA
    exact hwJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hNeA, hwI⟩)))
  have hKeepJ := low_contacts_of_drop_one (G := G) (H := H) (v := v) (show (I \ J).card ≤ 1 by
    simpa using card_le_card hLost)
  exact ⟨J, hJ, hJ9, hWidth, by omega⟩

#print axioms SevenContext.no_ten_retaining_six
#print axioms SevenContext.no_nine_width_one_retaining_five
#print axioms SevenContext.seven_spoke_low_eight
#print axioms SevenContext.nine_from_low_eight_private_pair

end Erdos151.Order67.TwelveHighEleven
