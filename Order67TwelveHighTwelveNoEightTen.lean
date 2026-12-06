import Order67TwelveHighTwelveNoEightEleven

/-! A bare-degree-ten high has at most three low spokes when the eight-spoke class is empty. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective retained_center_contact)
open ManyHigh (bareRow markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.no_eight_marked_budget_with_seven_omissions (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + sevenSpokeLoss G H I +
      (((H.filter (fun v => spokes G H v = 7)) \ I).erase u).card ≤ 5 * I.card + 24 := by
  let M := H.filter fun v => spokes G H v = 7
  let U := (H \ I).erase u
  let W := (M \ I).erase u
  have hW : W ⊆ U := by
    intro v hv
    obtain ⟨hne, hv⟩ := mem_erase.mp hv
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩⟩
  have hEach (v : Fin 67) (hv : v ∈ W) : 1 ≤ 2 - bareContacts G (I ∩ H) v := by
    obtain ⟨hvH, hv7⟩ := mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase hv)).1
    have hGrade := hSeven v hvH hv7
    have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
    have hCap : bareContacts G (I ∩ H) v ≤ bareContacts G H v :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hShort := hSum.trans (sum_le_sum_of_subset_of_nonneg hW (fun _ _ _ => Nat.zero_le _))
  change W.card ≤ markedShortage G H I u at hShort
  have hA : eightSpokeHighs G H = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
    obtain ⟨hvH, h8⟩ := mem_filter.mp hv
    have := hSpokes v hvH
    omega
  have hMarked := c.refined_marked_budget_with_shortage hI hu
  simp only [hA, inter_empty, card_empty, add_zero] at hMarked
  change effective G I + bareContacts G (I \ H) u + sevenSpokeLoss G H I + markedShortage G H I u +
    bareRemainingExcess G H I u ≤ 5 * I.card + 24 at hMarked
  change effective G I + bareContacts G (I \ H) u + sevenSpokeLoss G H I + W.card ≤ 5 * I.card + 24
  omega

open Classical in
theorem no_eight_seven_support_partition (I : Finset (Fin 67)) :
    (I ∩ (H.filter fun v => spokes G H v = 7)).card +
      ((I ∩ H) \ (H.filter fun v => spokes G H v = 7)).card = (I ∩ H).card := by
  let M := H.filter fun v => spokes G H v = 7
  have hSub : I ∩ M ⊆ I ∩ H := inter_subset_inter Subset.rfl (filter_subset _ _)
  have hEq : (I ∩ H) \ (I ∩ M) = (I ∩ H) \ M := by
    ext v
    simp only [mem_sdiff, mem_inter]
    tauto
  have hCard := card_sdiff_add_card_eq_card hSub
  rw [hEq, add_comm] at hCard
  exact hCard

open Classical in
private theorem Context.no_eight_local_ten_bare_row_of_four_spokes (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    (hM8 : 8 ≤ (H.filter fun v => spokes G H v = 7).card)
    {p : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10) (hpSpoke : 4 ≤ spokes G H p) :
    OrdinaryLocal G (bareRow G p) := by
  let M := H.filter fun v => spokes G H v = 7
  let B := bareRow G p
  change OrdinaryLocal G B
  have hpM : p ∉ M := fun h => by have := hSeven p hp (mem_filter.mp h).2; omega
  have hB : G.IsIndepSet B := bare_row_independent p
  have hB10 : B.card = 10 := hp10
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G p v := (mem_filter.mp hv).2
  by_contra hNo
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNo
  have hSize := hStep.size
  have hI11 : I.card = 11 := by omega
  have hL := low_contacts_drop_at_most_one (H := H) p hStep
  have hSpoke := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (B \ H) p at hSpoke
  have hpI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) p)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNextNo
    obtain ⟨J, hJ, hNext⟩ := exists_ordinary_enlargement_step hI hNextNo
    have hJSize := hNext.size
    have hJKeep := low_contacts_drop_at_most_one (H := H) p hNext
    have hpJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) p)
    have hNone := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hJ (by omega)).2 p
      (mem_sdiff.mpr ⟨hp, hpJ⟩)
    omega
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
  have hBudget := c.no_eight_marked_budget_with_seven_omissions hSpokes hSeven hI (mem_sdiff.mpr ⟨hp, hpI⟩)
  rw [erase_eq_of_notMem (show p ∉ M \ I from fun h => hpM (mem_sdiff.mp h).1)] at hBudget
  have hRaw := c.no_eight_raw_seven_deficit hAlpha hSpokes hSeven hEleven I
  have hCenter := centered_raw_bound hI hpI
  have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
  have hAll := (retained_center_contact hOld hI hChain (by omega)).2
  have hCut := card_sdiff_add_card_inter I H
  have hKeepCap : bareContacts G (I \ H) p ≤ (I \ H).card := card_filter_le _ _
  have hTight : (M \ I).card = 0 ∧ (I ∩ H).card = 8 ∧ sevenSpokeLoss G H I = 2 := by omega
  have hMI := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hTight.1)
  have hMH : M ⊆ H := filter_subset _ _
  have hMSub : M ⊆ I ∩ H := fun v hv => mem_inter.mpr ⟨hMI hv, hMH hv⟩
  change 8 ≤ M.card at hM8
  have hEq := eq_of_subset_of_card_le hMSub (by omega)
  have hZero : sevenSpokeLoss G H I = 0 := by
    unfold sevenSpokeLoss
    rw [← hEq]
    exact sum_eq_zero fun v hv => by rw [(mem_filter.mp hv).2]; decide
  omega

open Classical in
private theorem Context.no_eight_bare_ten_ledger (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    (hM8 : 8 ≤ (H.filter fun v => spokes G H v = 7).card)
    {p : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10) (hpSpoke : 4 ≤ spokes G H p) :
    let B := bareRow G p
    let M := H.filter fun v => spokes G H v = 7
    71 ≤ (∑ v ∈ B, bareDegree G v) ∧
      sevenSpokeLoss G H B + ((B ∩ H) \ M).card + 2 * spokes G H p ≤ 13 := by
  let B := bareRow G p
  let M := H.filter fun v => spokes G H v = 7
  change 8 ≤ M.card at hM8
  have hB : G.IsIndepSet B := bare_row_independent p
  have hB10 : B.card = 10 := hp10
  have hpB : p ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hpM : p ∉ M := fun h => by have := hSeven p hp (mem_filter.mp h).2; omega
  have hLocal := c.no_eight_local_ten_bare_row_of_four_spokes hAlpha hSpokes hSeven hEleven hM8 hp hp10 hpSpoke
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.many.fourFree c.many.no14 hB hLocal hB10
  have hCenter := centered_raw_bound hB hpB
  have hAll : bareContacts G B p = 10 := by
    change (B.filter (Bare G p)).card = 10
    have hOld (v : Fin 67) (hv : v ∈ B) : Bare G p v := (mem_filter.mp hv).2
    rw [filter_eq_self.mpr hOld, hB10]
  have hRow := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
  change (B ∩ H).card + spokes G H p = bareDegree G p at hRow
  have hBudget := c.no_eight_marked_budget_with_seven_omissions hSpokes hSeven hB (mem_sdiff.mpr ⟨hp, hpB⟩)
  rw [erase_eq_of_notMem (show p ∉ M \ B from fun h => hpM (mem_sdiff.mp h).1)] at hBudget
  have hMPart := card_sdiff_add_card_inter M B
  rw [inter_comm M B] at hMPart
  have hPartition := no_eight_seven_support_partition (G := G) (H := H) B
  change (B ∩ M).card + ((B ∩ H) \ M).card = (B ∩ H).card at hPartition
  have hRet := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (B \ H) p at hRet
  change 71 ≤ (∑ v ∈ B, bareDegree G v) ∧
    sevenSpokeLoss G H B + ((B ∩ H) \ M).card + 2 * spokes G H p ≤ 13
  omega

open Classical in
theorem Context.no_eight_seven_class_card_ge_eight (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8) :
    8 ≤ (H.filter fun v => spokes G H v = 7).card := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨hEq, hCard⟩ := c.no_eight_maximum_high_support hAlpha hSpokes hSeven hMax.isIndepSet
    (hMax.card_eq.trans hAlpha)
  rwa [hEq] at hCard

open Classical in
private theorem Context.no_eight_grade_ten_spokes_le_four (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    (hM8 : 8 ≤ (H.filter fun v => spokes G H v = 7).card)
    {p : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10) : spokes G H p ≤ 4 := by
  by_contra! hMore
  let B := bareRow G p
  have hSpoke := c.no_eight_ten_spokes_le_five hSpokes hAlpha hp hp10
  have ⟨hReq, hLedger⟩ := c.no_eight_bare_ten_ledger hAlpha hSpokes hSeven hEleven hM8 hp hp10 (by omega)
  have hRaw := c.no_eight_raw_seven_deficit hAlpha hSpokes hSeven hEleven B
  have hB10 : B.card = 10 := hp10
  have hRow := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
  change (B ∩ H).card + spokes G H p = bareDegree G p at hRow
  change 71 ≤ ∑ v ∈ B, bareDegree G v at hReq
  change sevenSpokeLoss G H B + _ + 2 * spokes G H p ≤ 13 at hLedger
  omega

open Classical in
theorem Context.no_eight_grade_ten_spokes_le_three (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    {p : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10) : spokes G H p ≤ 3 := by
  by_contra! hMore
  let M := H.filter fun v => spokes G H v = 7
  let B := bareRow G p
  let S := B ∩ H
  let K := B ∩ M
  let D := S \ M
  let e := ∑ v ∈ D, (bareDegree G v - 8)
  have hM8 := c.no_eight_seven_class_card_ge_eight hAlpha hSpokes hSeven
  have hSpoke := c.no_eight_grade_ten_spokes_le_four hAlpha hSpokes hSeven hEleven hM8 hp hp10
  have hFour : spokes G H p = 4 := by omega
  have hRaw := c.many.raw_partition_bound B
  have hB10 : B.card = 10 := hp10
  have hRow := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
  change S.card + spokes G H p = bareDegree G p at hRow
  have hCut := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hCut
  have hKSub : K ⊆ S := inter_subset_inter Subset.rfl (filter_subset _ _)
  have hSplit : S \ K = D := by
    ext v
    simp only [S, K, D, mem_sdiff, mem_inter]
    tauto
  have hPart := card_sdiff_add_card_eq_card hKSub
  rw [hSplit] at hPart
  have hSum := sum_sdiff (f := bareDegree G) hKSub
  rw [hSplit] at hSum
  have hK8 : (∑ v ∈ K, bareDegree G v) ≤ 8 * K.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := K) (g := fun _ => 8)
      (fun v hv => hSeven v (mem_filter.mp (mem_inter.mp hv).2).1 (mem_filter.mp (mem_inter.mp hv).2).2)
  have hD8 : (∑ v ∈ D, bareDegree G v) ≤ 8 * D.card + e := by
    calc
      _ ≤ ∑ v ∈ D, (8 + (bareDegree G v - 8)) := sum_le_sum fun _ _ => by omega
      _ = _ := by simp [e, sum_add_distrib, Nat.mul_comm]
  have hPay (v : Fin 67) (hv : v ∈ D) : 2 * (bareDegree G v - 8) ≤ (7 - spokes G H v) + 1 := by
    have hvH := (mem_inter.mp (mem_sdiff.mp hv).1).2
    have hvNot : spokes G H v ≠ 7 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvH, h⟩)
    have hLim := hSpokes v hvH
    have hGrade := c.no_eight_grade_le_ten hAlpha hSpokes hSeven hEleven hvH
    by_cases h10 : bareDegree G v = 10
    · have hFour' := c.no_eight_grade_ten_spokes_le_four hAlpha hSpokes hSeven hEleven hM8 hvH h10
      omega
    · omega
  have hPaySum := sum_le_sum hPay
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hPaySum
  change 2 * e ≤ _ at hPaySum
  have hLoss : (∑ v ∈ D, (7 - spokes G H v)) ≤ sevenSpokeLoss G H B :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  obtain ⟨hReq, hLedger⟩ := c.no_eight_bare_ten_ledger hAlpha hSpokes hSeven hEleven hM8 hp hp10 hMore
  change 71 ≤ ∑ v ∈ B, bareDegree G v at hReq
  change sevenSpokeLoss G H B + D.card + 2 * spokes G H p ≤ 13 at hLedger
  change _ ≤ 5 * (B \ H).card + ∑ v ∈ S, bareDegree G v at hRaw
  omega

#print axioms Context.no_eight_grade_ten_spokes_le_three

end Erdos151.Order67.TwelveHighUpper
