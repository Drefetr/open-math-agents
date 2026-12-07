import Order67TwelveHighElevenSevenGeometry

/-! The seven-spoke endgame when all seven-spoke highs have bare degree seven. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  step_high_bound center_omitted_of_positive_low_bare_contacts retained_center_contact)
open ManyHigh (bareRow bare_row_cut markedShortage)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def sevenHighs (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  H.filter fun v => spokes G H v = 7

open Classical in
theorem SevenContext.nonseven_high_count_le_loss (c : SevenContext G H) (I : Finset (Fin 67)) :
    ((I ∩ H) \ sevenHighs G H).card ≤ sevenSpokeLoss G H I := by
  let S := (I ∩ H) \ sevenHighs G H
  have hOne (w : Fin 67) (hw : w ∈ S) : 1 ≤ 7 - spokes G H w := by
    obtain ⟨hwIH, hwO⟩ := mem_sdiff.mp hw
    have hwH := (mem_inter.mp hwIH).2
    have hs := c.spokesCap w hwH
    have hNe : spokes G H w ≠ 7 := fun h => hwO (mem_filter.mpr ⟨hwH, h⟩)
    omega
  have hCount : S.card ≤ ∑ w ∈ S, (7 - spokes G H w) := by simpa using sum_le_sum hOne
  exact hCount.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))

open Classical in
private theorem no_eight_grade_seven_misses_bare_highs
    (hNoC : ∀ w ∈ sevenHighs G H, bareDegree G w ≤ 7) {w : Fin 67}
    (hw : w ∈ sevenHighs G H) {S : Finset (Fin 67)} (hSH : S ⊆ H) : bareContacts G S w = 0 := by
  have hs : spokes G H w = 7 := (mem_filter.mp hw).2
  have hSplit := bare_grade_spoke_split (G := G) (H := H) w
  have hGrade := hNoC w hw
  have hSub : bareContacts G S w ≤ bareContacts G H w :=
    card_le_card (filter_subset_filter _ hSH)
  omega

open Classical in
private theorem no_eight_grade_seven_shortage (hNoC : ∀ w ∈ sevenHighs G H, bareDegree G w ≤ 7)
    {I O : Finset (Fin 67)} (hO : O ⊆ sevenHighs G H) :
    (∑ w ∈ O, (2 - bareContacts G (I ∩ H) w)) = 2 * O.card := by
  calc
    _ = ∑ _w ∈ O, (2 : Nat) := sum_congr rfl (fun w hw => by
      rw [no_eight_grade_seven_misses_bare_highs hNoC (hO hw) inter_subset_right, Nat.sub_zero])
    _ = _ := by simp [Nat.mul_comm]

open Classical in
private theorem SevenContext.no_eight_grade_seven_marked_budget (c : SevenContext G H)
    (hNoC : ∀ w ∈ sevenHighs G H, bareDegree G w ≤ 7)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + sevenSpokeLoss G H I +
      2 * ((sevenHighs G H \ I).erase u).card ≤ 5 * I.card + 24 := by
  have hMark := c.toContext.seven_marked_budget_with_shortage c.spokesCap hI hu
  let O := (sevenHighs G H \ I).erase u
  have hSubset : O ⊆ (H \ I).erase u := by
    intro w hw
    obtain ⟨hne, hwS⟩ := mem_erase.mp hw
    obtain ⟨hw7, hwI⟩ := mem_sdiff.mp hwS
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨(mem_filter.mp hw7).1, hwI⟩⟩
  have hCharge := sum_le_sum_of_subset_of_nonneg (f := fun w => 2 - bareContacts G (I ∩ H) w)
    hSubset (fun _ _ _ => Nat.zero_le _)
  change (∑ w ∈ O, (2 - bareContacts G (I ∩ H) w)) ≤ markedShortage G H I u at hCharge
  rw [no_eight_grade_seven_shortage hNoC (show O ⊆ sevenHighs G H from (erase_subset _ _).trans sdiff_subset)] at hCharge
  change _ + 2 * O.card ≤ _
  omega

open Classical in
private theorem SevenContext.no_eight_grade_seven_unmarked_budget (c : SevenContext G H)
    (hNoC : ∀ w ∈ sevenHighs G H, bareDegree G w ≤ 7)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) :
    effective G I + sevenSpokeLoss G H I + 2 * (sevenHighs G H \ I).card ≤ 5 * I.card + 24 := by
  have hBase := bare_packing_marked_cap (H := H) (∅ : Finset (Fin 67)) hI
    (fun w hw => c.lowGrade w (mem_sdiff.mp hw).2)
  simp only [notMem_empty, if_false] at hBase
  rw [bareDegree_sum_eq_effective_add_excess hI] at hBase
  change effective G I + _ + _ ≤ 5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + _ + _ at hBase
  have hDef : sevenSpokeLoss G H I + (∑ w ∈ I ∩ H, spokes G H w) = 7 * (I ∩ H).card := by
    unfold sevenSpokeLoss
    rw [← sum_add_distrib]
    exact (sum_congr rfl (fun w hw => Nat.sub_add_cancel (c.spokesCap w (mem_inter.mp hw).2))).trans
      (by simp [Nat.mul_comm])
  have hSubset : sevenHighs G H \ I ⊆ H \ I :=
    sdiff_subset_sdiff_left _ (filter_subset _ _)
  have hCharge := sum_le_sum_of_subset_of_nonneg (f := fun w => 2 - bareContacts G (I ∩ H) w)
    hSubset (fun _ _ _ => Nat.zero_le _)
  rw [no_eight_grade_seven_shortage hNoC (sdiff_subset : sevenHighs G H \ I ⊆ sevenHighs G H)] at hCharge
  have hPart := card_sdiff_add_card_inter I H
  have hH := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hH
  omega

open Classical in
theorem SevenContext.no_eight_grade_seven_bare_grade_le_nine (c : SevenContext G H)
    (hNoC : ∀ w ∈ sevenHighs G H, bareDegree G w ≤ 7)
    (hSevenPos : (sevenHighs G H).Nonempty) {p : Fin 67} (hp : p ∈ H) : bareDegree G p ≤ 9 := by
  by_contra! hBig
  have hp10 : bareDegree G p = 10 := by have := c.highGrade p hp; omega
  have hpSpokes := c.tenSpokes p hp hp10
  let I := bareRow G p
  let S := I ∩ H
  let T := sevenHighs G H
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ p
  have hI10 : I.card = 10 := hp10
  have hpI : p ∉ I := fun h => G.irrefl (mem_filter.mp h).2.1
  have hpT : p ∉ T := fun h => by have := (mem_filter.mp h).2; omega
  have hOld (w : Fin 67) (hw : w ∈ I) : Bare G p w := (mem_filter.mp hw).2
  have hTNot (w : Fin 67) (hw : w ∈ T) : w ∉ I := by
    intro hwI
    have he := hOld w hwI
    have hwP : Bare G w p := ⟨he.1.symm, fun ⟨z, hzw, hzp⟩ => he.2 ⟨z, hzp, hzw⟩⟩
    have hPos : 0 < bareContacts G H w := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hwP⟩⟩
    have hZero := no_eight_grade_seven_misses_bare_highs hNoC hw (show H ⊆ H from Subset.rfl)
    omega
  have hSCount := (bare_row_cut (G := G) (H := H) p).1
  rw [hp10] at hSCount
  change S.card + spokes G H p = 10 at hSCount
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (I \ H) p at hKeep
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by have := hStep.size; omega
    have hMax := ordinary_local_of_maximum_independent hJ (hJ11.trans c.eleven.symm)
    have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hMax hJ11
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hpJ := (retained_center_contact hOld hJ hChain (by omega)).1
    have hMark := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hJ
      (mem_sdiff.mpr ⟨hp, hpJ⟩)
    have hKeepJ := low_bare_contacts_after_enlargement (H := H) p hStep
    have hSelected := enlargement_chain_retains_lows hChain (empty_subset I)
      (show S ⊆ I from inter_subset_left) (by simp)
    simp only [empty_sdiff, card_empty, Nat.sub_zero] at hSelected
    have hSub : S ∩ J ⊆ (J ∩ H) \ T := by
      intro w hw
      obtain ⟨hwS, hwJ⟩ := mem_inter.mp hw
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hwJ, (mem_inter.mp hwS).2⟩,
        fun hwT => hTNot w hwT (mem_inter.mp hwS).1⟩
    have hBound := (card_le_card hSub).trans (c.nonseven_high_count_le_loss J)
    omega
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hMark := c.no_eight_grade_seven_marked_budget hNoC hI (mem_sdiff.mpr ⟨hp, hpI⟩)
  have hOutside : (T \ I).erase p = T := by
    ext w
    exact ⟨fun h => (mem_sdiff.mp (mem_of_mem_erase h)).1, fun h =>
      mem_erase.mpr ⟨fun he => hpT (he ▸ h), mem_sdiff.mpr ⟨h, hTNot w h⟩⟩⟩
  change _ + 2 * ((T \ I).erase p).card ≤ _ at hMark
  rw [hOutside] at hMark
  have hSNot : S \ T = S := by
    ext w
    exact ⟨fun h => (mem_sdiff.mp h).1, fun h => mem_sdiff.mpr ⟨h,
      fun hwT => hTNot w hwT (mem_inter.mp h).1⟩⟩
  have hLoss := c.nonseven_high_count_le_loss I
  change (S \ T).card ≤ sevenSpokeLoss G H I at hLoss
  rw [hSNot] at hLoss
  have hPos : 0 < T.card := card_pos.mpr hSevenPos
  omega

open Classical in
private theorem selected_seven_partition (I : Finset (Fin 67)) :
    ((I ∩ H) \ sevenHighs G H).card + (I ∩ sevenHighs G H).card = (I ∩ H).card := by
  have hEq : (I ∩ H) ∩ sevenHighs G H = I ∩ sevenHighs G H := by
    ext w
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_filter.mp h.2).1⟩, h.2⟩⟩
  rw [← hEq, card_sdiff_add_card_inter]

open Classical in
private theorem no_eight_grade_seven_raw_nine (c : SevenContext G H)
    (hNoC : ∀ w ∈ sevenHighs G H, bareDegree G w ≤ 7)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) + 2 * (I ∩ sevenHighs G H).card ≤ 5 * I.card + 4 * (I ∩ H).card := by
  have hAt (w : Fin 67) (hw : w ∈ I ∩ H) :
      bareDegree G w + (if w ∈ sevenHighs G H then 2 else 0) ≤ 9 := by
    by_cases ht : w ∈ sevenHighs G H
    · simpa [ht] using Nat.add_le_add_right (hNoC w ht) 2
    · simpa [ht] using hGrade w (mem_inter.mp hw).2
  have hSum := sum_le_sum hAt
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hSum
  have hEq : (I ∩ H).filter (· ∈ sevenHighs G H) = I ∩ sevenHighs G H := by
    ext w
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_filter.mp h.2).1⟩, h.2⟩⟩
  rw [hEq] at hSum
  have hRaw := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem SevenContext.no_eight_grade_seven_eleven_width (c : SevenContext G H)
    (hNoC : ∀ w ∈ sevenHighs G H, bareDegree G w ≤ 7) (hSevenPos : (sevenHighs G H).Nonempty)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI11 : I.card = 11) :
    6 ≤ (I ∩ H).card ∧ ((I ∩ H) \ sevenHighs G H).card + 2 * (sevenHighs G H \ I).card ≤ 5 := by
  let T := sevenHighs G H
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hE := bareDegree_sum_eq_effective_add_excess hI
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hE
  have hRaw := no_eight_grade_seven_raw_nine c hNoC hGrade I
  have hBudget := c.no_eight_grade_seven_unmarked_budget hNoC hI
  have hLoss := c.nonseven_high_count_le_loss I
  have hPart := selected_seven_partition (G := G) (H := H) I
  have hSplit := card_sdiff_add_card_inter T I
  rw [inter_comm T I] at hSplit
  have hPos : 0 < T.card := card_pos.mpr hSevenPos
  change (∑ w ∈ I, bareDegree G w) + 2 * (I ∩ T).card ≤ 5 * I.card + 4 * (I ∩ H).card at hRaw
  change _ + 2 * (T \ I).card ≤ _ at hBudget
  change ((I ∩ H) \ T).card ≤ _ at hLoss
  change ((I ∩ H) \ T).card + (I ∩ T).card = (I ∩ H).card at hPart
  have hk : (I ∩ T).card = (I ∩ H).card - ((I ∩ H) \ T).card := by omega
  have hj : (T \ I).card = T.card - (I ∩ T).card := by omega
  have hi : ((I ∩ H) \ T).card = ((I ∩ H) \ sevenHighs G H).card := rfl
  have hjT : (T \ I).card = (sevenHighs G H \ I).card := rfl
  have hT : T.card = (sevenHighs G H).card := rfl
  constructor <;> omega

open Classical in
private theorem SevenContext.no_eight_grade_seven_no_nine_six_small (c : SevenContext G H)
    (hNoC : ∀ w ∈ sevenHighs G H, bareDegree G w ≤ 7) (hSevenPos : (sevenHighs G H).Nonempty)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9) (hA : (sevenHighs G H).card ≤ 2)
    {p : Fin 67} (hp : p ∈ H) (hp9 : bareDegree G p = 9) (hp6 : spokes G H p = 6) : False := by
  let T := sevenHighs G H
  let I := bareRow G p
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ p
  have hI9 : I.card = 9 := hp9
  have hpI : p ∉ I := fun h => G.irrefl (mem_filter.mp h).2.1
  have hpT : p ∉ T := fun h => by have := (mem_filter.mp h).2; omega
  have hOld (w : Fin 67) (hw : w ∈ I) : Bare G p w := (mem_filter.mp hw).2
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (I \ H) p at hKeep
  have hWidthI : (I ∩ H).card = 3 := by
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change (I ∩ H).card + spokes G H p = bareDegree G p at hCut
    omega
  have hBare : bareContacts G I p = 9 := by
    change (I.filter (Bare G p)).card = 9
    rw [filter_eq_self.mpr hOld, hI9]
  have hNot : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    have hRaw := no_eight_grade_seven_raw_nine c hNoC hGrade I
    have hCenter := centered_excess hI hpI
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ10 : J.card = 10 := by have := hStep.size; omega
  have hWidthJ := step_high_bound (H := H) hStep
  have hKeepJ := low_bare_contacts_after_enlargement (H := H) p hStep
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  obtain ⟨hpJ, hTotal⟩ := retained_center_contact hOld hJ hChain (by omega)
  change I.card - 1 ≤ bareContacts G J p at hTotal
  have hJLocal : OrdinaryLocal G J := by
    by_contra hMore
    obtain ⟨K, hK, hStepK⟩ := exists_ordinary_enlargement_step hJ hMore
    have hK11 : K.card = 11 := by have := hStepK.size; omega
    have hKeepK := low_bare_contacts_after_enlargement (H := H) p hStepK
    obtain ⟨hMark, hRaw⟩ := c.eleven_retained_budget hp hK hK11 (by omega)
    have hPart := selected_seven_partition (G := G) (H := H) K
    have hCap : (K ∩ T).card ≤ T.card := card_le_card inter_subset_right
    have hLoss := c.nonseven_high_count_le_loss K
    change ((K ∩ H) \ T).card + (K ∩ T).card = (K ∩ H).card at hPart
    change ((K ∩ H) \ T).card ≤ _ at hLoss
    change T.card ≤ 2 at hA
    omega
  have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hJLocal hJ10
  have hCenter := centered_excess hJ hpJ
  have hRaw := no_eight_grade_seven_raw_nine c hNoC hGrade J
  change (∑ w ∈ J, bareDegree G w) + 2 * (J ∩ T).card ≤ 5 * J.card + 4 * (J ∩ H).card at hRaw
  have hMark := c.no_eight_grade_seven_marked_budget hNoC hJ (mem_sdiff.mpr ⟨hp, hpJ⟩)
  change _ + 2 * ((T \ J).erase p).card ≤ _ at hMark
  have hErase : (T \ J).erase p = T \ J := erase_eq_of_notMem (fun h => hpT (mem_sdiff.mp h).1)
  rw [hErase] at hMark
  have hLoss := c.nonseven_high_count_le_loss J
  have hPart := selected_seven_partition (G := G) (H := H) J
  have hSplit := card_sdiff_add_card_inter T J
  rw [inter_comm T J] at hSplit
  have hPos : 0 < T.card := card_pos.mpr hSevenPos
  change ((J ∩ H) \ T).card + (J ∩ T).card = (J ∩ H).card at hPart
  change ((J ∩ H) \ T).card ≤ _ at hLoss
  omega

open Classical in
private theorem SevenContext.no_eight_grade_seven_at_least_two (c : SevenContext G H)
    (hNoC : ∀ w ∈ sevenHighs G H, bareDegree G w ≤ 7) (hSevenPos : (sevenHighs G H).Nonempty)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9) : 2 ≤ (sevenHighs G H).card := by
  by_contra! hA
  let T := sevenHighs G H
  change T.card < 2 at hA
  have hA2 : (sevenHighs G H).card ≤ 2 := by
    have hT : (sevenHighs G H).card = T.card := rfl
    omega
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI11 := hI.card_eq.trans c.eleven
  have hInd := hI.isIndepSet
  obtain ⟨hWidth, hExcl⟩ := c.no_eight_grade_seven_eleven_width hNoC hSevenPos hGrade hInd hI11
  have hPart := selected_seven_partition (G := G) (H := H) I
  have hCap : (I ∩ T).card ≤ T.card := card_le_card inter_subset_right
  change ((I ∩ H) \ T).card + (I ∩ T).card = (I ∩ H).card at hPart
  change ((I ∩ H) \ T).card + 2 * (T \ I).card ≤ 5 at hExcl
  have hWidth6 : (I ∩ H).card = 6 := by omega
  have hInside : (I ∩ T).card = 1 := by omega
  have hOther : ((I ∩ H) \ T).card = 5 := by omega
  have hLoss := c.unmarked_budget hInd
  have hIOrd := ordinary_local_of_maximum_independent hInd (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hInd hIOrd hI11
  have hEvery6 (w : Fin 67) (hw : w ∈ (I ∩ H) \ T) : spokes G H w = 6 := by
    have hwH := (mem_inter.mp (mem_sdiff.mp hw).1).2
    have hs := c.spokesCap w hwH
    have hNe : spokes G H w ≠ 7 := fun he => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hwH, he⟩)
    by_contra he
    have hEach (x : Fin 67) (hx : x ∈ (I ∩ H) \ T) :
        1 + (if x = w then 1 else 0) ≤ 7 - spokes G H x := by
      have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
      have hX := c.spokesCap x hxH
      have hX7 : spokes G H x ≠ 7 := fun hd => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxH, hd⟩)
      by_cases hxw : x = w
      · subst x
        simp
        omega
      · simp only [if_neg hxw, add_zero]
        omega
    have hSum := sum_le_sum hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul, hOther, sum_ite_eq'] at hSum
    rw [if_pos hw] at hSum
    have hSub := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
      (sdiff_subset : (I ∩ H) \ T ⊆ I ∩ H) (fun _ _ _ => Nat.zero_le _)
    change _ ≤ sevenSpokeLoss G H I at hSub
    omega
  have hAt (w : Fin 67) (hw : w ∈ I ∩ H) :
      bareDegree G w + (if w ∈ T then 1 else 0) ≤ 8 := by
    have hwH := (mem_inter.mp hw).2
    by_cases ht : w ∈ T
    · simpa [ht] using Nat.add_le_add_right (hNoC w ht) 1
    · have hw6 := hEvery6 w (mem_sdiff.mpr ⟨hw, ht⟩)
      have hTop := hGrade w hwH
      have hNot : bareDegree G w ≠ 9 := fun h9 =>
        c.no_eight_grade_seven_no_nine_six_small hNoC hSevenPos hGrade hA2 hwH h9 hw6
      simp only [if_neg ht, add_zero]
      omega
  have hSum := sum_le_sum hAt
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hSum
  have hEq : (I ∩ H).filter (· ∈ T) = I ∩ T := by
    ext w
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_filter.mp h.2).1⟩, h.2⟩⟩
  rw [hEq, hInside, hWidth6] at hSum
  have hRaw := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound I
  have hT := bareDegree_sum_eq_effective_add_excess hInd
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hT
  have hCut := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem SevenContext.seven_impossible_without_grade_eight (c : SevenContext G H)
    (hNoC : ∀ w ∈ sevenHighs G H, bareDegree G w ≤ 7)
    {v : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7) : False := by
  let T := sevenHighs G H
  have hvT : v ∈ T := mem_filter.mpr ⟨hv, hv7⟩
  have hSevenPos : T.Nonempty := ⟨v, hvT⟩
  have hGrade (w : Fin 67) (hw : w ∈ H) := c.no_eight_grade_seven_bare_grade_le_nine hNoC hSevenPos hw
  have hA2 : 2 ≤ T.card := c.no_eight_grade_seven_at_least_two hNoC hSevenPos hGrade
  obtain ⟨I, hIL, hI, hI8, hKeep⟩ := c.seven_spoke_low_eight hv hv7
  obtain ⟨J, hJ, hJ9, hWidth, hKeepJ⟩ := c.nine_from_low_eight_private_pair hv hI hI8 hIL hKeep
  have hJNot : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLocal hJ9
    have hvJ := center_omitted_of_positive_low_bare_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
    have hTotal : bareContacts G (J \ H) v ≤ bareContacts G J v :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hCenter := centered_excess hJ hvJ
    have hRaw := no_eight_grade_seven_raw_nine c hNoC hGrade J
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hJNot
  have hK10 : K.card = 10 := by have := hStep.size; omega
  have hWidthK := step_high_bound (H := H) hStep
  have hKeepK := low_bare_contacts_after_enlargement (H := H) v hStep
  have hLocal : OrdinaryLocal G K := by
    by_contra hNot
    obtain ⟨L, hL, hNext⟩ := exists_ordinary_enlargement_step hK hNot
    have hL11 : L.card = 11 := by have := hNext.size; omega
    have hWidthL := step_high_bound (H := H) hNext
    have hKeepL := low_bare_contacts_after_enlargement (H := H) v hNext
    have hLocalL := ordinary_local_of_maximum_independent hL (hL11.trans c.eleven.symm)
    have hFloor : 74 ≤ effective G L := effective_floor_at_local_eleven c.fourFree c.no14 hL hLocalL hL11
    have hvL := center_omitted_of_positive_low_bare_contacts hL (by omega : 0 < bareContacts G (L \ H) v)
    have hMark := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hL
      (mem_sdiff.mpr ⟨hv, hvL⟩)
    have hCenter := centered_excess hL hvL
    have hLoss := c.nonseven_high_count_le_loss L
    have hPart := selected_seven_partition (G := G) (H := H) L
    have hRaw := no_eight_grade_seven_raw_nine c hNoC hGrade L
    omega
  have hFloor : 63 ≤ effective G K := effective_floor_at_local_ten c.fourFree c.no14 hK hLocal hK10
  have hvK := center_omitted_of_positive_low_bare_contacts hK (by omega : 0 < bareContacts G (K \ H) v)
  have hTotal : bareContacts G (K \ H) v ≤ bareContacts G K v :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hCenter := centered_excess hK hvK
  have hRaw := no_eight_grade_seven_raw_nine c hNoC hGrade K
  change (∑ w ∈ K, bareDegree G w) + 2 * (K ∩ T).card ≤ 5 * K.card + 4 * (K ∩ H).card at hRaw
  have hWidth4 : (K ∩ H).card = 4 := by omega
  have hNoSelected : (K ∩ T).card = 0 := by omega
  have hMiss : T \ K = T := by
    ext w
    exact ⟨fun hw => (mem_sdiff.mp hw).1, fun hw => mem_sdiff.mpr ⟨hw, fun hwK => by
      have hPos : 0 < (K ∩ T).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwK, hw⟩⟩
      omega⟩⟩
  have hMark := c.no_eight_grade_seven_marked_budget hNoC hK (mem_sdiff.mpr ⟨hv, hvK⟩)
  change _ + 2 * ((T \ K).erase v).card ≤ _ at hMark
  rw [hMiss, card_erase_of_mem hvT] at hMark
  have hPart := selected_seven_partition (G := G) (H := H) K
  have hLoss := c.nonseven_high_count_le_loss K
  change ((K ∩ H) \ T).card + (K ∩ T).card = (K ∩ H).card at hPart
  change ((K ∩ H) \ T).card ≤ _ at hLoss
  have hA : T.card ≤ 2 := by omega
  have hDef (w : Fin 67) (hw : w ∈ K ∩ H) :
      bareDegree G w ≤ 7 + (7 - spokes G H w) := by
    have hwH := (mem_inter.mp hw).2
    have hwPart := c.spokesCap w hwH
    have hwTop := hGrade w hwH
    have hw7 : spokes G H w ≠ 7 := by
      intro hs
      have hPos : 0 < (K ∩ T).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1,
        mem_filter.mpr ⟨hwH, hs⟩⟩⟩
      omega
    by_cases hw9 : bareDegree G w = 9
    · have hw6 : spokes G H w ≠ 6 := fun hs =>
        c.no_eight_grade_seven_no_nine_six_small hNoC hSevenPos hGrade hA hwH hw9 hs
      omega
    · omega
  have hS := sum_le_sum hDef
  rw [sum_add_distrib, sum_const, smul_eq_mul, hWidth4] at hS
  change _ ≤ 4 * 7 + sevenSpokeLoss G H K at hS
  have hKR := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound K
  have hCount := card_sdiff_add_card_inter K H
  omega

#print axioms SevenContext.seven_impossible_without_grade_eight

end Erdos151.Order67.TwelveHighEleven
