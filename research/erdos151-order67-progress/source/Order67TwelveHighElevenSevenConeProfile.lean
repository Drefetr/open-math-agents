import Order67TwelveHighElevenSevenGeometry

/-! The unique local ten-set profile arising from a mixed private pair at a low cone anchor. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  step_high_bound center_omitted_of_positive_low_bare_contacts)
open ManyHigh (bareRow bare_row_cut markedShortage)
open TwelveHighUpper (sevenSpokeLoss)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem bare_contacts_sum_partition (v : Fin 67) {I J : Finset (Fin 67)}
    (hLost : (I \ J).card ≤ 1) : bareContacts G I v - 1 ≤ bareContacts G J v := by
  let T := I.filter (Bare G v)
  have hLoss : (T \ J).card ≤ 1 :=
    (card_le_card (sdiff_subset_sdiff_left _ (filter_subset _ _))).trans hLost
  have hPart := card_sdiff_add_card_inter T J
  have hRetain : T ∩ J ⊆ J.filter (Bare G v) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hKeep := card_le_card hRetain
  change (T ∩ J).card ≤ bareContacts G J v at hKeep
  change T.card - 1 ≤ bareContacts G J v
  omega

open Classical in
theorem SevenContext.eight_seven_bare_row (c : SevenContext G H) {v : Fin 67}
    (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) :
    ∃ p ∈ H, Bare G v p ∧ bareRow G v = insert p ((lows H).filter (Bare G v)) ∧
      ∀ x ∈ H, Bare G v x → x = p := by
  have hSplit := bare_grade_spoke_split (G := G) (H := H) v
  have hOne : (H.filter (Bare G v)).card = 1 := by
    change bareContacts G H v = 1
    omega
  obtain ⟨p, hp⟩ := card_eq_one.mp hOne
  have hpF : p ∈ H.filter (Bare G v) := by rw [hp]; exact mem_singleton_self p
  obtain ⟨hpH, hvp⟩ := mem_filter.mp hpF
  have hOnly (x : Fin 67) (hx : x ∈ H) (he : Bare G v x) : x = p := by
    have hXF : x ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hx, he⟩
    rw [hp] at hXF
    exact mem_singleton.mp hXF
  refine ⟨p, hpH, hvp, ?_, hOnly⟩
  ext x
  constructor
  · intro hx
    have he := (mem_filter.mp hx).2
    by_cases hxH : x ∈ H
    · exact mem_insert.mpr (Or.inl (hOnly x hxH he))
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxH⟩, he⟩)
  · intro hx
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    exact (mem_insert.mp hx).elim (fun he => he.symm ▸ hvp) (fun he => (mem_filter.mp he).2)

structure MixedConeTen (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (v p : Fin 67) (I : Finset (Fin 67)) where
  indep : G.IsIndepSet I
  rank : I.card = 10
  width : (I ∩ H).card = 4
  mate : p ∈ I
  omitted : v ∉ I
  exceptional : Fin 67
  exceptional_mem : exceptional ∈ I ∩ H
  exceptional_grade : bareDegree G exceptional = 10
  exceptional_spokes : spokes G H exceptional = 4
  other_grade : ∀ w ∈ I ∩ H, w ≠ exceptional → bareDegree G w = 9 ∧ spokes G H w = 6
  contacts : ∀ w ∈ H \ I, w ≠ v → bareContacts G (I ∩ H) w = 2
  only_excess : ∀ w ∉ I, w ≠ v → bareContacts G I w ≤ 2

open Classical in
theorem SevenContext.mixed_cone_ten (c : SevenContext G H) {v p : Fin 67}
    (hv : v ∈ H) (hp : p ∈ H) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ9 : J.card = 9) (hWidth : (J ∩ H).card ≤ 2)
    (hpJ : p ∈ J) (hKeep : 6 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v) :
    ∃ I, Nonempty (MixedConeTen G H v p I) := by
  have hNot : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc hJ9
    have hvJ := center_omitted_of_positive_low_bare_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
    have hCenter := centered_excess hJ hvJ
    have hCap := c.raw_ten_bound J
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
  have hI10 : I.card = 10 := by have := hStep.size; omega
  have hIWidth := step_high_bound (H := H) hStep
  have hKeepI := low_bare_contacts_after_enlargement (H := H) v hStep
  have hTotalI := bare_contacts_sum_partition (G := G) v hStep.lost
  have hvI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLocal : OrdinaryLocal G I := by
    by_contra hMore
    obtain ⟨K, hK, hStepK⟩ := exists_ordinary_enlargement_step hI hMore
    have hK11 : K.card = 11 := by have := hStepK.size; omega
    have hKWidth := step_high_bound (H := H) hStepK
    have hKeepK := low_bare_contacts_after_enlargement (H := H) v hStepK
    have hTotalK : bareContacts G (K \ H) v ≤ bareContacts G K v :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    obtain ⟨hMark, hRaw⟩ := c.eleven_retained_budget hv hK hK11 (by omega)
    omega
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hMark := c.toContext.seven_marked_budget_with_shortage c.spokesCap hI (mem_sdiff.mpr ⟨hv, hvI⟩)
  have hCenter := centered_excess hI hvI
  have hRaw := c.raw_ten_bound I
  have hWidth4 : (I ∩ H).card = 4 := by omega
  have hJWidth2 : (J ∩ H).card = 2 := by omega
  have hChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
  have hRetain := (enlargement_chain_of_full_high_gain (H := H) hChain (by omega)).1
  let T := (I ∩ H).filter (fun w => bareDegree G w = 10)
  have hPenalty (w : Fin 67) (hw : w ∈ I ∩ H) :
      bareDegree G w + (if bareDegree G w = 10 then 1 else 0) ≤ 8 + (7 - spokes G H w) := by
    by_cases he : bareDegree G w = 10
    · have := c.tenSpokes w (mem_inter.mp hw).2 he
      simp only [he, if_true]
      omega
    · simpa [he] using c.raw_term (mem_inter.mp hw).2
  have hStrict := c.toContext.seven_raw_sum_add_loss c.spokesCap I
    (fun w => if bareDegree G w = 10 then 1 else 0) hPenalty
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at hStrict
  change (∑ w ∈ I, bareDegree G w) + T.card ≤ _ at hStrict
  have hRough (w : Fin 67) (hw : w ∈ I ∩ H) :
      bareDegree G w ≤ 9 + (if bareDegree G w = 10 then 1 else 0) := by
    have hTop := c.highGrade w (mem_inter.mp hw).2
    split <;> omega
  have hSumRough := sum_le_sum hRough
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, hWidth4] at hSumRough
  change _ ≤ 4 * 9 + T.card at hSumRough
  have hPart := card_sdiff_add_card_inter I H
  have hPartRaw := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound I
  have hT1 : T.card = 1 := by omega
  obtain ⟨q, hq⟩ := card_eq_one.mp hT1
  have hqT : q ∈ T := by rw [hq]; exact mem_singleton_self q
  obtain ⟨hqI, hq10⟩ := mem_filter.mp hqT
  have hEquality (w : Fin 67) (hw : w ∈ I ∩ H) :
      bareDegree G w + (if bareDegree G w = 10 then 1 else 0) = 8 + (7 - spokes G H w) := by
    have hCap := hPenalty w hw
    by_contra hNe
    have hEach (x : Fin 67) (hx : x ∈ I ∩ H) :
        bareDegree G x + ((if bareDegree G x = 10 then 1 else 0) + (if x = w then 1 else 0)) ≤
          8 + (7 - spokes G H x) := by
      by_cases he : x = w
      · subst x
        simp
        omega
      · simpa [he] using hPenalty x hx
    have hMore := c.toContext.seven_raw_sum_add_loss c.spokesCap I
      (fun x => (if bareDegree G x = 10 then 1 else 0) + (if x = w then 1 else 0)) hEach
    rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one, sum_ite_eq'] at hMore
    rw [if_pos hw] at hMore
    change (∑ x ∈ I, bareDegree G x) + (T.card + 1) ≤ _ at hMore
    omega
  have hq4 : spokes G H q = 4 := by
    have hEq := hEquality q hqI
    simp only [hq10, if_true] at hEq
    have := c.tenSpokes q (mem_inter.mp hqI).2 hq10
    omega
  have hOther (w : Fin 67) (hw : w ∈ I ∩ H) (hwq : w ≠ q) :
      bareDegree G w = 9 ∧ spokes G H w = 6 := by
    have hn10 : bareDegree G w ≠ 10 := fun h => hwq (mem_singleton.mp <| hq ▸ (mem_filter.mpr ⟨hw, h⟩ : w ∈ T))
    have hB := hRough w hw
    have hw9 : bareDegree G w = 9 := by
      by_contra hNe
      have hStrictSum : (∑ x ∈ I ∩ H, bareDegree G x) < ∑ x ∈ I ∩ H, (9 + (if bareDegree G x = 10 then 1 else 0)) :=
        sum_lt_sum hRough ⟨w, hw, by simp only [hn10, if_false, add_zero] at hB ⊢; omega⟩
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, hWidth4] at hStrictSum
      change _ < 4 * 9 + T.card at hStrictSum
      omega
    have hEq := hEquality w hw
    simp [hw9] at hEq
    have := c.spokesCap w (mem_inter.mp hw).2
    exact ⟨hw9, by omega⟩
  have hE := bareDegree_sum_eq_effective_add_excess hI
  change (∑ w ∈ I, bareDegree G w) = effective G I +
    ∑ w ∈ univ \ I, (bareContacts G I w - 2) at hE
  have hOnly (w : Fin 67) (hw : w ∉ I) (hwv : w ≠ v) : bareContacts G I w ≤ 2 := by
    have hBoth := add_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ v, hvI⟩)
      (mem_sdiff.mpr ⟨mem_univ w, hw⟩) hwv.symm
    omega
  have hCross (w : Fin 67) (hw : w ∈ H \ I) (hwv : w ≠ v) : bareContacts G (I ∩ H) w = 2 := by
    have hCharge := single_le_sum (s := (H \ I).erase v) (f := fun x => 2 - bareContacts G (I ∩ H) x)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hwv, hw⟩)
    change 2 - bareContacts G (I ∩ H) w ≤ markedShortage G H I v at hCharge
    have hHi := hOnly w (mem_sdiff.mp hw).2 hwv
    have hSub : bareContacts G (I ∩ H) w ≤ bareContacts G I w :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    omega
  exact ⟨I, ⟨⟨hI, hI10, hWidth4, hRetain (mem_inter.mpr ⟨hpJ, hp⟩), hvI, q, hqI, hq10, hq4,
    hOther, hCross, hOnly⟩⟩⟩

#print axioms SevenContext.mixed_cone_ten

end Erdos151.Order67.TwelveHighEleven
