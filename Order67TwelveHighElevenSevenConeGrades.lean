import Order67TwelveHighElevenSevenConeGradeNine

/-! Grade and purity restrictions in the presence of a grade-eight seven-spoke center. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  step_high_bound center_omitted_of_positive_low_bare_contacts)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem SevenContext.grade_eight_seven_mate_grade_le_eight (c : SevenContext G H) {v p : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hCone : ConeGeometry G H v p) :
    bareDegree G p ≤ 8 := by
  obtain ⟨_, hpNonpure, hPCap, _, _⟩ := c.grade_eight_seven_cone_pure_cap hv hv8 hv7 hCone
  have hp := hCone.mate_mem
  have hTop := c.highGrade p hp
  by_cases h10 : bareDegree G p = 10
  · exact (hpNonpure (mem_filter.mpr ⟨hp, c.grade_ten_pure_of_pure_cap hPCap hp h10⟩)).elim
  by_cases h9 : bareDegree G p = 9
  · exact (c.grade_nine_mate_impossible hv hv8 hv7 hCone h9).elim
  omega

open Classical in
theorem SevenContext.grade_nine_five_pure_with_eight_seven (c : SevenContext G H) {v p u : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hCone : ConeGeometry G H v p) (hu : u ∈ H) (hu9 : bareDegree G u = 9)
    (hu5 : spokes G H u = 5) : Pure G u := by
  obtain ⟨_, _, hPCap, _, _⟩ := c.grade_eight_seven_cone_pure_cap hv hv8 hv7 hCone
  have hp8 := c.grade_eight_seven_mate_grade_le_eight hv hv8 hv7 hCone
  have hvPure := c.grade_eight_seven_pure hv hv8 hv7
  have hvU : ¬ G.Adj u v := fun he => by
    have hEq := hCone.unique_mate u hu (hvPure u he.symm)
    rw [hEq] at hu9
    omega
  intro x hx
  by_contra hNot
  let B := bareRow G u
  let I := insert x B
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB9 : B.card = 9 := hu9
  have hxB : x ∉ B := fun h => hNot (mem_filter.mp h).2
  have hI : G.IsIndepSet I := indep_insert_of_misses hB (fun w hw h =>
    (mem_filter.mp hw).2.2 ⟨x, hx.symm, h⟩)
  have hI10 : I.card = 10 := by rw [show I = insert x B from rfl, card_insert_of_notMem hxB, hB9]
  have hAdj (w : Fin 67) (hw : w ∈ I) : G.Adj u w := (mem_insert.mp hw).elim
    (fun h => h.symm ▸ hx) (fun h => (mem_filter.mp h).2.1)
  have hvI : v ∉ I := fun h => hvU (hAdj v h)
  have huI : u ∉ I := fun h => G.irrefl (hAdj u h)
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := u)
  change spokes G H u ≤ bareContacts G (B \ H) u at hKeep
  have hKeepI : bareContacts G (B \ H) u ≤ bareContacts G (I \ H) u :=
    card_le_card (filter_subset_filter _ (sdiff_subset_sdiff_left _ (subset_insert x B)))
  have hBare := (show B ⊆ I.filter (Bare G u) from fun w hw =>
    mem_filter.mpr ⟨mem_insert_of_mem hw, (mem_filter.mp hw).2⟩)
  have hTotal := card_le_card hBare
  change B.card ≤ bareContacts G I u at hTotal
  have hIWidth : (I ∩ H).card ≤ 5 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    have hSub : I ∩ H ⊆ insert x (B ∩ H) := fun w hw =>
      (mem_insert.mp (mem_inter.mp hw).1).elim (fun h => mem_insert.mpr (Or.inl h))
        (fun h => mem_insert_of_mem (mem_inter.mpr ⟨h, (mem_inter.mp hw).2⟩))
    have hCap := (card_le_card hSub).trans (card_insert_le _ _)
    omega
  have hLocal : OrdinaryLocal G I := by
    by_contra hNotI
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNotI
    have hJ11 : J.card = 11 := by have := hStep.size; omega
    have hWidthJ := step_high_bound (H := H) hStep
    have hKeepJ := low_bare_contacts_after_enlargement (H := H) u hStep
    have hTotalJ := bare_contacts_sum_partition (G := G) u hStep.lost
    obtain ⟨hMark, hRaw⟩ := c.eleven_retained_budget hu hJ hJ11 (by omega)
    omega
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hCenter := centered_excess hI huI
  have hMark := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hI
    (mem_sdiff.mpr ⟨hu, huI⟩)
  have hvP : v ∈ pureHighs G H := mem_filter.mpr ⟨hv, hvPure⟩
  have hSub : I ∩ pureHighs G H ⊆ (pureHighs G H).erase v := fun w hw =>
    mem_erase.mpr ⟨fun he => hvI (he ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
  have hIn := card_le_card hSub
  rw [card_erase_of_mem hvP] at hIn
  have hRaw := c.raw_with_pure_count I
  omega

open Classical in
theorem SevenContext.grade_ten_spokes_le_three_with_eight_seven (c : SevenContext G H) {v p u : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hCone : ConeGeometry G H v p) (hu : u ∈ H) (hu10 : bareDegree G u = 10) : spokes G H u ≤ 3 := by
  by_contra! hBig
  have hu4 : spokes G H u = 4 := by have := c.tenSpokes u hu hu10; omega
  obtain ⟨_, _, hPCap, _, _⟩ := c.grade_eight_seven_cone_pure_cap hv hv8 hv7 hCone
  have huPure : Pure G u := c.grade_ten_pure_of_pure_cap hPCap hu hu10
  have huP : u ∈ pureHighs G H := mem_filter.mpr ⟨hu, huPure⟩
  have hvP : v ∈ pureHighs G H := mem_filter.mpr ⟨hv, c.grade_eight_seven_pure hv hv8 hv7⟩
  let B := bareRow G u
  let S := B ∩ H
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB10 : B.card = 10 := hu10
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change S.card + spokes G H u = B.card at hCut
  have hS6 : S.card = 6 := by omega
  have hOld (w : Fin 67) (hw : w ∈ B) : Bare G u w := (mem_filter.mp hw).2
  have hLow (w : Fin 67) (hw : w ∈ S) : spokes G H w ≤ 6 := by
    obtain ⟨hwB, hwH⟩ := mem_inter.mp hw
    have hs := c.spokesCap w hwH
    by_contra! hMany
    have hw7 : spokes G H w = 7 := by omega
    have he := hOld w hwB
    have hwu : Bare G w u := ⟨he.1.symm, fun ⟨z, hzw, hzu⟩ => he.2 ⟨z, hzu, hzw⟩⟩
    have hPos : 0 < bareContacts G H w := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hwu⟩⟩
    have hCap := c.sevenGrade w hwH hw7
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    have hw8 : bareDegree G w = 8 := by omega
    obtain ⟨q, ⟨hConeW⟩⟩ := c.grade_eight_seven_cone hwH hw8 hw7
    have huq := hConeW.unique_mate u hu hwu
    have hGrade := c.grade_eight_seven_mate_grade_le_eight hwH hw8 hw7 hConeW
    rw [← huq] at hGrade
    omega
  have hvB : v ∉ B := fun hw => by have := hLow v (mem_inter.mpr ⟨hw, hv⟩); omega
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := u)
  change spokes G H u ≤ bareContacts G (B \ H) u at hKeep
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNot
    have hJ11 : J.card = 11 := by have := hStep.size; omega
    have hKeepJ := low_bare_contacts_after_enlargement (H := H) u hStep
    have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
    have hOldIn := enlargement_chain_retains_lows hChain (empty_subset B)
      (show S ⊆ B from inter_subset_left) (by simp)
    simp only [empty_sdiff, card_empty, Nat.sub_zero] at hOldIn
    have hSub : S ∩ J ⊆ (J ∩ H) \ sevenHighs G H := fun w hw =>
      mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hw).2, (mem_inter.mp (mem_inter.mp hw).1).2⟩,
        fun he => by have := (mem_filter.mp he).2; have := hLow w (mem_inter.mp hw).1; omega⟩
    have hLoss := (card_le_card hSub).trans (c.nonseven_high_count_le_loss J)
    obtain ⟨hMark, _⟩ := c.eleven_retained_budget hu hJ hJ11 (by omega)
    omega
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hCenter := centered_excess hB huB
  have hBare : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    rw [filter_eq_self.mpr hOld, hB10]
  have hMark := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hB
    (mem_sdiff.mpr ⟨hu, huB⟩)
  have hLoss : sevenSpokeLoss G H B ≤ 7 := by omega
  have hAtLeastFive (w : Fin 67) (hw : w ∈ S) : 5 ≤ spokes G H w := by
    by_contra! he
    have hOne (x : Fin 67) (hx : x ∈ S) : 1 + (if x = w then 2 else 0) ≤ 7 - spokes G H x := by
      by_cases eq : x = w
      · subst x; simp; omega
      · simp only [if_neg eq, add_zero]
        have := hLow x hx
        omega
    have hSum := sum_le_sum hOne
    rw [sum_add_distrib, sum_const, smul_eq_mul, hS6, sum_ite_eq'] at hSum
    rw [if_pos hw] at hSum
    change _ ≤ sevenSpokeLoss G H B at hSum
    omega
  have hPureHigh (w : Fin 67) (hw : w ∈ S) (hb : bareDegree G w = 9) : w ∈ pureHighs G H := by
    have hLowW := hLow w hw
    have hMany := hAtLeastFive w hw
    have hwH := (mem_inter.mp hw).2
    by_cases hs5 : spokes G H w = 5
    · exact mem_filter.mpr ⟨hwH, c.grade_nine_five_pure_with_eight_seven hv hv8 hv7 hCone hwH hb hs5⟩
    · exact mem_filter.mpr ⟨hwH, c.grade_nine_six_pure hwH hb (by omega)⟩
  let P := pureHighs G H
  have hPCount : (B ∩ P).card ≤ 2 := by
    have hSub : B ∩ P ⊆ (P.erase u).erase v := fun w hw => mem_erase.mpr ⟨
      fun he => hvB (he ▸ (mem_inter.mp hw).1), mem_erase.mpr ⟨fun he => huB (he ▸ (mem_inter.mp hw).1),
      (mem_inter.mp hw).2⟩⟩
    have hNe : v ≠ u := by intro h; rw [h] at hv8; omega
    have h := card_le_card hSub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hNe, hvP⟩), card_erase_of_mem huP] at h
    change (pureHighs G H).card ≤ 4 at hPCap
    omega
  have hCap (w : Fin 67) (hw : w ∈ S) : bareDegree G w ≤ 8 + (if w ∈ P then 1 else 0) := by
    have hwH := (mem_inter.mp hw).2
    have hTop := c.highGrade w hwH
    have hNot10 : bareDegree G w ≠ 10 := fun h => by
      have := c.tenSpokes w hwH h
      have := hAtLeastFive w hw
      omega
    by_cases hwP : w ∈ P
    · simp only [hwP, if_true]
      omega
    · have hNot9 : bareDegree G w ≠ 9 := fun h => hwP (hPureHigh w hw h)
      simp only [hwP, if_false, add_zero]
      omega
  have hSum := sum_le_sum hCap
  rw [sum_add_distrib, sum_const, smul_eq_mul, hS6, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hSum
  have hEq : S.filter (· ∈ P) = B ∩ P := by
    ext w
    simp only [S, mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_filter.mp h.2).1⟩, h.2⟩⟩
  rw [hEq] at hSum
  have hRaw := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound B
  have hPart := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hPart
  change _ ≤ 5 * (B \ H).card + ∑ w ∈ S, bareDegree G w at hRaw
  omega

#print axioms SevenContext.grade_nine_five_pure_with_eight_seven
#print axioms SevenContext.grade_ten_spokes_le_three_with_eight_seven

end Erdos151.Order67.TwelveHighEleven
