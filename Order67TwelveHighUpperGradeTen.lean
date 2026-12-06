import Order67TwelveHighUpperRetained

/-! The final grade-eleven exclusions when six eight-spoke highs are present. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective step_high_bound)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.grade_eleven_spokes_ge_six (c : Context G H) (hSix : 6 ≤ (eightSpokeHighs G H).card)
    {u : Fin 67} (hu : u ∈ H) (hu11 : bareDegree G u = 11) : 6 ≤ spokes G H u := by
  by_contra! hSmall
  let I := bareRow G u
  let A := eightSpokeHighs G H
  have hI : G.IsIndepSet I := bare_row_independent u
  have hI11 : I.card = 11 := (bare_row_card u).trans hu11
  have hEmpty : I ∩ A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvI, hvA⟩ := mem_inter.mp hv
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hvA
    have := c.eight_spoke_neighbor_has_six_spokes hSix hvH hu hv8 (mem_filter.mp hvI).2.1.symm
    omega
  have hZero : (I ∩ A).card = 0 := by simp [hEmpty]
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hIJ⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ12 : J.card = 12 := hIJ.size.trans (by rw [hI11])
    have hJEights := step_high_bound (H := A) hIJ
    have hJLocal : OrdinaryLocal G J := by
      by_contra hJNot
      obtain ⟨K, hK, hJK⟩ := exists_ordinary_enlargement_step hJ hJNot
      have hK13 : K.card = 13 := hJK.size.trans (by rw [hJ12])
      have hKEights := step_high_bound (H := A) hJK
      have hNeed := c.thirteen_has_six_eight_spokes hK hK13
      rw [selected_eight_spoke_highs] at hNeed
      change 6 ≤ (K ∩ A).card at hNeed
      omega
    have hFloor : 84 ≤ effective G J :=
      effective_floor_at_local_twelve c.many.fourFree c.many.no14 hJ hJLocal hJ12
    have hCap := c.refined_unmarked_budget hJ
    change effective G J + A.card + spokeDeficitSeven G H J ≤ 5 * J.card + 24 + 2 * (J ∩ A).card at hCap
    change 6 ≤ A.card at hSix
    omega
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
  have hCap := c.refined_unmarked_budget hI
  change effective G I + A.card + spokeDeficitSeven G H I ≤ 5 * I.card + 24 + 2 * (I ∩ A).card at hCap
  change 6 ≤ A.card at hSix
  omega

open Classical in
theorem Context.no_grade_eleven_six_spokes (c : Context G H) (hSix : 6 ≤ (eightSpokeHighs G H).card)
    {u : Fin 67} (hu : u ∈ H) (hu11 : bareDegree G u = 11) (hu6 : spokes G H u = 6) : False := by
  let I := bareRow G u
  let S := I ∩ H
  let A := eightSpokeHighs G H
  let W := (H \ I).erase u
  have hI : G.IsIndepSet I := bare_row_independent u
  have huI : u ∉ I := fun h => G.irrefl (mem_filter.mp h).2.1
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have huA : u ∉ A := fun h => by have := (mem_filter.mp h).2; omega
  have hI11 : I.card = 11 := (bare_row_card u).trans hu11
  have hS5 : S.card = 5 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = _ at hCut
    omega
  have hQ : bareContacts G (I \ H) u = 6 := by
    have hOld (v : Fin 67) (hv : v ∈ I \ H) : Bare G u v := (mem_filter.mp (mem_sdiff.mp hv).1).2
    change ((I \ H).filter (Bare G u)).card = _
    rw [filter_eq_self.mpr hOld]
    have hCut := card_sdiff_add_card_inter I H
    change (I \ H).card + S.card = I.card at hCut
    omega
  have hNo : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 74 ≤ effective G I :=
      effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
    have hRefined := c.refined_marked_budget hI huOut
    change effective G I + bareContacts G (I \ H) u + A.card + spokeDeficitSeven G H I +
      bareRemainingExcess G H I u ≤ 5 * I.card + 24 + 2 * (I ∩ A).card +
        (if u ∈ A then 1 else 0) at hRefined
    rw [if_neg huA] at hRefined
    change 6 ≤ A.card at hSix
    have hK : 4 ≤ (I ∩ A).card := by omega
    have hSACut : (S \ A).card + (I ∩ A).card = S.card := by
      have hEq : S ∩ A = I ∩ A := by
        ext v
        exact ⟨fun h => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1, (mem_inter.mp h).2⟩,
          fun h => mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h).1,
            eight_spoke_highs_subset (mem_inter.mp h).2⟩, (mem_inter.mp h).2⟩⟩
      simpa only [hEq] using card_sdiff_add_card_inter S A
    have hW6 : W.card = 6 := by
      have hCount := card_sdiff_add_card_inter H I
      rw [inter_comm H I, c.twelve] at hCount
      change (H \ I).card + S.card = 12 at hCount
      change ((H \ I).erase u).card = 6
      rw [card_erase_of_mem huOut]
      omega
    have hZero (v : Fin 67) (hv : v ∈ S) (hvA : v ∈ A) : bareContacts G W v = 0 := by
      have huv := (mem_filter.mp (mem_inter.mp hv).1).2
      have hvu : Bare G v u :=
        ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
      have hSub : insert u (W.filter (Bare G v)) ⊆ H.filter (Bare G v) :=
        insert_subset (mem_filter.mpr ⟨hu, hvu⟩)
          (filter_subset_filter _ ((erase_subset _ _).trans sdiff_subset))
      have hLe := card_le_card hSub
      rw [card_insert_of_notMem (fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl)] at hLe
      change bareContacts G W v + 1 ≤ bareContacts G H v at hLe
      have := c.eight_spoke_high_bare_contacts_le_one hvA
      omega
    have hSupply : (∑ v ∈ S, bareContacts G W v) ≤ 6 := by
      have hEq : (∑ v ∈ S \ A, bareContacts G W v) = ∑ v ∈ S, bareContacts G W v := by
        apply sum_subset sdiff_subset
        intro v hv hOut
        exact hZero v hv (by by_contra hNot; exact hOut (mem_sdiff.mpr ⟨hv, hNot⟩))
      have hBound (v : Fin 67) (_ : v ∈ S \ A) : bareContacts G W v ≤ 6 := by
        rw [← hW6]
        exact card_le_card (filter_subset _ _)
      have hSum := sum_le_sum hBound
      rw [hEq, sum_const, smul_eq_mul] at hSum
      omega
    have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S W
    rw [sum_bareContacts_comm W S, hW6] at hDemand
    change (∑ v ∈ S, bareContacts G W v) + markedShortage G H I u = _ at hDemand
    have hMark := c.marked_budget hI huOut
    change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I + markedShortage G H I u ≤
      5 * I.card + 24 + S.card at hMark
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
  have hJ12 : J.card = 12 := hStep.size.trans (by rw [hI11])
  have hWidth := step_high_bound (H := H) hStep
  change (J ∩ H).card ≤ S.card + 2 at hWidth
  have hKeep := low_contacts_drop_at_most_one (H := H) u hStep
  obtain ⟨hLocal, hJ7, hBudget⟩ := c.twelve_width_seven_retaining_five hu hJ hJ12 (by omega) (by omega)
  have hFloor : 84 ≤ effective G J :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hJ hLocal hJ12
  have hChain : EnlargementChain (bareRow G u) J 1 := .step hStep.size hStep.lost (.refl J)
  have hRaw := (c.many.bare_chain_budgets hu hJ hChain (by omega)).2
  have hCap := c.raw_improved_deficit_budget J
  omega

open Classical in
theorem Context.grade_le_ten_of_six_eights (c : Context G H) (hSix : 6 ≤ (eightSpokeHighs G H).card)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 10 := by
  by_contra! hBig
  have hu11 : bareDegree G u = 11 := by have := c.grade_le_eleven_of_six_eights hSix hu; omega
  have hu6 : spokes G H u = 6 := by
    have := c.grade_eleven_spokes_ge_six hSix hu hu11
    have := c.grade_add_spokes_le_seventeen hu
    omega
  exact c.no_grade_eleven_six_spokes hSix hu hu11 hu6

open Classical in
private theorem Context.raw_budget_of_grade_ten (c : Context G H) (hSix : 6 ≤ (eightSpokeHighs G H).card)
    (I : Finset (Fin 67)) : (∑ v ∈ I, bareDegree G v) + (I ∩ eightSpokeHighs G H).card ≤
      5 * I.card + 5 * (I ∩ H).card := by
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
      bareDegree G v + (if spokes G H v = 8 then 1 else 0) ≤ 10 := by
    have hvH := (mem_inter.mp hv).2
    by_cases hv8 : spokes G H v = 8
    · have := c.eight_spoke_grade_le_nine hvH hv8
      rw [if_pos hv8]
      omega
    · simpa [hv8] using c.grade_le_ten_of_six_eights hSix hvH
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, ← sum_filter, selected_eight_spoke_highs] at hSum
  simp only [sum_const, smul_eq_mul, mul_one] at hSum
  have hRaw := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.thirteen_width_eight_of_six_eights (c : Context G H) (hSix : 6 ≤ (eightSpokeHighs G H).card)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) : 8 ≤ (I ∩ H).card := by
  have hNeed := c.thirteen_has_six_eight_spokes hI hI13
  rw [selected_eight_spoke_highs] at hNeed
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen c.many.no14 hI hI13
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := c.raw_budget_of_grade_ten hSix I
  omega

open Classical in
theorem Context.seven_spoke_grade_le_nine_of_six_eights (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) :
    bareDegree G u ≤ 9 := by
  by_contra! hBig
  have hu10 : bareDegree G u = 10 := by have := c.grade_le_ten_of_six_eights hSix hu; omega
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB10 : B.card = 10 := (bare_row_card u).trans hu10
  have hBWidth : (B ∩ H).card = 3 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = _ at hCut
    omega
  have hBKeep : bareContacts G (B \ H) u = 7 := by
    have hOld (v : Fin 67) (hv : v ∈ B \ H) : Bare G u v := (mem_filter.mp (mem_sdiff.mp hv).1).2
    change ((B \ H).filter (Bare G u)).card = _
    rw [filter_eq_self.mpr hOld]
    have := card_sdiff_add_card_inter B H
    omega
  have hBNo : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 63 ≤ effective G B :=
      effective_floor_at_local_ten c.many.fourFree c.many.no14 hB hLocal hB10
    have hRaw := (c.many.bare_chain_budgets (I := B) hu hB (.refl B) (by omega)).2
    have hCap := c.raw_budget_of_grade_ten hSix B
    omega
  obtain ⟨J, hJ, hBJ⟩ := exists_ordinary_enlargement_step hB hBNo
  have hJ11 : J.card = 11 := hBJ.size.trans (by rw [hB10])
  have hJWidth := step_high_bound (H := H) hBJ
  have hJKeep := low_contacts_drop_at_most_one (H := H) u hBJ
  have hJNo : ¬ OrdinaryLocal G J := fun hLocal =>
    c.no_local_eleven_width_five_retaining_six hSix hu hJ hJ11 hLocal (by omega) (by omega)
  obtain ⟨I, hI, hJI⟩ := exists_ordinary_enlargement_step hJ hJNo
  have hI12 : I.card = 12 := hJI.size.trans (by rw [hJ11])
  have hIWidth := step_high_bound (H := H) hJI
  have hIKeep := low_contacts_drop_at_most_one (H := H) u hJI
  obtain ⟨hLocal, hI7, hBudget⟩ := c.twelve_width_seven_retaining_five hu hI hI12 (by omega) (by omega)
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hChain : EnlargementChain (bareRow G u) I 2 :=
    .step hBJ.size hBJ.lost (.step hJI.size hJI.lost (.refl I))
  have hRaw := (c.many.bare_chain_budgets hu hI hChain (by omega)).2
  have hCap := c.raw_improved_deficit_budget I
  have hShort : markedShortage G H I u = 0 := by omega
  have hAll : eightSpokeHighs G H ⊆ I := by
    intro v hv
    by_contra hvI
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hv
    have hne : v ≠ u := fun h => by rw [h, hu7] at hv8; omega
    have hvW : v ∈ (H \ I).erase u := mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hvH, hvI⟩⟩
    have hOne := single_le_sum (s := (H \ I).erase u) (f := fun w => 2 - bareContacts G (I ∩ H) w)
      (fun _ _ => Nat.zero_le _) hvW
    change _ ≤ markedShortage G H I u at hOne
    have hSub : bareContacts G (I ∩ H) v ≤ bareContacts G H v :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    have := c.eight_spoke_high_bare_contacts_le_one hv
    omega
  have hAtLeast : 6 ≤ (I ∩ eightSpokeHighs G H).card := hSix.trans
    (card_le_card fun v hv => mem_inter.mpr ⟨hAll hv, hv⟩)
  have hSharp := c.raw_budget_of_grade_ten hSix I
  omega

#print axioms Context.grade_le_ten_of_six_eights
#print axioms Context.thirteen_width_eight_of_six_eights
#print axioms Context.seven_spoke_grade_le_nine_of_six_eights

end Erdos151.Order67.TwelveHighUpper
