import Order67TwelveHighUpperLargeDegrees

/-! Refined crossing budgets after eight-spoke highs have at most one high bare contact. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def eightSpokeHighs (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) :
    Finset (Fin 67) := H.filter fun v => spokes G H v = 8

noncomputable def spokeDeficitSeven (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : ℕ :=
  ∑ v ∈ I ∩ H, (7 - spokes G H v)

theorem eight_spoke_highs_subset : eightSpokeHighs G H ⊆ H := filter_subset _ _

open Classical in
theorem selected_eight_spoke_highs (I : Finset (Fin 67)) :
    (I ∩ H).filter (fun v => spokes G H v = 8) = I ∩ eightSpokeHighs G H := by
  ext v
  simp [eightSpokeHighs, and_assoc]

open Classical in
private theorem Context.spoke_deficit_relation (c : Context G H) (I : Finset (Fin 67)) :
    spokeDeficit G H I + (I ∩ eightSpokeHighs G H).card = spokeDeficitSeven G H I + (I ∩ H).card := by
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
      (8 - spokes G H v) + (if spokes G H v = 8 then 1 else 0) = (7 - spokes G H v) + 1 := by
    have hCap := c.many.spokesCap v (mem_inter.mp hv).2
    split <;> omega
  have hSum := sum_congr rfl hEach
  simp only [sum_add_distrib] at hSum
  rw [← sum_filter, selected_eight_spoke_highs] at hSum
  simpa only [spokeDeficit, spokeDeficitSeven, sum_const, smul_eq_mul, mul_one] using hSum

open Classical in
theorem Context.eight_spoke_high_bare_contacts_le_one (c : Context G H)
    {v : Fin 67} (hv : v ∈ eightSpokeHighs G H) : bareContacts G H v ≤ 1 := by
  obtain ⟨hvH, hv8⟩ := mem_filter.mp hv
  have hGrade := c.eight_spoke_grade_le_nine hvH hv8
  have hCut := bareContacts_partition (G := G) (I := univ) (H := H) v
  rw [univ_inter] at hCut
  change spokes G H v + bareContacts G H v = bareDegree G v at hCut
  omega

open Classical in
private theorem Context.eight_spoke_shortage (c : Context G H) (I W : Finset (Fin 67)) :
    (W ∩ eightSpokeHighs G H).card ≤ ∑ v ∈ W, (2 - bareContacts G (I ∩ H) v) := by
  have hOne (v : Fin 67) (hv : v ∈ W ∩ eightSpokeHighs G H) :
      1 ≤ 2 - bareContacts G (I ∩ H) v := by
    have hSub : bareContacts G (I ∩ H) v ≤ bareContacts G H v :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    have := c.eight_spoke_high_bare_contacts_le_one (mem_inter.mp hv).2
    omega
  have hCount := sum_le_sum hOne
  rw [sum_const, smul_eq_mul, mul_one] at hCount
  exact hCount.trans (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.zero_le _))

open Classical in
theorem Context.refined_marked_budget_with_shortage (c : Context G H) {I : Finset (Fin 67)}
    {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I + markedShortage G H I u +
      bareRemainingExcess G H I u ≤ 5 * I.card + 24 + (I ∩ eightSpokeHighs G H).card := by
  have hBudget := bare_terminal_remaining_excess_cap hI (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2
    (fun v hv => c.many.lowGrade v (mem_sdiff.mp hv).2)
    (fun v hv => c.many.spokesCap v (mem_inter.mp hv).2) (floor := effective G I) le_rfl
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I + markedShortage G H I u +
    bareRemainingExcess G H I u ≤ 5 * I.card + (I ∩ H).card + 2 * H.card at hBudget
  rw [c.twelve] at hBudget
  have hDeficit := c.spoke_deficit_relation I
  omega

open Classical in
theorem Context.refined_marked_budget (c : Context G H) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + (eightSpokeHighs G H).card + spokeDeficitSeven G H I +
      bareRemainingExcess G H I u ≤ 5 * I.card + 24 + 2 * (I ∩ eightSpokeHighs G H).card +
        (if u ∈ eightSpokeHighs G H then 1 else 0) := by
  let A := eightSpokeHighs G H
  let W := (H \ I).erase u
  have hBudget := c.refined_marked_budget_with_shortage hI hu
  have hCount := c.eight_spoke_shortage I W
  change (W ∩ A).card ≤ markedShortage G H I u at hCount
  have hEq : W ∩ A = (A \ I).erase u := by
    ext v
    simp only [W, mem_inter, mem_erase, mem_sdiff]
    constructor
    · tauto
    · rintro ⟨hne, hva, hvI⟩
      exact ⟨⟨hne, eight_spoke_highs_subset hva, hvI⟩, hva⟩
  rw [hEq] at hCount
  have hPart := card_sdiff_add_card_inter A I
  rw [inter_comm A I] at hPart
  have hOmit : (A \ I).card ≤ ((A \ I).erase u).card + (if u ∈ A then 1 else 0) := by
    by_cases huA : u ∈ A
    · rw [if_pos huA, card_erase_add_one (mem_sdiff.mpr ⟨huA, (mem_sdiff.mp hu).2⟩)]
    · simp [huA]
  change effective G I + bareContacts G (I \ H) u + A.card + spokeDeficitSeven G H I +
    bareRemainingExcess G H I u ≤ 5 * I.card + 24 + 2 * (I ∩ A).card + (if u ∈ A then 1 else 0)
  change effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I + markedShortage G H I u +
    bareRemainingExcess G H I u ≤ 5 * I.card + 24 + (I ∩ A).card at hBudget
  omega

open Classical in
theorem Context.refined_unmarked_budget (c : Context G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) : effective G I + (eightSpokeHighs G H).card + spokeDeficitSeven G H I ≤
      5 * I.card + 24 + 2 * (I ∩ eightSpokeHighs G H).card := by
  let A := eightSpokeHighs G H
  let W := H \ I
  have hMark := bare_packing_marked_cap (H := H) (∅ : Finset (Fin 67)) hI
    (fun v hv => c.many.lowGrade v (mem_sdiff.mp hv).2)
  simp only [notMem_empty, if_false] at hMark
  rw [bareDegree_sum_eq_effective_add_excess hI] at hMark
  change effective G I + _ + (∑ v ∈ W, (2 - bareContacts G (I ∩ H) v)) ≤
    5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + 2 * W.card + _ at hMark
  have hSpoke : spokeDeficit G H I + ∑ v ∈ I ∩ H, spokes G H v = 8 * (I ∩ H).card := by
    unfold spokeDeficit
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun v hv => Nat.sub_add_cancel (c.many.spokesCap v (mem_inter.mp hv).2)).trans
      (by simp [Nat.mul_comm])
  have hDeficit := c.spoke_deficit_relation I
  change spokeDeficit G H I + (I ∩ A).card = spokeDeficitSeven G H I + (I ∩ H).card at hDeficit
  have hCount := c.eight_spoke_shortage I W
  have hEq : W ∩ A = A \ I := by
    ext v
    simp only [W, mem_inter, mem_sdiff]
    exact ⟨fun ⟨⟨_, hvI⟩, hvA⟩ => ⟨hvA, hvI⟩,
      fun ⟨hvA, hvI⟩ => ⟨⟨eight_spoke_highs_subset hvA, hvI⟩, hvA⟩⟩
  rw [hEq] at hCount
  have hAPart := card_sdiff_add_card_inter A I
  rw [inter_comm A I] at hAPart
  have hIPart := card_sdiff_add_card_inter I H
  have hHPart := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hHPart
  change W.card + (I ∩ H).card = 12 at hHPart
  change effective G I + A.card + spokeDeficitSeven G H I ≤ 5 * I.card + 24 + 2 * (I ∩ A).card
  omega

open Classical in
theorem Context.raw_budget_with_eight_credit (c : Context G H) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) + (I ∩ eightSpokeHighs G H).card ≤
      5 * I.card + 5 * (I ∩ H).card + spokeDeficitSeven G H I := by
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
      bareDegree G v + (if spokes G H v = 8 then 1 else 0) ≤ 10 + (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hCap := c.grade_add_spokes_le_seventeen hvH
    by_cases hv8 : spokes G H v = 8
    · have := c.eight_spoke_grade_le_nine hvH hv8
      rw [if_pos hv8]
      omega
    · simp only [if_neg hv8, add_zero]
      omega
  have hSum := sum_le_sum hEach
  simp only [sum_add_distrib] at hSum
  rw [← sum_filter, selected_eight_spoke_highs] at hSum
  simp only [sum_const, smul_eq_mul, mul_one] at hSum
  change (∑ v ∈ I ∩ H, bareDegree G v) + (I ∩ eightSpokeHighs G H).card ≤
    (I ∩ H).card * 10 + spokeDeficitSeven G H I at hSum
  have hRaw := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.raw_improved_deficit_budget (c : Context G H) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 4 * (I ∩ H).card + spokeDeficit G H I := by
  have hGrade := c.raw_budget_with_eight_credit I
  have hDeficit := c.spoke_deficit_relation I
  omega

open Classical in
theorem effective_add_center_excess_le_raw {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (huI : u ∉ I) :
    effective G I + (bareContacts G (I \ H) u - 2) ≤ ∑ v ∈ I, bareDegree G v := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hMono : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hOne := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  omega

open Classical in
theorem Context.no_local_ten_width_three_retaining_seven (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hLocal : OrdinaryLocal G I)
    (hWidth : (I ∩ H).card ≤ 3) (hRetain : 7 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 63 ≤ effective G I :=
    effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal hI10
  have hRaw := effective_add_center_excess_le_raw (H := H) hI huI
  have hCap := c.raw_budget_with_eight_credit I
  have hMark := c.refined_marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hEight : (I ∩ eightSpokeHighs G H).card ≤ (I ∩ H).card :=
    card_le_card (inter_subset_inter Subset.rfl eight_spoke_highs_subset)
  have hBit : (if u ∈ eightSpokeHighs G H then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  omega

open Classical in
theorem Context.no_local_eleven_width_five_retaining_six (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hLocal : OrdinaryLocal G I)
    (hWidth : (I ∩ H).card ≤ 5) (hRetain : 6 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
  have hRaw := effective_add_center_excess_le_raw (H := H) hI huI
  have hCap := c.raw_budget_with_eight_credit I
  have hMark := c.refined_marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hBit : (if u ∈ eightSpokeHighs G H then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  by_cases hSmall : (I ∩ eightSpokeHighs G H).card ≤ 3
  · omega
  · have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
        bareDegree G v + (if spokes G H v = 8 then 2 else 0) ≤ 11 := by
      have hvH := (mem_inter.mp hv).2
      by_cases hv8 : spokes G H v = 8
      · have := c.eight_spoke_grade_le_nine hvH hv8
        simp only [if_pos hv8]
        omega
      · have hvOut : v ∉ I ∩ eightSpokeHighs G H := fun h => hv8 (mem_filter.mp (mem_inter.mp h).2).2
        have hExtra : (insert v (I ∩ eightSpokeHighs G H)).card ≤ (I ∩ H).card :=
          card_le_card (insert_subset hv (inter_subset_inter Subset.rfl eight_spoke_highs_subset))
        rw [card_insert_of_notMem hvOut] at hExtra
        have hDeficit : 7 - spokes G H v ≤ spokeDeficitSeven G H I :=
          single_le_sum (s := I ∩ H) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) hv
        have hGrade := (bare_degree_le_independence_number G v).trans c.alpha
        by_cases hv13 : bareDegree G v = 13
        · have := c.grade_thirteen_spokes_le_three hvH hv13
          omega
        · by_cases hv12 : bareDegree G v = 12
          · have := c.grade_twelve_spokes_le_four hvH hv12
            omega
          · simp only [if_neg hv8, add_zero]
            omega
    have hSum := sum_le_sum hEach
    simp only [sum_add_distrib] at hSum
    rw [← sum_filter, selected_eight_spoke_highs] at hSum
    simp only [sum_const, smul_eq_mul] at hSum
    have hSplit := c.many.raw_partition_bound I
    have hPart := card_sdiff_add_card_inter I H
    omega

#print axioms Context.refined_marked_budget
#print axioms Context.refined_unmarked_budget
#print axioms Context.no_local_ten_width_three_retaining_seven
#print axioms Context.no_local_eleven_width_five_retaining_six

end Erdos151.Order67.TwelveHighUpper
