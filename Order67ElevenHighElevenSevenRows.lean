import Order67ElevenHighThirteenAfterNine

/-! Degree and maximum-row restrictions once the spoke count is at most seven. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.eleven_maximum_width_ge_six_of_grade_sum (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hSize : I.card = 11) :
    6 ≤ (I ∩ H).card := by
  let S := I ∩ H
  have hLocal := ordinary_local_of_maximum_independent hI (hSize.trans hAlpha.symm)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [rankFloor, hSize] at hFloor
  have hMark := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hRawSplit
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hSel := sum_le_sum (s := S) fun v hv => hSum v (mem_inter.mp hv).2
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSel
  have hLowPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHighPart : (H \ I).card + S.card = 11 := c.high_partition I
  change 6 ≤ S.card
  omega

open Classical in
theorem Context.eleven_at_least_three_seven_spoke_highs (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15) :
    3 ≤ (H.filter fun v => spokes G H v = 7).card := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hSize := hI.card_eq.trans hAlpha
  have hInd := hI.isIndepSet
  have hWidth := c.eleven_maximum_width_ge_six_of_grade_sum hAlpha hSum hInd hSize
  have hFloor := c.local_rank_floor hInd
    (ordinary_local_of_maximum_independent hInd hI.card_eq) (by omega) (by omega)
  simp [rankFloor, hSize] at hFloor
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
      spokes G H v ≤ 6 + if spokes G H v = 7 then 1 else 0 := by
    have := hSpokes v (mem_inter.mp hv).2
    split <;> omega
  have hSel := sum_le_sum (s := I ∩ H) hEach
  rw [sum_add_distrib, ← sum_filter] at hSel
  have hSelected : (∑ v ∈ I ∩ H, spokes G H v) ≤
      6 * (I ∩ H).card + ((I ∩ H).filter fun v => spokes G H v = 7).card := by
    simpa [Nat.mul_comm] using hSel
  have hCap := effective_sum_add_low_contacts_to_highs_le (H := H) hInd
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hCap
  have hChosen : ((I ∩ H).filter fun v => spokes G H v = 7).card ≤
      (H.filter fun v => spokes G H v = 7).card :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have hCut := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
theorem Context.eleven_low_independence_le_eight_of_grade_sum (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hLow : J ⊆ lows H) : J.card ≤ 8 := by
  by_contra! hLarge
  obtain ⟨C, hCJ, hC9⟩ := exists_subset_card_eq (show 9 ≤ J.card by omega)
  have hC := hJ.mono (coe_subset.mpr hCJ)
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hWidth := low_chain_high_bound (hCJ.trans hLow) hChain
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hRawCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hRawCap
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCut := card_sdiff_add_card_inter I H
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h | h
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · have := c.eleven_maximum_width_ge_six_of_grade_sum hAlpha hSum hI h
    omega

open Classical in
theorem Context.eleven_grade_ten_spokes_le_four_of_grade_sum (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 10) : spokes G H u ≤ 4 := by
  by_contra! hLarge
  have hCap := hSum u hu
  have hC : spokes G H u = 5 := by omega
  let B := univ.filter (Bare G u)
  have hB : B.card = 10 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hEq : B ∩ H = H.filter (Bare G u) := by ext v; simp [B, and_comm]
  rw [hEq] at hWidth
  change (I ∩ H).card + _ ≤ bareContacts G H u + 2 * m at hWidth
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hBudget := c.bare_chain_raw_add_spoke_budget (s := 15) hu hI hChain
    (by omega) (fun v hv => hSum v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hCases : I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h <;> simp [rankFloor, h] at hFloor <;> omega

open Classical in
theorem Context.eleven_grade_ten_highs_miss_maximum_of_grade_sum (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hSize : I.card = 11)
    {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 10) : u ∉ I := by
  intro huI
  have hSpoke := c.eleven_grade_ten_spokes_le_four_of_grade_sum hAlpha hSum hu hGrade
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hSub : H.filter (Bare G u) ⊆ H \ I := by
    intro v hv
    obtain ⟨hvH, huv⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hvH, fun hvI => hI huI hvI huv.1.ne huv.1⟩
  have hOut : bareContacts G H u ≤ (H \ I).card := card_le_card hSub
  have hHigh := c.high_partition I
  have hWidth := c.eleven_maximum_width_ge_six_of_grade_sum hAlpha hSum hI hSize
  omega

#print axioms Context.eleven_low_independence_le_eight_of_grade_sum
#print axioms Context.eleven_at_least_three_seven_spoke_highs
#print axioms Context.eleven_grade_ten_highs_miss_maximum_of_grade_sum

end Erdos151.Order67.ElevenHighThirteen
