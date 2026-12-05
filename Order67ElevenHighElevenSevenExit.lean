import Order67ElevenHighElevenLowSeven

/-! The final retained low-eight chain after the seven-spoke degree reductions. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.impossible_of_final_grade_bounds_of_indep_le_eleven (c : Context G H)
    (hAlpha : G.indepNum ≤ 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 3)
    (hTenCount : (H.filter fun v => bareDegree G v = 10).card ≤ 1)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hSeven : ∃ v ∈ H, spokes G H v = 7) : False := by
  obtain ⟨u, hu, hu7⟩ := hSeven
  let C := (lows H).filter (Bare G u)
  have hC7 : C.card = 7 := hu7
  have hCL : C ⊆ lows H := filter_subset _ _
  obtain ⟨J, hJL, hJ, hJSize, hLost⟩ :=
    c.low_seven_enlarges_of_indep_le_eleven hAlpha hSpokes hGrade hSum hu hu7
  change J.card = C.card + 1 at hJSize
  change (C \ J).card ≤ 1 at hLost
  have hJ8 : J.card = 8 := by omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hJ
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hWidth := low_chain_high_bound hJL hChain
  let R := C ∩ J
  have hRJ : R ⊆ J := inter_subset_right
  have hR6 : 6 ≤ R.card := by
    have hCut := card_sdiff_add_card_inter C J
    change (C \ J).card + R.card = C.card at hCut
    omega
  have hRetain := enlargement_chain_retains_lows hChain (empty_subset J) hRJ (by simp)
  simp at hRetain
  have hSub : R ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro v hv
    have hvC := (mem_inter.mp (mem_inter.mp hv).1).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2, (mem_sdiff.mp (hCL hvC)).2⟩,
      (mem_filter.mp hvC).2⟩
  have hQ : 6 - m ≤ bareContacts G (I \ H) u := by
    have h := card_le_card hSub
    change (R ∩ I).card ≤ bareContacts G (I \ H) u at h
    omega
  have hP : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have huI : u ∉ I := by
    intro huI
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (R ∩ I).card by omega)
    have hvC := (mem_inter.mp (mem_inter.mp hv).1).1
    have huv := (mem_filter.mp hvC).2.1
    exact hI huI (mem_inter.mp hv).2 huv.ne huv
  let S := I ∩ H
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  change effective G I + bareContacts G (I \ H) u + _ ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hRawSplit
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hExtra := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hLowPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHighPart : (H \ I).card + S.card = 11 := c.high_partition I
  change S.card ≤ 2 * m at hWidth
  have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree
    hI hLocal (empty_subset _) (by simp) (fun v _ => c.degree v)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h | h
  · simp [rankFloor, h] at hFloor
    have hCount : (S.filter fun v => bareDegree G v = 10).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ (show S ⊆ H from inter_subset_right))).trans hTenCount
    have hEach (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v ≤ 9 + if bareDegree G v = 10 then 1 else 0 := by
      have := hGrade v (mem_inter.mp hv).2
      split <;> omega
    have hSumRaw := sum_le_sum (s := S) hEach
    rw [sum_add_distrib, ← sum_filter] at hSumRaw
    have hCap : (∑ v ∈ S, bareDegree G v) ≤ 9 * S.card + 1 := by
      have hBound : (∑ v ∈ S, bareDegree G v) ≤
          9 * S.card + (S.filter fun v => bareDegree G v = 10).card := by
        simpa [Nat.mul_comm] using hSumRaw
      omega
    omega
  · simp [rankFloor, h] at hFloor
    have hEach (v : Fin 67) (hv : v ∈ S) : 2 * bareDegree G v + spokes G H v ≤ 23 := by
      have hvH := (mem_inter.mp hv).2
      have hb := hGrade v hvH
      have hc := hSpokes v hvH
      by_cases h10 : bareDegree G v = 10
      · have := hTenSpokes v hvH h10
        omega
      by_cases h9 : bareDegree G v = 9
      · have := hNoA v hvH h9
        have := hSum v hvH
        omega
      omega
    have hWeighted := sum_le_sum (s := S) hEach
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hWeighted
    omega
  · simp [rankFloor, h] at hFloor
    have hSpokeSum : (∑ v ∈ S, spokes G H v) ≤ 7 * S.card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := S) fun v hv => hSpokes v (mem_inter.mp hv).2)
    have hGradeSum := sum_le_sum (s := S) fun v hv => hSum v (mem_inter.mp hv).2
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hGradeSum
    omega

open Classical in
theorem Context.eleven_impossible_of_final_grade_bounds (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 3)
    (hTenCount : (H.filter fun v => bareDegree G v = 10).card ≤ 1)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hSeven : ∃ v ∈ H, spokes G H v = 7) : False :=
  c.impossible_of_final_grade_bounds_of_indep_le_eleven hAlpha.le hSpokes hGrade hSum
    hTenSpokes hTenCount hNoA hSeven

#print axioms Context.impossible_of_final_grade_bounds_of_indep_le_eleven
#print axioms Context.eleven_impossible_of_final_grade_bounds

end Erdos151.Order67.ElevenHighThirteen
