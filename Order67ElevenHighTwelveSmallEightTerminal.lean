import Order67ElevenHighThirteenAfterNine

/-! Close independence twelve from a bare low eight after the sharper isolated grade cap. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.impossible_of_few_isolated_eights_and_low_grade_sum
    (c : Context G H) (hAlpha : G.indepNum ≤ 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hGrade8 : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v = 8)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSum : ∀ v ∈ H, spokes G H v ≠ 8 → bareDegree G v + spokes G H v ≤ 15)
    (hFew : (H.filter fun v => spokes G H v = 8).card ≤ 6)
    (hMany : 1 ≤ (H.filter fun v => spokes G H v = 8).card) : False := by
  let A := H.filter fun v => spokes G H v = 8
  change A.card ≤ 6 at hFew
  change 1 ≤ A.card at hMany
  obtain ⟨u, huA⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨hu, hu8⟩ := mem_filter.mp huA
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  obtain ⟨huI, hRetain⟩ := retained_center_contact hOld hI hChain (by omega)
  have hKept : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro v hv
    obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp (hCL hvC)).2⟩, hOld v hvC⟩
  have hQ : 8 - m ≤ bareContacts G (I \ H) u := by
    have hCcut := card_sdiff_add_card_inter C I
    have h := card_le_card hKept
    change (C ∩ I).card ≤ bareContacts G (I \ H) u at h
    omega
  let S := I ∩ H
  let K := S.filter fun v => spokes G H v = 8
  let U := (H \ I).erase u
  let R := (A \ I).erase u
  have huAout : u ∈ A \ I := mem_sdiff.mpr ⟨huA, huI⟩
  have hK : K = I ∩ A := by
    ext v
    simp [K, A, S, and_assoc]
  have hRcard : R.card + K.card + 1 = A.card := by
    have hCut := card_sdiff_add_card_inter A I
    rw [inter_comm A I, ← hK] at hCut
    have hErase := card_erase_of_mem huAout
    change R.card = (A \ I).card - 1 at hErase
    have hPos := card_pos.mpr ⟨u, huAout⟩
    omega
  have hRU : R ⊆ U := by
    intro v hv
    obtain ⟨hvNe, hvOut⟩ := mem_erase.mp hv
    obtain ⟨hvA, hvI⟩ := mem_sdiff.mp hvOut
    exact mem_erase.mpr ⟨hvNe, mem_sdiff.mpr ⟨(mem_filter.mp hvA).1, hvI⟩⟩
  have hCharge : 2 * R.card ≤ ∑ v ∈ U, (2 - bareContacts G S v) := by
    have hAt (v : Fin 67) (hv : v ∈ R) : 2 ≤ 2 - bareContacts G S v := by
      obtain ⟨hvH, hv8⟩ := mem_filter.mp (mem_sdiff.mp (mem_erase.mp hv).2).1
      have hEmpty : S.filter (Bare G v) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun w hw =>
          hIsolated v hvH hv8 w (mem_inter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2
      simp [bareContacts, hEmpty]
    have hCount := sum_le_sum (s := R) hAt
    simpa [Nat.mul_comm] using
      hCount.trans (sum_le_sum_of_subset_of_nonneg hRU (fun _ _ _ => Nat.zero_le _))
  have hSpokeSum : (∑ v ∈ S, spokes G H v) ≤ 7 * S.card + K.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        spokes G H v ≤ 7 + if spokes G H v = 8 then 1 else 0 := by
      have := hSpokes v (mem_inter.mp hv).2
      split <;> omega
    have h := sum_le_sum (s := S) hAt
    rw [sum_add_distrib, ← sum_filter] at h
    simpa [K, Nat.mul_comm] using h
  have hGradeSum : (∑ v ∈ S, (bareDegree G v + spokes G H v)) ≤ 15 * S.card + K.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v + spokes G H v ≤ 15 + if spokes G H v = 8 then 1 else 0 := by
      have hvH := (mem_inter.mp hv).2
      by_cases hv8 : spokes G H v = 8
      · simp [hv8, hGrade8 v hvH hv8]
      · simpa [hv8] using hSum v hvH hv8
    have h := sum_le_sum (s := S) hAt
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at h
    simpa [K, sum_add_distrib, Nat.mul_comm] using h
  rw [sum_add_distrib] at hGradeSum
  have hRawGrade' : (∑ v ∈ S, bareDegree G v) + 2 * K.card ≤ 10 * S.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v + (if spokes G H v = 8 then 2 else 0) ≤ 10 := by
      have hvH := (mem_inter.mp hv).2
      by_cases hv8 : spokes G H v = 8
      · simp [hv8, hGrade8 v hvH hv8]
      · simpa [hv8] using hGrade v hvH
    have h := sum_le_sum (s := S) hAt
    rw [sum_add_distrib, ← sum_filter] at h
    simpa [K, Nat.mul_comm] using h
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  change effective G I + bareContacts G (I \ H) u +
      (∑ v ∈ U, (2 - bareContacts G S v)) ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hRawSplit
  have hRawEq := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRawEq
  have hExtra := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
  have hLowPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHighPart : (H \ I).card + S.card = 11 := c.high_partition I
  have hWidth : S.card ≤ 2 * m := low_chain_high_bound hCL hChain
  have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree
    hI hLocal (empty_subset _) (by simp) (fun v _ => c.degree v)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h | h | h
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    by_cases hk : K.card ≤ 1 <;> omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega

open Classical in
theorem Context.twelve_impossible_of_few_isolated_eights_and_low_grade_sum
    (c : Context G H) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hGrade8 : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v = 8)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSum : ∀ v ∈ H, spokes G H v ≠ 8 → bareDegree G v + spokes G H v ≤ 15)
    (hFew : (H.filter fun v => spokes G H v = 8).card ≤ 6)
    (hMany : 2 ≤ (H.filter fun v => spokes G H v = 8).card) : False :=
  c.impossible_of_few_isolated_eights_and_low_grade_sum hAlpha.le hSpokes hIsolated
    hGrade8 hGrade hSum hFew ((by decide : 1 ≤ 2).trans hMany)

#print axioms Context.impossible_of_few_isolated_eights_and_low_grade_sum
#print axioms Context.twelve_impossible_of_few_isolated_eights_and_low_grade_sum

end Erdos151.Order67.ElevenHighThirteen
