import Order67ElevenHighThirteenAfterNine

/-! A retained eight-spoke neighborhood has no additional ordinary neighbor
when there are at most six eight-spoke highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem sum_eight_spoke_exception {S : Finset (Fin 67)}
    {f : Fin 67 → Nat} {s t : Nat}
    (hEach : ∀ v ∈ S, f v ≤ s + if spokes G H v = 8 then t else 0) :
    (∑ v ∈ S, f v) ≤ s * S.card + t * (S.filter fun v => spokes G H v = 8).card := by
  classical
  have h := sum_le_sum (s := S) hEach
  rw [sum_add_distrib, ← sum_filter] at h
  simpa [Nat.mul_comm] using h

open Classical in
theorem Context.twelve_neighbors_are_low_spokes_of_few_eights (c : Context G H)
    (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hGrade : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 17)
    (hSmallGrade : ∀ v ∈ H, spokes G H v ≠ 8 → bareDegree G v + spokes G H v ≤ 16)
    (hFew : (H.filter fun v => spokes G H v = 8).card ≤ 6)
    {u y : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (huy : G.Adj u y) :
    y ∈ (lows H).filter (Bare G u) := by
  let C := (lows H).filter (Bare G u)
  let B := insert y C
  by_contra hyC
  have hC8 : C.card = 8 := hu8
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hyB : B.card = 9 := by
    change (insert y C).card = 9
    rw [card_insert_of_notMem (show y ∉ C from hyC), hC8]
  have hMiss (v : Fin 67) (hv : v ∈ C) : ¬ G.Adj y v := fun hyv =>
    (mem_filter.mp hv).2.2 ⟨y, huy.symm, hyv⟩
  have hB : G.IsIndepSet B := indep_insert_of_misses hC hMiss
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum
  have hBH : (B ∩ H).card ≤ 1 := by
    have hSub : B ∩ H ⊆ {y} := by
      intro v hv
      obtain ⟨hvB, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvB with rfl | hvC
      · exact mem_singleton_self _
      · exact False.elim ((mem_sdiff.mp (mem_filter.mp hvC).1).2 hvH)
    simpa using card_le_card hSub
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hCL : C ⊆ B := subset_insert _ _
  have hKeep := enlargement_chain_retains_lows hChain (empty_subset B) hCL (by simp)
  simp at hKeep
  have hContactSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro v hv
    obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
    obtain ⟨hvL, hvBare⟩ := mem_filter.mp hvC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp hvL).2⟩, hvBare⟩
  have hQ : 8 - m ≤ bareContacts G (I \ H) u :=
    (by simpa [hC8] using hKeep : 8 - m ≤ (C ∩ I).card).trans (card_le_card hContactSub)
  have huI : u ∉ I := by
    intro huI
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
    obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
    have huv := (mem_filter.mp hvC).2.1
    exact hI huI hvI huv.ne huv
  let A := H.filter fun v => spokes G H v = 8
  let S := I ∩ H
  let K := S.filter fun v => spokes G H v = 8
  let U := (H \ I).erase u
  let R := (A \ I).erase u
  have hK : K = I ∩ A := by
    ext v
    simp [K, A, S, and_assoc]
  have huA : u ∈ A := mem_filter.mpr ⟨hu, hu8⟩
  have huOmitA : u ∈ A \ I := mem_sdiff.mpr ⟨huA, huI⟩
  have hRcard : R.card + K.card + 1 = A.card := by
    have hCut := card_sdiff_add_card_inter A I
    rw [inter_comm A I, ← hK] at hCut
    have hErase := card_erase_of_mem huOmitA
    change R.card = (A \ I).card - 1 at hErase
    have hPos := card_pos.mpr ⟨u, huOmitA⟩
    omega
  have hRU : R ⊆ U := by
    intro v hv
    obtain ⟨hvNe, hvOut⟩ := mem_erase.mp hv
    obtain ⟨hvA, hvI⟩ := mem_sdiff.mp hvOut
    exact mem_erase.mpr ⟨hvNe, mem_sdiff.mpr ⟨(mem_filter.mp hvA).1, hvI⟩⟩
  have hCharge : R.card ≤ ∑ v ∈ U, (2 - bareContacts G S v) := by
    have hAt (v : Fin 67) (hv : v ∈ R) : 1 ≤ 2 - bareContacts G S v := by
      obtain ⟨hvH, hv8⟩ := mem_filter.mp (mem_sdiff.mp (mem_erase.mp hv).2).1
      have hAdd := hGrade v hvH
      have hSplit := bare_grade_spoke_split (G := G) (H := H) v
      have hCut : bareContacts G S v ≤ bareContacts G H v :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      omega
    have hCount := sum_le_sum (s := R) hAt
    simpa using hCount.trans (sum_le_sum_of_subset_of_nonneg hRU (fun _ _ _ => Nat.zero_le _))
  have hSpokeSum : (∑ v ∈ S, spokes G H v) ≤ 7 * S.card + K.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        spokes G H v ≤ 7 + if spokes G H v = 8 then 1 else 0 := by
      have := hSpokes v (mem_inter.mp hv).2
      split <;> omega
    simpa [K] using sum_eight_spoke_exception hAt
  have hGradeSum : (∑ v ∈ S, (bareDegree G v + spokes G H v)) ≤ 16 * S.card + K.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v + spokes G H v ≤ 16 + if spokes G H v = 8 then 1 else 0 := by
      have hvH := (mem_inter.mp hv).2
      split
      · exact hGrade v hvH
      · rename_i hne
        simpa using hSmallGrade v hvH hne
    simpa [K] using sum_eight_spoke_exception hAt
  rw [sum_add_distrib] at hGradeSum
  have hRawGrade : (∑ v ∈ S, (bareDegree G v + if spokes G H v = 8 then 3 else 0)) ≤
      12 * S.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v + (if spokes G H v = 8 then 3 else 0) ≤ 12 := by
      have hCap := bare_degree_le_independence_number G v
      have hAdd := hGrade v (mem_inter.mp hv).2
      split <;> omega
    simpa [Nat.mul_comm] using sum_le_sum (s := S) hAt
  rw [sum_add_distrib, ← sum_filter] at hRawGrade
  have hRawGrade' : (∑ v ∈ S, bareDegree G v) + 3 * K.card ≤ 12 * S.card := by
    simpa [K, Nat.mul_comm] using hRawGrade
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
  have hContacts := bareContacts_partition (G := G) (I := I) (H := H) u
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
  have hLowPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHighPart : (H \ I).card + S.card = 11 := c.high_partition I
  have hKwidth : K.card ≤ S.card := card_le_card (filter_subset _ _)
  change A.card ≤ 6 at hFew
  change S.card + _ ≤ _ at hWidth
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h | h | h
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    by_cases hk : K.card ≤ 2 <;> omega
  · simp [rankFloor, h] at hFloor
    by_cases hk : K.card ≤ 4 <;> omega
  · simp [rankFloor, h] at hFloor
    omega

#print axioms Context.twelve_neighbors_are_low_spokes_of_few_eights

end Erdos151.Order67.ElevenHighThirteen
