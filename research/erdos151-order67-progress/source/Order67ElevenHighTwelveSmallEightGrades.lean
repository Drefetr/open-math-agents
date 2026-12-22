import Order67ElevenHighThirteenInitial

/-! Grade restrictions with few eight-spoke highs at independence twelve. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem chosen_eight_spoke_sum_le {I : Finset (Fin 67)}
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) :
    (∑ v ∈ I ∩ H, spokes G H v) ≤
      7 * (I ∩ H).card + (I ∩ H.filter (fun v => spokes G H v = 8)).card := by
  have hCap (v : Fin 67) (hv : v ∈ I ∩ H) :
      spokes G H v ≤ 7 + if spokes G H v = 8 then 1 else 0 := by
    have h := hSpokes v (mem_inter.mp hv).2
    split <;> omega
  have hSum := sum_le_sum (s := I ∩ H) hCap
  rw [sum_add_distrib, ← sum_filter] at hSum
  have hEq : (I ∩ H).filter (fun v => spokes G H v = 8) =
      I ∩ H.filter (fun v => spokes G H v = 8) := by
    ext v
    simp [and_assoc]
  simpa [hEq, Nat.mul_comm] using hSum

open Classical in
/-- Omitting a non-eight-spoke high charges one unit for each omitted
eight-spoke high, since each has at most one bare high neighbor. -/
theorem Context.twelve_non_eight_refined_budget (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 17)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) {u : Fin 67}
    (hu : u ∈ H \ I) (huNot : spokes G H u ≠ 8) :
    effective G I + bareContacts G (I \ H) u + (H.filter (fun v => spokes G H v = 8)).card ≤
      5 * I.card + 22 + 2 * (I ∩ H.filter (fun v => spokes G H v = 8)).card := by
  let A := H.filter (fun v => spokes G H v = 8)
  let S := I ∩ H
  let U := (H \ I).erase u
  let D := U ∩ A
  have huNotA : u ∉ A := by simp [A, huNot]
  have hAll : D ∪ (I ∩ A) = A := by
    ext v
    have hH : v ∈ A → v ∈ H := fun ha => (mem_filter.mp ha).1
    have huI := (mem_sdiff.mp hu).2
    change v ∈ ((H \ I).erase u ∩ A) ∪ (I ∩ A) ↔ v ∈ A
    simp only [mem_union, mem_inter, mem_erase, mem_sdiff]
    by_cases hv : v = u
    · subst v
      simp [huI, huNotA]
    · by_cases ha : v ∈ A
      · simp [hv, ha, hH ha]
        tauto
      · simp [ha]
  have hDisj : Disjoint D (I ∩ A) := disjoint_left.mpr fun v hv hw =>
    (mem_sdiff.mp (mem_erase.mp (mem_inter.mp hv).1).2).2 (mem_inter.mp hw).1
  have hPartition := card_union_of_disjoint hDisj
  rw [hAll] at hPartition
  have hShort (v : Fin 67) (hv : v ∈ D) : 1 ≤ 2 - bareContacts G S v := by
    obtain ⟨hvH, hv8⟩ := mem_filter.mp (mem_inter.mp hv).2
    have hGrade := hSum v hvH
    have hSplit : bareDegree G v = spokes G H v + bareContacts G H v := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) v).symm
    have hCut : bareContacts G S v ≤ bareContacts G H v :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  have hCharge : D.card ≤ ∑ v ∈ U, (2 - bareContacts G S v) := by
    have hBound := sum_le_sum (s := D) hShort
    have hSub := sum_le_sum_of_subset_of_nonneg (f := fun v => 2 - bareContacts G S v)
      (show D ⊆ U from inter_subset_left) (fun _ _ _ => Nat.zero_le _)
    simpa using hBound.trans hSub
  have hMark := c.marked_spoke_budget hI hu
  change effective G I + bareContacts G (I \ H) u + (∑ v ∈ U, (2 - bareContacts G S v)) ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hSpokeSum := chosen_eight_spoke_sum_le (I := I) hSpokes
  change (∑ v ∈ S, spokes G H v) ≤ 7 * S.card + (I ∩ A).card at hSpokeSum
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  change (I \ H).card + S.card = I.card at hLow
  change (H \ I).card + S.card = 11 at hHigh
  change effective G I + bareContacts G (I \ H) u + A.card ≤
    5 * I.card + 22 + 2 * (I ∩ A).card
  omega

open Classical in
/-- A grade-twelve high has at most a−2 low spokes, where a counts
the eight-spoke highs. -/
theorem Context.twelve_grade_twelve_spokes_bound_by_eights (c : Context G H)
    (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 17)
    {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 12) :
    spokes G H u + 2 ≤ (H.filter (fun v => spokes G H v = 8)).card := by
  let B := univ.filter (Bare G u)
  have hB : B.card = 12 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have huNot : spokes G H u ≠ 8 := by
    have := hSum u hu
    omega
  have hBudget := c.twelve_non_eight_refined_budget hSpokes hSum hInd
    (mem_sdiff.mpr ⟨hu, huB⟩) huNot
  have hContact : bareContacts G (B \ H) u = spokes G H u := by
    have hEq : B \ H = (lows H).filter (Bare G u) := by
      ext x
      simp [B, lows]
      tauto
    rw [hEq]
    change (((lows H).filter (Bare G u)).filter (Bare G u)).card = _
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)]
    rfl
  have hChosen : (B ∩ H.filter (fun v => spokes G H v = 8)).card ≤
      (H.filter (fun v => spokes G H v = 8)).card := card_le_card inter_subset_right
  have hLocal := ordinary_local_of_maximum_independent hInd (hB.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hInd hLocal hB
  change 84 ≤ effective G B at hFloor
  rw [hB, hContact] at hBudget
  omega

open Classical in
/-- With at most six eight-spoke highs, a maximum twelve retains at most
four bare lows at any non-eight-spoke high. -/
theorem Context.twelve_non_eight_max_retains_le_four (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 17)
    (hFew : (H.filter (fun v => spokes G H v = 8)).card ≤ 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) (huNot : spokes G H u ≠ 8) :
    bareContacts G (I \ H) u ≤ 4 := by
  have hBudget := c.twelve_non_eight_refined_budget hSpokes hSum hI
    (mem_sdiff.mpr ⟨hu, huI⟩) huNot
  have hChosen : (I ∩ H.filter (fun v => spokes G H v = 8)).card ≤
      (H.filter (fun v => spokes G H v = 8)).card := card_le_card inter_subset_right
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  change 84 ≤ effective G I at hFloor
  omega

open Classical in
/-- Under b+c≤17, an eleven-row with at most five highs cannot retain
six bare lows of a non-eight-spoke center. -/
theorem Context.twelve_non_eight_eleven_retaining_six_impossible (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 17)
    (hFew : (H.filter (fun v => spokes G H v = 8)).card ≤ 6)
    {C I : Finset (Fin 67)} {u : Fin 67}
    (hu : u ∈ H) (huNot : spokes G H u ≠ 8) (hCLow : C ⊆ lows H)
    (hOld : ∀ v ∈ C, Bare G u v) (hI : G.IsIndepSet I)
    (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 5)
    (hKeep : 6 ≤ (C ∩ I).card) : False := by
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := by
    intro huI
    have huw := hOld w (mem_inter.mp hw).1
    exact hI huI (mem_inter.mp hw).2 huw.1.ne huw.1
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ12 : J.card = 12 := by have := hStep.size; omega
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hLoss : ((C ∩ I) \ J).card ≤ 1 := by
      apply (card_le_card ?_).trans hStep.lost
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
    have hRetain : 5 ≤ (C ∩ J).card := by
      have hKeep' := card_sdiff_add_card_inter (C ∩ I) J
      have hSub : (C ∩ I) ∩ J ⊆ C ∩ J := by
        intro v hv
        exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1, (mem_inter.mp hv).2⟩
      have h := card_le_card hSub
      omega
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (C ∩ J).card by omega)
    have huJ : u ∉ J := by
      intro huJ
      have huz := hOld z (mem_inter.mp hz).1
      exact hJ huJ (mem_inter.mp hz).2 huz.1.ne huz.1
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro v hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,
        (mem_sdiff.mp (hCLow (mem_inter.mp hv).1)).2⟩, hOld v (mem_inter.mp hv).1⟩
    have hHit := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G (J \ H) u at hHit
    have hBound := c.twelve_non_eight_max_retains_le_four hAlpha hSpokes hSum hFew
      hJ hJ12 hu huJ huNot
    omega
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change 74 ≤ effective G I at hFloor
  have hContact : 6 ≤ bareContacts G (I \ H) u := by
    apply hKeep.trans
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,
      (mem_sdiff.mp (hCLow (mem_inter.mp hv).1)).2⟩, hOld v (mem_inter.mp hv).1⟩
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hGradeSum := sum_le_sum (s := I ∩ H)
    (fun v hv => hSum v (mem_inter.mp hv).2)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hGradeSum
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I \ H)
      (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  have hDiff : I \ (I ∩ H) = I \ H := by ext v; simp
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [hDiff] at hSplit
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCenter := single_le_sum (f := fun z => bareContacts G I z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hContactAll : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
/-- A grade-eleven high has at most five low spokes. -/
theorem Context.twelve_grade_eleven_spokes_le_five_of_few_eights (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 17)
    (hFew : (H.filter (fun v => spokes G H v = 8)).card ≤ 6)
    {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 11) :
    spokes G H u ≤ 5 := by
  by_contra! hLarge
  have hC6 : spokes G H u = 6 := by have := hSum u hu; omega
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = 11 := hGrade
  have hC : C.card = 6 := hC6
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hPart := card_sdiff_add_card_inter B H
  have hDiff : B \ H = C := by ext x; simp [B, C, lows]; tauto
  rw [hDiff, hC, hB] at hPart
  have hKeep : 6 ≤ (C ∩ B).card := by rw [inter_eq_left.mpr hCB, hC]
  exact c.twelve_non_eight_eleven_retaining_six_impossible hAlpha hSpokes hSum hFew
    hu (by omega) hCLow hOld hInd hB (by omega) hKeep

open Classical in
/-- A seven-spoke high has bare grade at most nine. -/
theorem Context.twelve_seven_spokes_grade_le_nine_of_few_eights (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 17)
    (hFew : (H.filter (fun v => spokes G H v = 8)).card ≤ 6)
    {u : Fin 67} (hu : u ∈ H) (hSeven : spokes G H u = 7) :
    bareDegree G u ≤ 9 := by
  by_contra! hLarge
  have hGrade : bareDegree G u = 10 := by have := hSum u hu; omega
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = 10 := hGrade
  have hC : C.card = 7 := hSeven
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hPart := card_sdiff_add_card_inter B H
  have hDiff : B \ H = C := by ext x; simp [B, C, lows]; tauto
  rw [hDiff, hC, hB] at hPart
  have hWidth : (B ∩ H).card = 3 := by omega
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hInd hNot
    have hI11 : I.card = 11 := by have := hStep.size; omega
    have hHigh := step_high_bound (H := H) hStep
    have hLoss : ((C ∩ B) \ I).card ≤ 1 := by
      apply (card_le_card ?_).trans hStep.lost
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
    have hKeep : 6 ≤ (C ∩ I).card := by
      have hKeep' := card_sdiff_add_card_inter (C ∩ B) I
      have hSub : (C ∩ B) ∩ I ⊆ C ∩ I := by
        intro v hv
        exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1, (mem_inter.mp hv).2⟩
      have h := card_le_card hSub
      rw [inter_eq_left.mpr hCB] at hLoss hKeep'
      rw [hC] at hKeep'
      omega
    exact c.twelve_non_eight_eleven_retaining_six_impossible hAlpha hSpokes hSum hFew
      hu (by omega) hCLow hOld hI hI11 (by omega) hKeep
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hInd hLocal hB
  change 63 ≤ effective G B at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hInd
  change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRaw
  have hContact : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB]
  have hCharge := single_le_sum (f := fun z => bareContacts G B z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
  have hLowSum : (∑ v ∈ B \ H, bareDegree G v) ≤ 5 * (B \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := B \ H)
      (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [hDiff, hC] at hLowSum
  have hHighSum := sum_le_sum (s := B ∩ H)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  simp only [sum_const, smul_eq_mul] at hHighSum
  rw [hWidth] at hHighSum
  have hSplit := sum_sdiff (f := bareDegree G) (show B ∩ H ⊆ B from inter_subset_left)
  have hDiff' : B \ (B ∩ H) = B \ H := by ext v; simp
  rw [hDiff', hDiff] at hSplit
  have hHighEq : (∑ v ∈ B ∩ H, bareDegree G v) = ∑ _v ∈ B ∩ H, (12 : Nat) := by
    simp only [sum_const, smul_eq_mul, hWidth]
    omega
  have hAll := (sum_eq_sum_iff_of_le
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)).mp hHighEq
  have hSelected (v : Fin 67) (hv : v ∈ B ∩ H) : spokes G H v ≤ 4 := by
    have hvH := (mem_inter.mp hv).2
    have h := c.twelve_grade_twelve_spokes_bound_by_eights hAlpha hSpokes hSum hvH (hAll v hv)
    omega
  have hBudget := c.retained_subset_spoke_budget hu hCLow hCB hOld hInd
    (EnlargementChain.refl B) (m := 0) (s := 4) (by omega) hSelected
  rw [hDiff, hC, hWidth] at hBudget
  have hHigh := c.high_partition B
  omega

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_grade_twelve_spokes_bound_by_eights
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_non_eight_eleven_retaining_six_impossible
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_grade_eleven_spokes_le_five_of_few_eights
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_seven_spokes_grade_le_nine_of_few_eights
