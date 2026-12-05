import Order67ElevenHighThirteenAfterNine

/-! Grade-ten highs have at most three low spokes in the seven-spoke case. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_symm_no_four {u v : Fin 67} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨z, hzv, hzu⟩ => h.2 ⟨z, hzu, hzv⟩⟩

open Classical in
private theorem bare_neighborhood_high_eq (u : Fin 67) :
    (univ.filter (Bare G u)) ∩ H = H.filter (Bare G u) := by
  ext v
  simp [and_comm]

open Classical in
private theorem Context.raw_with_excess_no_four (c : Context G H)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) :
    effective G I + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤
      5 * (I \ H).card + ∑ v ∈ I ∩ H, bareDegree G v := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left I H] at hSplit
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  omega

open Classical in
private theorem sum_seven_spoke_deficit_no_four (S : Finset (Fin 67))
    (hSpokes : ∀ v ∈ S, spokes G H v ≤ 7) :
    (∑ v ∈ S, (7 - spokes G H v)) + (∑ v ∈ S, spokes G H v) = 7 * S.card := by
  rw [← sum_add_distrib]
  have hEach : ∀ v ∈ S, (7 - spokes G H v) + spokes G H v = 7 :=
    fun v hv => Nat.sub_add_cancel (hSpokes v hv)
  rw [sum_congr rfl hEach, sum_const, smul_eq_mul, Nat.mul_comm]

open Classical in
private theorem Context.marked_with_deficit_no_four (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u +
        (∑ v ∈ I ∩ H, (7 - spokes G H v)) +
        (∑ w ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) w)) ≤
      5 * I.card + 22 := by
  have h := c.marked_spoke_budget hI hu
  have hSpokesSum := sum_seven_spoke_deficit_no_four (G := G) (H := H) (I ∩ H)
    (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hLowPart := card_sdiff_add_card_inter I H
  have hHighPart := c.high_partition I
  omega

open Classical in
/-- A grade-nine six-spoke high with at most one grade-ten bare neighbor
has a saturated local ten retaining all three of its high bare neighbors. -/
theorem Context.type_a_ten_profile_of_at_most_one_grade_ten_neighbor
    (c : Context G H) (hAlpha : G.indepNum ≤ 11)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4)
    {u : Fin 67} (hu : u ∈ H) (h9 : bareDegree G u = 9) (h6 : spokes G H u = 6)
    (hAtMostOne : (H.filter (fun v => Bare G u v ∧ bareDegree G v = 10)).card ≤ 1) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 10 ∧ (I ∩ H).card = 5 ∧
      H.filter (Bare G u) ⊆ I ∩ H ∧
      (∀ v ∈ I ∩ H, bareDegree G v = 9 ∧ spokes G H v = 6 ∨
          bareDegree G v = 8 ∧ spokes G H v = 7) ∧
      ((I ∩ H).filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 6)).card = 4 ∧
      ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card = 1 ∧
      u ∉ I ∧ bareContacts G I u = 8 ∧
      (∑ w ∈ univ \ I, (bareContacts G I w - 2)) = 6 := by
  let B := univ.filter (Bare G u)
  have hB : B.card = 9 := h9
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hS : B ∩ H = H.filter (Bare G u) := bare_neighborhood_high_eq u
  have hBwidth : (B ∩ H).card = 3 := by
    have hSplit := bare_grade_spoke_split (G := G) (H := H) u
    rw [hS]
    change bareContacts G H u = 3
    omega
  have hNonlocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hCap := c.raw_with_excess_no_four hInd
    have hEach (v : Fin 67) (hv : v ∈ B ∩ H) :
        bareDegree G v ≤ 9 + if bareDegree G v = 10 then 1 else 0 := by
      have := hGrade v (mem_inter.mp hv).2
      split <;> omega
    have hRaw := sum_le_sum (s := B ∩ H) hEach
    rw [sum_add_distrib, ← sum_filter] at hRaw
    have hEq : (B ∩ H).filter (fun v => bareDegree G v = 10) =
        H.filter (fun v => Bare G u v ∧ bareDegree G v = 10) := by
      rw [hS, filter_filter]
    simp [hEq, Nat.mul_comm] at hRaw
    have hOut : u ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ _, fun huB =>
      (mem_filter.mp huB).2.1.ne rfl⟩
    have hP : bareContacts G B u = 9 := by
      change (B.filter (Bare G u)).card = 9
      rw [filter_eq_self.mpr (fun _ hv => (mem_filter.mp hv).2), hB]
    have hCenter := single_le_sum (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) hOut
    have hPart := card_sdiff_add_card_inter B H
    have hFloor := c.local_rank_floor hInd hLocal (by omega) (by omega)
    simp [rankFloor, hB] at hFloor
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hSmall : m < bareDegree G u := by omega
  obtain ⟨huI, hQ⟩ := bare_chain_retained_spoke_count (H := H) hI hChain hSmall
  obtain ⟨_, hP⟩ := retained_center_contact (C := B) (u := u)
    (fun _ hv => (mem_filter.mp hv).2) hI hChain (show m < B.card from hSmall)
  have hOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hMark := c.marked_with_deficit_no_four hSpokes hI hOut
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hI10 : I.card = 10 := by
    have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
    rcases hCases with h | h | h
    · have hZero : m = 0 := by omega
      subst m
      cases hChain
      exact False.elim (hNonlocal hLocal)
    · exact h
    · simp [rankFloor, h] at hFloor
      omega
  simp [rankFloor, hI10] at hFloor
  let S := I ∩ H
  let A := S.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 6)
  let C := S.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let E := ∑ w ∈ univ \ I, (bareContacts G I w - 2)
  let D := ∑ v ∈ S, (7 - spokes G H v)
  have hRaw := c.raw_with_excess_no_four hI
  change effective G I + E ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hRaw
  have hCenter : bareContacts G I u - 2 ≤ E :=
    single_le_sum (f := fun v => bareContacts G I v - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hBudget := c.bare_chain_raw_add_spoke_budget (s := 15) hu hI hChain
    (by omega) (fun v hv => hGradeSum v (mem_inter.mp hv).2)
  change _ ≤ 10 * (I \ H).card + 15 * S.card + 2 * (H \ I).card at hBudget
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHighPart : (H \ I).card + S.card = 11 := c.high_partition I
  change S.card + _ ≤ _ at hWidth
  have hS5 : S.card = 5 := by omega
  have hRetain : H.filter (Bare G u) ⊆ S := by
    have hLost : ((B ∩ H) \ I).card = 0 := by omega
    have hSub : B ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
    rw [← hS]
    exact fun v hv => mem_inter.mpr ⟨hSub hv, (mem_inter.mp hv).2⟩
  have hGradeBound (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v ≤ 8 + (7 - spokes G H v) := by
    have := hGradeSum v (mem_inter.mp hv).2
    omega
  have hSum := sum_le_sum (s := S) hGradeBound
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change (∑ v ∈ S, bareDegree G v) ≤ S.card * 8 + D at hSum
  change effective G I + bareContacts G (I \ H) u + D + _ ≤ _ at hMark
  have hD : D = 4 := by omega
  have hEff : effective G I = 63 := by omega
  have hPC : bareContacts G I u = 8 := by omega
  have hE : E = 6 := by omega
  have hGrades : (∑ v ∈ S, bareDegree G v) = 44 := by omega
  have hEach : ∀ v ∈ S, bareDegree G v + spokes G H v = 15 := by
    have hSpokeSum := sum_seven_spoke_deficit_no_four (G := G) (H := H) S
      (fun v hv => hSpokes v (mem_inter.mp hv).2)
    change D + (∑ v ∈ S, spokes G H v) = 7 * S.card at hSpokeSum
    have hEq : (∑ v ∈ S, (bareDegree G v + spokes G H v)) = ∑ _v ∈ S, (15 : ℕ) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul]
      omega
    exact (sum_eq_sum_iff_of_le (fun v hv => hGradeSum v (mem_inter.mp hv).2)).mp hEq
  have hTypes (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v = 9 ∧ spokes G H v = 6 ∨
        bareDegree G v = 8 ∧ spokes G H v = 7 := by
    have hvH := (mem_inter.mp hv).2
    have hb := hGrade v hvH
    have hc := hSpokes v hvH
    have hs := hEach v hv
    by_cases ht : bareDegree G v = 10
    · have := hTenSpokes v hvH ht
      omega
    omega
  have hIndSum : (∑ v ∈ S, bareDegree G v) = 8 * S.card + A.card := by
    calc
      _ = ∑ v ∈ S, (8 + if bareDegree G v = 9 ∧ spokes G H v = 6 then 1 else 0) := by
        apply sum_congr rfl
        intro v hv
        rcases hTypes v hv with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> simp [hb, hc]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp [A, Nat.mul_comm]
  have hAC : A.card + C.card = S.card := by
    have hUnion : A ∪ C = S := by
      ext v
      simp only [A, C, mem_union, mem_filter, ← and_or_left]
      exact ⟨And.left, fun hv => ⟨hv, hTypes v hv⟩⟩
    have hDis : Disjoint A C := disjoint_left.mpr fun v hvA hvC => by
      have := (mem_filter.mp hvA).2.1
      have := (mem_filter.mp hvC).2.1
      omega
    rw [← card_union_of_disjoint hDis, hUnion]
  have hA4 : A.card = 4 := by omega
  have hC1 : C.card = 1 := by omega
  exact ⟨I, hI, hI10, hS5, hRetain, hTypes, hA4, hC1, huI, hPC, hE⟩

open Classical in
theorem Context.eleven_type_a_ten_profile_of_at_most_one_grade_ten_neighbor
    (c : Context G H) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4)
    {u : Fin 67} (hu : u ∈ H) (h9 : bareDegree G u = 9) (h6 : spokes G H u = 6)
    (hAtMostOne : (H.filter (fun v => Bare G u v ∧ bareDegree G v = 10)).card ≤ 1) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 10 ∧ (I ∩ H).card = 5 ∧
      H.filter (Bare G u) ⊆ I ∩ H ∧
      (∀ v ∈ I ∩ H, bareDegree G v = 9 ∧ spokes G H v = 6 ∨
          bareDegree G v = 8 ∧ spokes G H v = 7) ∧
      ((I ∩ H).filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 6)).card = 4 ∧
      ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card = 1 ∧
      u ∉ I ∧ bareContacts G I u = 8 ∧
      (∑ w ∈ univ \ I, (bareContacts G I w - 2)) = 6 :=
  c.type_a_ten_profile_of_at_most_one_grade_ten_neighbor hAlpha.le hGrade hSpokes
    hGradeSum hTenSpokes hu h9 h6 hAtMostOne

open Classical in
theorem Context.eleven_type_a_two_grade_ten_bare_neighbors_of_one
    (c : Context G H) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4)
    {u y : Fin 67} (hu : u ∈ H) (h9 : bareDegree G u = 9) (h6 : spokes G H u = 6)
    (hy : y ∈ H) (huy : Bare G u y) (hy10 : bareDegree G y = 10) :
    2 ≤ (H.filter (fun v => Bare G u v ∧ bareDegree G v = 10)).card := by
  by_contra! hFew
  obtain ⟨I, _, _, _, hRetain, hTypes, _⟩ :=
    c.eleven_type_a_ten_profile_of_at_most_one_grade_ten_neighbor hAlpha hGrade hSpokes
      hGradeSum hTenSpokes hu h9 h6 (by omega)
  have hType := hTypes y (hRetain (mem_filter.mpr ⟨hy, huy⟩))
  omega

#print axioms Context.eleven_type_a_ten_profile_of_at_most_one_grade_ten_neighbor
#print axioms Context.type_a_ten_profile_of_at_most_one_grade_ten_neighbor

open Classical in
private theorem grade_ten_not_bare_adjacent_no_four
    (hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4)
    (hCard : H.card = 11) {u v : Fin 67}
    (hu : u ∈ H) (hv : v ∈ H) (hu10 : bareDegree G u = 10)
    (hv10 : bareDegree G v = 10) : ¬ Bare G u v := by
  intro huv
  let U := H.filter (Bare G u)
  let V := H.filter (Bare G v)
  have hDis : Disjoint U V := disjoint_left.mpr fun w hwU hwV =>
    huv.2 ⟨w, (mem_filter.mp hwU).2.1.symm, (mem_filter.mp hwV).2.1.symm⟩
  have hSub : U ∪ V ⊆ H := union_subset (filter_subset _ _) (filter_subset _ _)
  have hCount := card_le_card hSub
  rw [card_union_of_disjoint hDis] at hCount
  change bareContacts G H u + bareContacts G H v ≤ H.card at hCount
  have hSplitU := bare_grade_spoke_split (G := G) (H := H) u
  have hSplitV := bare_grade_spoke_split (G := G) (H := H) v
  have hCu := hTenSpokes u hu hu10
  have hCv := hTenSpokes v hv hv10
  omega

open Classical in
private theorem Context.eleven_four_spoke_ten_companion (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4)
    {u : Fin 67} (hu : u ∈ H) (hu10 : bareDegree G u = 10) (hu4 : spokes G H u = 4) :
    ∃ y ∈ H, bareDegree G y = 10 ∧ spokes G H y = 4 ∧
      (∃ v ∈ H, Bare G u v ∧ spokes G H v = 7) ∧
      (∀ w ∈ H, Bare G y w → spokes G H w ≠ 7) := by
  let B := univ.filter (Bare G u)
  let S := B ∩ H
  let W := (H \ B).erase u
  let A := S.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 6)
  let D := ∑ v ∈ S, (7 - spokes G H v)
  let E := ∑ v ∈ univ \ B, (bareContacts G B v - 2)
  have hB10 : B.card = 10 := hu10
  have hS6 : S.card = 6 := by
    have hEq : S = H.filter (Bare G u) := bare_neighborhood_high_eq u
    rw [hEq]
    change bareContacts G H u = 6
    have := bare_grade_spoke_split (G := G) (H := H) u
    omega
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun huB => (mem_filter.mp huB).2.1.ne rfl
  have huOut : u ∈ H \ B := mem_sdiff.mpr ⟨hu, huB⟩
  have hW4 : W.card = 4 := by
    have hPart := c.high_partition B
    change (H \ B).card + S.card = 11 at hPart
    rw [show W = (H \ B).erase u from rfl, card_erase_of_mem huOut]
    omega
  have hLocal : OrdinaryLocal G B := by
    by_contra hNonlocal
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hInd hNonlocal
    have hI11 : I.card = 11 := by rw [hStep.size, hB10]
    have hILocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
    have hWidth := step_high_bound (H := H) hStep
    change (I ∩ H).card ≤ S.card + 2 at hWidth
    have hPart := card_sdiff_add_card_inter I H
    have hHigh := c.high_partition I
    have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
    have hBudget := c.bare_chain_raw_add_spoke_budget (s := 15) hu hI hChain
      (by omega) (fun v hv => hGradeSum v (mem_inter.mp hv).2)
    have hFloor := c.local_rank_floor hI hILocal (by omega) (by omega)
    simp [rankFloor, hI11] at hFloor
    omega
  have hFloor := c.local_rank_floor hInd hLocal (by omega) (by omega)
  simp [rankFloor, hB10] at hFloor
  have hQ : bareContacts G (B \ H) u = 4 := by
    have hEq : B \ H = (lows H).filter (Bare G u) := by
      ext v
      simp [B, lows, and_comm]
    rw [hEq]
    change (((lows H).filter (Bare G u)).filter (Bare G u)).card = 4
    rw [filter_eq_self.mpr (fun _ hv => (mem_filter.mp hv).2)]
    exact hu4
  have hP : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    rw [filter_eq_self.mpr (fun _ hv => (mem_filter.mp hv).2), hB10]
  have hMark := c.marked_with_deficit_no_four hSpokes hInd huOut
  change effective G B + bareContacts G (B \ H) u + D +
    (∑ w ∈ W, (2 - bareContacts G S w)) ≤ 5 * B.card + 22 at hMark
  have hRaw := c.raw_with_excess_no_four hInd
  change effective G B + E ≤ 5 * (B \ H).card + ∑ v ∈ S, bareDegree G v at hRaw
  have hPart : (B \ H).card + S.card = B.card := card_sdiff_add_card_inter B H
  have hSum : (∑ v ∈ S, bareDegree G v) ≤ 8 * S.card + D := by
    have hEach (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v ≤ 8 + (7 - spokes G H v) := by
      have := hGradeSum v (mem_inter.mp hv).2
      omega
    have h := sum_le_sum (s := S) hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    simpa [D, Nat.mul_comm] using h
  have hCenter : bareContacts G B u - 2 ≤ E :=
    single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
  have hNoEdge {v w : Fin 67} (hv : v ∈ H) (hw : w ∈ H)
      (hv10 : bareDegree G v = 10) (hw10 : bareDegree G w = 10) : ¬ Bare G v w :=
    grade_ten_not_bare_adjacent_no_four hTenSpokes c.eleven hv hw hv10 hw10
  have hGradeS (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 9 := by
    obtain ⟨hvB, hvH⟩ := mem_inter.mp hv
    have hb := hGrade v hvH
    by_contra! hBig
    exact hNoEdge hu hvH hu10 (by omega) (mem_filter.mp hvB).2
  have hDCount : 2 * (∑ v ∈ S, bareDegree G v) ≤ 16 * S.card + D + A.card := by
    have hEach (v : Fin 67) (hv : v ∈ S) :
        2 * bareDegree G v ≤ 16 + (7 - spokes G H v) +
          if bareDegree G v = 9 ∧ spokes G H v = 6 then 1 else 0 := by
      have h := hGradeS v hv
      have hAdd := hGradeSum v (mem_inter.mp hv).2
      split <;> omega
    have h := sum_le_sum (s := S) hEach
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at h
    simpa [A, D, Nat.mul_comm] using h
  have hEmax : E ≤ 10 := by omega
  have hApos : 0 < A.card := by omega
  obtain ⟨v, hvA⟩ := card_pos.mp hApos
  obtain ⟨hvS, hv9, hv6⟩ := mem_filter.mp hvA
  obtain ⟨hvB, hvH⟩ := mem_inter.mp hvS
  have hvu := bare_symm_no_four (mem_filter.mp hvB).2
  let T := H.filter (fun w => Bare G v w ∧ bareDegree G w = 10)
  have hT : 2 ≤ T.card := c.eleven_type_a_two_grade_ten_bare_neighbors_of_one hAlpha
    hGrade hSpokes hGradeSum hTenSpokes hvH hv9 hv6 hu hvu hu10
  have huT : u ∈ T := mem_filter.mpr ⟨hu, hvu, hu10⟩
  have hTpos : 0 < (T.erase u).card := by rw [card_erase_of_mem huT]; omega
  obtain ⟨y, hyT⟩ := card_pos.mp hTpos
  obtain ⟨hyu, hyT⟩ := mem_erase.mp hyT
  obtain ⟨hyH, _, hy10⟩ := mem_filter.mp hyT
  have hyB : y ∉ B := fun hyB => hNoEdge hu hyH hu10 hy10 (mem_filter.mp hyB).2
  have hyW : y ∈ W := mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyB⟩⟩
  have hContactUpper {w : Fin 67} (hwH : w ∈ H) (hw10 : bareDegree G w = 10)
      {R : Finset (Fin 67)} (hR : ∀ z ∈ R, z ∈ H ∧ bareDegree G z = 10) :
      bareContacts G H w ≤ bareContacts G S w + (W \ R).card := by
    have hSub : H.filter (Bare G w) ⊆ (S.filter (Bare G w)) ∪ (W \ R) := by
      intro z hz
      obtain ⟨hzH, hwz⟩ := mem_filter.mp hz
      by_cases hzS : z ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨hzS, hwz⟩)
      · have hzB : z ∉ B := fun hzB => hzS (mem_inter.mpr ⟨hzB, hzH⟩)
        have hzu : z ≠ u := by
          rintro rfl
          exact hNoEdge hwH hu hw10 hu10 hwz
        have hzW : z ∈ W := mem_erase.mpr ⟨hzu, mem_sdiff.mpr ⟨hzH, hzB⟩⟩
        have hzR : z ∉ R := fun hzR => hNoEdge hwH (hR z hzR).1 hw10 (hR z hzR).2 hwz
        exact mem_union_right _ (mem_sdiff.mpr ⟨hzW, hzR⟩)
    exact (card_le_card hSub).trans (card_union_le _ _)
  have hOnlyTwo (z : Fin 67) (hzH : z ∈ H) (hz10 : bareDegree G z = 10) :
      z = u ∨ z = y := by
    by_contra! hDifferent
    obtain ⟨hzu, hzy⟩ := hDifferent
    have hzB : z ∉ B := fun hzB => hNoEdge hu hzH hu10 hz10 (mem_filter.mp hzB).2
    have hzW : z ∈ W := mem_erase.mpr ⟨hzu, mem_sdiff.mpr ⟨hzH, hzB⟩⟩
    let R : Finset (Fin 67) := {y, z}
    have hRW : R ⊆ W := by
      intro w hw
      have hwEq : w = y ∨ w = z := by simpa [R] using hw
      rcases hwEq with rfl | rfl
      · exact hyW
      · exact hzW
    have hR : ∀ w ∈ R, w ∈ H ∧ bareDegree G w = 10 := by
      intro w hw
      have hwEq : w = y ∨ w = z := by simpa [R] using hw
      rcases hwEq with rfl | rfl
      · exact ⟨hyH, hy10⟩
      · exact ⟨hzH, hz10⟩
    have hW2 : (W \ R).card = 2 := by
      have hR2 : R.card = 2 := by simp [R, hzy.symm]
      rw [card_sdiff_of_subset hRW, hW4, hR2]
    have hY := hContactUpper hyH hy10 hR
    have hZ := hContactUpper hzH hz10 hR
    have hYc := hTenSpokes y hyH hy10
    have hZc := hTenSpokes z hzH hz10
    have hYSplit := bare_grade_spoke_split (G := G) (H := H) y
    have hZSplit := bare_grade_spoke_split (G := G) (H := H) z
    have hSubset : S ⊆ B := inter_subset_left
    have hYB : bareContacts G S y ≤ bareContacts G B y :=
      card_le_card (filter_subset_filter _ hSubset)
    have hZB : bareContacts G S z ≤ bareContacts G B z :=
      card_le_card (filter_subset_filter _ hSubset)
    let O := univ \ B
    let f : Fin 67 → ℕ := fun w => bareContacts G B w - 2
    have hyO : y ∈ O.erase u :=
      mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨mem_univ y, hyB⟩⟩
    have hzO : z ∈ O.erase u :=
      mem_erase.mpr ⟨hzu, mem_sdiff.mpr ⟨mem_univ z, hzB⟩⟩
    have hBoth := add_le_sum (s := O.erase u) (f := f) (fun _ _ => Nat.zero_le _) hyO hzO hzy.symm
    have hErase := sum_erase_add O f (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    change (∑ w ∈ O.erase u, f w) + (bareContacts G B u - 2) = E at hErase
    change (bareContacts G B y - 2) + (bareContacts G B z - 2) ≤ _ at hBoth
    omega
  have hYContact := hContactUpper hyH hy10
    (R := {y}) (fun z hz => by simpa only [mem_singleton.mp hz] using And.intro hyH hy10)
  have hWR : (W \ {y}).card = 3 := by
    rw [← erase_eq, card_erase_of_mem hyW, hW4]
  have hYc := hTenSpokes y hyH hy10
  have hYSplit := bare_grade_spoke_split (G := G) (H := H) y
  have hYB : bareContacts G S y ≤ bareContacts G B y :=
    card_le_card (filter_subset_filter _ inter_subset_left)
  have hTwoExcess : (bareContacts G B u - 2) + (bareContacts G B y - 2) ≤ E :=
    add_le_sum (s := univ \ B) (f := fun w => bareContacts G B w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
      (mem_sdiff.mpr ⟨mem_univ y, hyB⟩) hyu.symm
  have hAcount : A.card ≤ bareContacts G S y := by
    have hSub : A ⊆ S.filter (Bare G y) := by
      intro w hwA
      obtain ⟨hwS, hw9, hw6⟩ := mem_filter.mp hwA
      obtain ⟨hwB, hwH⟩ := mem_inter.mp hwS
      have hwu := bare_symm_no_four (mem_filter.mp hwB).2
      by_cases hyw : Bare G y w
      · exact mem_filter.mpr ⟨hwS, hyw⟩
      have hAtLeast := c.eleven_type_a_two_grade_ten_bare_neighbors_of_one hAlpha
        hGrade hSpokes hGradeSum hTenSpokes hwH hw9 hw6 hu hwu hu10
      have hSingle :
          H.filter (fun z => Bare G w z ∧ bareDegree G z = 10) ⊆ {u} := by
        intro z hz
        obtain ⟨hzH, hwz, hz10⟩ := mem_filter.mp hz
        rcases hOnlyTwo z hzH hz10 with rfl | rfl
        · exact mem_singleton_self _
        · exact False.elim (hyw (bare_symm_no_four hwz))
      have hAtMost := card_le_card hSingle
      simp at hAtMost
      omega
    exact card_le_card hSub
  have hy3 : bareContacts G S y = 3 := by omega
  have hy4 : spokes G H y = 4 := by omega
  have hD5 : D = 5 := by omega
  have hC7 : ∃ w ∈ H, Bare G u w ∧ spokes G H w = 7 := by
    by_contra! hNoSeven
    have hPos (w : Fin 67) (hw : w ∈ S) : 1 ≤ 7 - spokes G H w := by
      obtain ⟨hwB, hwH⟩ := mem_inter.mp hw
      have hc := hSpokes w hwH
      have hn := hNoSeven w hwH (mem_filter.mp hwB).2
      omega
    have h := sum_le_sum (s := S) hPos
    simp only [sum_const, smul_eq_mul, mul_one] at h
    change S.card ≤ D at h
    omega
  have hYNo (w : Fin 67) (hwH : w ∈ H) (hyw : Bare G y w) :
      spokes G H w ≠ 7 := by
    intro hw7
    have hGradeW := hGradeSum w hwH
    have hSplitW := bare_grade_spoke_split (G := G) (H := H) w
    by_cases hwB : w ∈ B
    · have hwu := bare_symm_no_four (mem_filter.mp hwB).2
      have hwy := bare_symm_no_four hyw
      have hSub : ({u, y} : Finset (Fin 67)) ⊆ H.filter (Bare G w) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨hu, hwu⟩
        · exact mem_filter.mpr ⟨hyH, hwy⟩
      have hCount := card_le_card hSub
      simp [hyu.symm] at hCount
      change 2 ≤ bareContacts G H w at hCount
      omega
    · have hwu : w ≠ u := by
        rintro rfl
        omega
      have hwW : w ∈ W := mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨hwH, hwB⟩⟩
      have hShort := single_le_sum (s := W) (f := fun z => 2 - bareContacts G S z)
        (fun _ _ => Nat.zero_le _) hwW
      have hCut : bareContacts G S w ≤ bareContacts G H w :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      omega
  exact ⟨y, hyH, hy10, hy4, hC7, hYNo⟩

open Classical in
theorem Context.eleven_grade_ten_spokes_le_three_of_grade_sum (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4)
    {u : Fin 67} (hu : u ∈ H) (hu10 : bareDegree G u = 10) : spokes G H u ≤ 3 := by
  by_contra! hMany
  have hu4 : spokes G H u = 4 := by have := hTenSpokes u hu hu10; omega
  obtain ⟨y, hy, hy10, hy4, _, hNoC7⟩ :=
    c.eleven_four_spoke_ten_companion hAlpha hGrade hSpokes hGradeSum hTenSpokes hu hu10 hu4
  obtain ⟨z, hz, hz10, hz4, ⟨w, hw, hyw, hw7⟩, _⟩ :=
    c.eleven_four_spoke_ten_companion hAlpha hGrade hSpokes hGradeSum hTenSpokes hy hy10 hy4
  exact hNoC7 w hw hyw hw7

#print axioms Context.eleven_grade_ten_spokes_le_three_of_grade_sum

end Erdos151.Order67.ElevenHighThirteen
