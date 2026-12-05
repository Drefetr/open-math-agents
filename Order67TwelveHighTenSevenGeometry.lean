import Order67TwelveHighTenInitialRows
import Order67AtMostFiveHighCommon

/-! Retained-neighborhood constraints for a seven-spoke high at independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
open TwelveHighUpper (low_contacts_drop_at_most_one omitted_of_positive_low_contacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_twelve_high_grade_add_spokes_le_fifteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) {v : Fin 67} (hv : v ∈ H) :
    bareDegree G v + spokes G H v ≤ 15 := by
  have hTop := (bare_degree_le_independence_number G v).trans hAlpha.le
  have hC := hSpokes v hv
  by_cases hTen : bareDegree G v = 10
  · have hCap := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hTen
    omega
  by_cases hSeven : spokes G H v = 7
  · have hCap := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hv hSeven
    omega
  omega

open Classical in
theorem ten_twelve_high_no_width_four_retaining_seven_and_six
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {I : Finset (Fin 67)} {v : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hv : v ∈ H) (hWidth : (I ∩ H).card ≤ 4) (hLow : 6 ≤ bareContacts G (I \ H) v)
    (hTotal : 7 ≤ bareContacts G I v) : False := by
  have hFour : (I ∩ H).card = 4 := by
    by_contra! hNot
    exact ten_no_width_three_retaining_five_lows hG hNo14 hAlpha hLowGrade (u := v)
      hI hI10 (by omega) (by omega)
  have hvI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLower := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 hvI hTotal
  have hRaw := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  have hMarked := ten_twelve_high_marked_spoke_deficit_bound hG hNo14 hAlpha hLowGrade hH
    hI hI10 (mem_sdiff.mpr ⟨hv, hvI⟩)
  have hEach (x : Fin 67) (hx : x ∈ I ∩ H) :
      3 ≤ (10 - bareDegree G x) + (8 - spokes G H x) := by
    have hSum := ten_twelve_high_grade_add_spokes_le_fifteen hG hNo14 hAlpha hLowGrade hH
      hSpokes (mem_inter.mp hx).2
    omega
  have hSum := sum_le_sum (s := I ∩ H) hEach
  simp only [sum_const, smul_eq_mul, sum_add_distrib, hFour] at hSum
  omega

open Classical in
theorem ten_seven_spoke_no_nine_append
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {v : Fin 67} (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
    (hWidth : (J ∩ H).card ≤ 2) (hFull : univ.filter (Bare G v) ⊆ J) : False := by
  let A := univ.filter (Bare G v)
  let C := (lows H).filter (Bare G v)
  have hA8 : A.card = 8 := hv8
  have hC7 : C.card = 7 := hv7
  have hCA : C ⊆ A := filter_subset_filter _ (subset_univ _)
  have hQSub : C ⊆ (J \ H).filter (Bare G v) := by
    intro x hx
    obtain ⟨hxL, hxBare⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hFull (hCA hx), (mem_sdiff.mp hxL).2⟩, hxBare⟩
  have hQ : 7 ≤ bareContacts G (J \ H) v := by
    rw [← hC7]
    exact card_le_card hQSub
  have hvJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hP : 8 ≤ bareContacts G J v := by
    rw [← hA8]
    exact card_le_card (show A ⊆ J.filter (Bare G v) from
      fun x hx => mem_filter.mpr ⟨hFull hx, (mem_filter.mp hx).2⟩)
  have hNoLocal : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hJ9
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
    have hCap := ten_bare_sum_cap_of_low_grades hAlpha hLowGrade J
    have hCharge := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNoLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hJ9]
  have hIWidth := step_high_bound (H := H) hStep
  have hQLoss := low_contacts_drop_at_most_one (H := H) v hStep
  have hALoss : (A \ I).card ≤ 1 := by
    have hSub : A \ I ⊆ J \ I := sdiff_subset_sdiff_left I hFull
    exact (card_le_card hSub).trans hStep.lost
  have hACut := card_sdiff_add_card_inter A I
  have hASub : A ∩ I ⊆ I.filter (Bare G v) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hRetain : (A ∩ I).card ≤ bareContacts G I v := card_le_card hASub
  exact ten_twelve_high_no_width_four_retaining_seven_and_six hG hNo14 hAlpha hLowGrade hH
    hSpokes hI hI10 hv (by omega) (by omega) (by omega)

open Classical in
theorem ten_seven_spoke_bare_neighborhood_dominates
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {v : Fin 67} (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) :
    let A := univ.filter (Bare G v)
    ∀ x ∉ A, ∃ a ∈ A, G.Adj x a := by
  dsimp only
  let A := univ.filter (Bare G v)
  change ∀ x ∉ A, ∃ a ∈ A, G.Adj x a
  have hA8 : A.card = 8 := hv8
  have hLowEq : A \ H = (lows H).filter (Bare G v) := by ext x; simp [A, lows, and_comm]
  have hA7 : (A \ H).card = 7 := by rw [hLowEq]; exact hv7
  have hCut := card_sdiff_add_card_inter A H
  by_contra! hMiss
  obtain ⟨x, hxA, hNo⟩ := hMiss
  let J := insert x A
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hJ : G.IsIndepSet J := indep_insert_of_misses hA hNo
  have hJ9 : J.card = 9 := by
    change (insert x A).card = 9
    rw [card_insert_of_notMem hxA, hA8]
  have hSub : J ∩ H ⊆ insert x (A ∩ H) := by
    intro y hy
    obtain ⟨hyJ, hyH⟩ := mem_inter.mp hy
    rcases mem_insert.mp hyJ with rfl | hyA
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hyA, hyH⟩)
  have hWidth := (card_le_card hSub).trans (card_insert_le x (A ∩ H))
  exact ten_seven_spoke_no_nine_append hG hNo14 hAlpha hLowGrade hH hSpokes hv hv8 hv7
    hJ hJ9 (by omega) (subset_insert _ _)

open Classical in
theorem ten_seven_spoke_grade_eight_neighbors_bare
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {v x : Fin 67} (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hx : G.Adj v x) : Bare G v x := by
  by_contra hNonbare
  have hxA : x ∉ univ.filter (Bare G v) := fun h => hNonbare (mem_filter.mp h).2
  obtain ⟨a, ha, hEdge⟩ := ten_seven_spoke_bare_neighborhood_dominates
    hG hNo14 hAlpha hLowGrade hH hSpokes hv hv8 hv7 x hxA
  exact (mem_filter.mp ha).2.2 ⟨x, hx.symm, hEdge⟩

open Classical in
theorem ten_seven_spoke_low_private_pair_adjacent
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {v a x y : Fin 67} (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (ha : a ∈ univ.filter (Bare G v))
    (hx : OrdinaryPrivateAt G (univ.filter (Bare G v)) a x)
    (hy : OrdinaryPrivateAt G (univ.filter (Bare G v)) a y)
    (hxLow : x ∉ H) (hyLow : y ∉ H) (hxy : x ≠ y) : G.Adj x y := by
  by_contra hMiss
  let A := univ.filter (Bare G v)
  let J := insert x (insert y (A.erase a))
  let C := (lows H).filter (Bare G v)
  have hA8 : A.card = 8 := hv8
  have hC7 : C.card = 7 := hv7
  have hLowEq : A \ H = C := by ext w; simp [A, C, lows, and_comm]
  have hCA : C ⊆ A := filter_subset_filter _ (subset_univ _)
  have hCut := card_sdiff_add_card_inter A H
  rw [hLowEq] at hCut
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ v
  obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hxy hMiss
  change G.IsIndepSet J at hJ
  change J.card = A.card + 1 at hSize
  have hJ9 : J.card = 9 := by omega
  have hSub : J ∩ H ⊆ A ∩ H := by
    intro z hz
    obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzJ with rfl | hzJ
    · exact (hxLow hzH).elim
    rcases mem_insert.mp hzJ with rfl | hzJ
    · exact (hyLow hzH).elim
    · exact mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩
  have hWidth := card_le_card hSub
  have hLSub : C.erase a ⊆ (J \ H).filter (Bare G v) := by
    intro z hz
    obtain ⟨hzNe, hzC⟩ := mem_erase.mp hz
    obtain ⟨hzL, hzBare⟩ := mem_filter.mp hzC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨hzNe, hCA hzC⟩)), (mem_sdiff.mp hzL).2⟩, hzBare⟩
  have hKeep : (C.erase a).card ≤ bareContacts G (J \ H) v := card_le_card hLSub
  have hErase := pred_card_le_card_erase (s := C) (a := a)
  exact ten_no_nine_width_one_retaining_six_lows hG hNo14 hAlpha hLowGrade (u := v)
    hJ hJ9 (by omega) (by omega)

#print axioms ten_twelve_high_no_width_four_retaining_seven_and_six
#print axioms ten_seven_spoke_grade_eight_neighbors_bare
#print axioms ten_seven_spoke_low_private_pair_adjacent

end
end Erdos151.Order67.ElevenHighThirteen
