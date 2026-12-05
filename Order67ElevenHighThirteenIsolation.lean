import Order67ElevenHighThirteenAfterNine

/-! Eight-spoke highs at independence thirteen have no bare high neighbors. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem chosen_eight_spoke_count_le (I : Finset (Fin 67)) :
    (I ∩ H.filter (fun v => spokes G H v = 8)).card ≤ (I ∩ H).card :=
  card_le_card (inter_subset_inter (Subset.rfl) (filter_subset _ _))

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
private theorem all_chosen_eight_spoke_of_count {I : Finset (Fin 67)}
    (hCount : (I ∩ H).card ≤ (I ∩ H.filter (fun v => spokes G H v = 8)).card) :
    ∀ v ∈ I ∩ H, spokes G H v = 8 := by
  have hEq : I ∩ H.filter (fun v => spokes G H v = 8) = I ∩ H :=
    eq_of_subset_of_card_le (inter_subset_inter Subset.rfl (filter_subset _ _)) hCount
  intro v hv
  rw [← hEq] at hv
  exact (mem_filter.mp (mem_inter.mp hv).2).2

open Classical in
/-- After the eight-spoke cap, an eight-spoke high has bare grade at most nine. -/
theorem Context.thirteen_eight_spokes_grade_le_nine_of_eight_bound (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hEight : spokes G H u = 8) : bareDegree G u ≤ 9 := by
  have hNineCap (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 9 := (hSpokes v hv).trans (by decide)
  have hNineRigid (v : Fin 67) (hv : v ∈ H) (h : spokes G H v = 9) : bareDegree G v = 9 := by
    have := hSpokes v hv
    omega
  have h12 (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 12 :=
    c.thirteen_bare_grade_le_twelve_of_nine_rigid hAlpha hNineCap hNineRigid hv
  have h10 (v : Fin 67) (hv : v ∈ H) (hc : spokes G H v = 8) : bareDegree G v ≤ 10 :=
    c.thirteen_eight_spokes_grade_le_ten hAlpha hNineCap hNineRigid hv hc
  by_contra! hLarge
  have hGrade : bareDegree G u = 10 := by have := h10 u hu hEight; omega
  let B := univ.filter (Bare G u)
  have hB : B.card = 10 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hBH : (B ∩ H).card = bareContacts G H u := by
    have hEq : B ∩ H = H.filter (Bare G u) := by ext v; simp [B, and_comm]
    exact congrArg card hEq
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  obtain ⟨huI, hRetain⟩ := bare_chain_retained_spoke_count (H := H) hI hChain (by omega)
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hSum := chosen_eight_spoke_sum_le (I := I) hSpokes
  have hCount := chosen_eight_spoke_count_le (G := G) (H := H) I
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hCases : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hCases with h | h | h | h
  · simp [rankFloor, h] at hFloor
    have hRaw := c.retained_raw_budget (s := 12) hOld hI hChain (by omega)
      (fun v hv => h12 v (mem_inter.mp hv).2)
    omega
  · simp [rankFloor, h] at hFloor
    have hAll := all_chosen_eight_spoke_of_count (G := G) (H := H) (I := I) (by omega)
    have hRaw := c.retained_raw_budget (s := 10) hOld hI hChain (by omega)
      (fun v hv => h10 v (mem_inter.mp hv).2 (hAll v hv))
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega

open Classical in
/-- Omitting a grade-nine eight-spoke high costs a unit of marked shortage. -/
private theorem Context.eight_spoke_center_refined_budget (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) {u : Fin 67}
    (hu : u ∈ H \ I) (hEight : spokes G H u = 8) :
    effective G I + bareContacts G (I \ H) u + (H.filter (fun v => spokes G H v = 8)).card ≤
      5 * I.card + 23 + 2 * (I ∩ H.filter (fun v => spokes G H v = 8)).card := by
  let A := H.filter (fun v => spokes G H v = 8)
  let S := I ∩ H
  let U := (H \ I).erase u
  let D := U ∩ A
  have huA : u ∈ A := mem_filter.mpr ⟨(mem_sdiff.mp hu).1, hEight⟩
  have hAll : D ∪ (I ∩ A) = A.erase u := by
    ext v
    have hH : v ∈ A → v ∈ H := fun ha => (mem_filter.mp ha).1
    have huI := (mem_sdiff.mp hu).2
    change v ∈ ((H \ I).erase u ∩ A) ∪ (I ∩ A) ↔ v ∈ A.erase u
    simp only [mem_union, mem_inter, mem_erase, mem_sdiff]
    by_cases hv : v = u
    · subst v
      simp [huI]
    · by_cases ha : v ∈ A
      · simp [hv, ha, hH ha]
        tauto
      · simp [ha]
  have hDisj : Disjoint D (I ∩ A) := disjoint_left.mpr fun v hv hw =>
    (mem_sdiff.mp (mem_erase.mp (mem_inter.mp hv).1).2).2 (mem_inter.mp hw).1
  have hPartition := card_union_of_disjoint hDisj
  rw [hAll, card_erase_of_mem huA] at hPartition
  have hApos : 0 < A.card := card_pos.mpr ⟨u, huA⟩
  have hShort (v : Fin 67) (hv : v ∈ D) : 1 ≤ 2 - bareContacts G S v := by
    obtain ⟨hvH, hv8⟩ := mem_filter.mp (mem_inter.mp hv).2
    have hGrade := c.thirteen_eight_spokes_grade_le_nine_of_eight_bound hAlpha hSpokes hvH hv8
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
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
  have hSum := chosen_eight_spoke_sum_le (I := I) hSpokes
  change (∑ v ∈ S, spokes G H v) ≤ 7 * S.card + (I ∩ A).card at hSum
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  change (I \ H).card + S.card = I.card at hLow
  change (H \ I).card + S.card = 11 at hHigh
  change effective G I + bareContacts G (I \ H) u + A.card ≤ 5 * I.card + 23 + 2 * (I ∩ A).card
  omega

open Classical in
/-- At independence thirteen each eight-spoke high is bare-isolated within the highs. -/
theorem Context.thirteen_eight_spokes_no_high_of_eight_bound (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAtLeastEight : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 13 →
      8 ≤ ((J ∩ H).filter (fun v => spokes G H v = 8)).card)
    {u y : Fin 67} (hu : u ∈ H) (hy : y ∈ H) (hu8 : spokes G H u = 8) : ¬ Bare G u y := by
  intro huy
  let A := H.filter (fun v => spokes G H v = 8)
  let C := (lows H).filter (Bare G u)
  let B := insert y C
  have hC : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hyC : y ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hy
  have hB : B.card = 9 := by simp [B, hyC, hC]
  have hBH : (B ∩ H).card = 1 := by
    have hCH := low_inter_empty hCL
    simp [B, hy, hCH]
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := by
    rcases mem_insert.mp hv with rfl | hvC
    · exact huy
    · exact (mem_filter.mp hvC).2
  have hInd : G.IsIndepSet B := (bareNeighbors_independent G univ u).mono (coe_subset.mpr
    (show B ⊆ univ.filter (Bare G u) from fun v hv => mem_filter.mpr ⟨mem_univ _, hOld v hv⟩))
  obtain ⟨J, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hJ : G.IsIndepSet J := hMax.1
  have hJ13 : J.card = 13 := hMax.2.trans hAlpha
  have hFilter : (J ∩ H).filter (fun v => spokes G H v = 8) = J ∩ A := by
    ext v
    simp [A, and_assoc]
  have hMany : 8 ≤ (J ∩ A).card := by simpa only [hFilter] using hAtLeastEight J hJ hJ13
  have hAPos : 8 ≤ A.card := hMany.trans (card_le_card inter_subset_right)
  have hNine (v : Fin 67) (hv : v ∈ H) (hc : spokes G H v = 8) : bareDegree G v ≤ 9 :=
    c.thirteen_eight_spokes_grade_le_nine_of_eight_bound hAlpha hSpokes hv hc
  have hd : bareContacts G H u ≤ 1 := by
    have h := hNine u hu hu8
    have hSplit := bare_grade_spoke_split (G := G) (H := H) u
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  obtain ⟨huI, hRetain⟩ := retained_center_contact hOld hI hChain (by omega)
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) u
  have hCut : bareContacts G (I ∩ H) u ≤ bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have hBudget := c.eight_spoke_center_refined_budget hAlpha hSpokes hI (mem_sdiff.mpr ⟨hu, huI⟩) hu8
  change effective G I + bareContacts G (I \ H) u + A.card ≤ 5 * I.card + 23 + 2 * (I ∩ A).card
    at hBudget
  have hCount := chosen_eight_spoke_count_le (G := G) (H := H) I
  change (I ∩ A).card ≤ (I ∩ H).card at hCount
  have hLow := card_sdiff_add_card_inter I H
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hCases with h | h | h | h | h
  · simp [rankFloor, h] at hFloor
    have hRaw := c.retained_raw_budget (s := 13) hOld hI hChain (by omega) (fun v _ => by
      have := bare_degree_le_independence_number G v
      omega)
    omega
  · simp [rankFloor, h] at hFloor
    have hAll := all_chosen_eight_spoke_of_count (G := G) (H := H) (I := I) (by
      change (I ∩ H).card ≤ (I ∩ A).card
      omega)
    have hRaw := c.retained_raw_budget (s := 9) hOld hI hChain (by omega)
      (fun v hv => hNine v (mem_inter.mp hv).2 (hAll v hv))
    omega
  · simp [rankFloor, h] at hFloor
    have hAll := all_chosen_eight_spoke_of_count (G := G) (H := H) (I := I) (by
      change (I ∩ H).card ≤ (I ∩ A).card
      omega)
    have hRaw := c.retained_raw_budget (s := 9) hOld hI hChain (by omega)
      (fun v hv => hNine v (mem_inter.mp hv).2 (hAll v hv))
    omega
  · simp [rankFloor, h] at hFloor
    have hACard : A.card = 8 := by omega
    have hAll := all_chosen_eight_spoke_of_count (G := G) (H := H) (I := I) (by
      change (I ∩ H).card ≤ (I ∩ A).card
      omega)
    have hyI : y ∈ I := by
      by_contra hyNot
      have hyLost : y ∈ (B ∩ H) \ I := mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_insert_self _ _, hy⟩, hyNot⟩
      have hPos := card_pos.mpr ⟨y, hyLost⟩
      omega
    have huA : u ∈ A := mem_filter.mpr ⟨hu, hu8⟩
    have hyA : y ∈ A := mem_filter.mpr ⟨hy, hAll y (mem_inter.mpr ⟨hyI, hy⟩)⟩
    have hEq : J ∩ A = A := eq_of_subset_of_card_le inter_subset_right (by omega)
    have huJ := (mem_inter.mp (show u ∈ J ∩ A by rwa [hEq])).1
    have hyJ := (mem_inter.mp (show y ∈ J ∩ A by rwa [hEq])).1
    exact hJ huJ hyJ huy.1.ne huy.1
  · simp [rankFloor, h] at hFloor
    omega

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_eight_spokes_grade_le_nine_of_eight_bound
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_eight_spokes_no_high_of_eight_bound
