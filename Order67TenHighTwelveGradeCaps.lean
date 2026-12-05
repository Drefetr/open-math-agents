import Order67TenHighTwelveSpokes

/-! The spoke-dependent grade caps at ordinary independence twelve. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The low and high parts of a full bare neighborhood have the expected counts. -/
theorem bare_neighborhood_width (u : Fin 67) :
    ((univ.filter (Bare G u)) ∩ H).card + spokes G H u = bareDegree G u := by
  have hPart := card_sdiff_add_card_inter (univ.filter (Bare G u)) H
  have hLow : (univ.filter (Bare G u)) \ H = (lows H).filter (Bare G u) := by
    ext v
    simp [lows]
    tauto
  rw [hLow] at hPart
  exact (Nat.add_comm _ _).trans hPart

open Classical in
theorem bare_center_low_subset (u : Fin 67) :
    (lows H).filter (Bare G u) ⊆ univ.filter (Bare G u) :=
  filter_subset_filter _ (subset_univ _)

open Classical in
/-- The marked budget with the chosen and omitted shortfalls explicit. -/
theorem Context.marked_spoke_shortfall_budget (c : Context G H) {I : Finset (Fin 67)}
    {u : Fin 67} {s : Nat} (hI : G.IsIndepSet I) (hu : u ∈ H \ I)
    (hCap : ∀ v ∈ I ∩ H, spokes G H v ≤ s) :
    effective G I + bareContacts G (I \ H) u +
      (∑ v ∈ I ∩ H, (s - spokes G H v)) +
      (∑ v ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) v)) ≤
    5 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  have hMark := c.marked_spoke_budget hI hu
  have hDef := spoke_sum_add_shortfall hCap
  omega

open Classical in
theorem Context.twelve_eight_spokes_grade_le_nine (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) (hEight : spokes G H u = 8) :
    bareDegree G u ≤ 9 := by
  by_contra! hBig
  have h10 : bareDegree G u = 10 := by
    have := c.twelve_eight_spokes_grade_le_ten hAlpha hu hEight
    omega
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB10 : B.card = 10 := h10
  have hC8 : C.card = 8 := hEight
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := bare_center_low_subset u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hAll (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hInitial := bare_neighborhood_width (G := G) (H := H) u
  change (B ∩ H).card + spokes G H u = bareDegree G u at hInitial
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 10 + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hBudget := c.retained_subset_spoke_budget hu hCL hCB hOld hI hChain (by omega)
    (s := 8) (fun v hv => c.twelve_spokes_eight hAlpha v (mem_inter.mp hv).2)
  rw [hC8] at hBudget
  have hRaw := c.retained_raw_budget (s := 12) hAll hI hChain (by omega)
    (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
  rw [hB10] at hRaw
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl | rfl <;> simp [hSize, rankFloor] at hFloor <;> omega

open Classical in
private theorem Context.twelve_local_eleven_width_five_impossible (c : Context G H)
    (hAlpha : G.indepNum = 12) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 5) (hContact : 6 ≤ bareContacts G (I \ H) u)
    (hFloor : 74 ≤ effective G I) : False := by
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hMark := c.marked_spoke_shortfall_budget hI hu (s := 8)
    (fun v hv => c.twelve_spokes_eight hAlpha v (mem_inter.mp hv).2)
  have hFull (v : Fin 67) (hv : v ∈ I ∩ H) : spokes G H v = 8 := by
    have hOne : 8 - spokes G H v ≤ ∑ w ∈ I ∩ H, (8 - spokes G H w) :=
      single_le_sum (fun w _ => Nat.zero_le (8 - spokes G H w)) hv
    have hCap := c.twelve_spokes_eight hAlpha v (mem_inter.mp hv).2
    omega
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 9)
    (fun v hv => c.twelve_eight_spokes_grade_le_nine hAlpha (mem_inter.mp hv).2 (hFull v hv))
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hSplit := bareContacts_partition (I := I) (H := H) (G := G) u
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩)
  omega

open Classical in
private theorem Context.twelve_middle_spoke_grade_excluded (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H)
    (hCase : (spokes G H u = 7 ∧ bareDegree G u = 10) ∨
      (6 ≤ spokes G H u ∧ spokes G H u ≤ 7 ∧ bareDegree G u = 11)) : False := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hBSize : B.card = bareDegree G u := rfl
  have hCSize : C.card = spokes G H u := rfl
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := bare_center_low_subset u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hAll (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hInitial := bare_neighborhood_width (G := G) (H := H) u
  change (B ∩ H).card + spokes G H u = bareDegree G u at hInitial
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = bareDegree G u + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  obtain ⟨huI, hContact⟩ := retained_low_spokes_of_chain hCL hCB hOld hI hChain (by omega)
  rw [hCSize] at hContact
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hBudget := c.marked_spoke_shortfall_budget hI huOut (s := 8)
    (fun v hv => c.twelve_spokes_eight hAlpha v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hRanks : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hRanks with h10 | h11 | h12
  · simp [h10, rankFloor] at hFloor
    have hChosen (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 11 := by
      have hOne : 8 - spokes G H v ≤ ∑ w ∈ I ∩ H, (8 - spokes G H w) :=
        single_le_sum (fun w _ => Nat.zero_le (8 - spokes G H w)) hv
      have hLower : 5 ≤ spokes G H v := by omega
      have hMaxGrade := (bare_degree_le_independence_number G v).trans_eq hAlpha
      by_contra! hBig
      have := c.twelve_grade_twelve_spokes_le_four hAlpha (mem_inter.mp hv).2 (by omega)
      omega
    have hRaw := c.retained_raw_budget (s := 11) hAll hI hChain (by omega) hChosen
    rw [hBSize] at hRaw
    omega
  · simp [h11, rankFloor] at hFloor
    exact c.twelve_local_eleven_width_five_impossible hAlpha hI huOut h11
      (by omega) (by omega) hFloor
  · simp [h12, rankFloor] at hFloor
    omega

open Classical in
theorem Context.twelve_seven_spokes_grade_le_nine (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) (hSeven : spokes G H u = 7) :
    bareDegree G u ≤ 9 := by
  by_contra! hBig
  have hMax := (bare_degree_le_independence_number G u).trans_eq hAlpha
  have hNot12 : bareDegree G u ≠ 12 := fun h => by
    have := c.twelve_grade_twelve_spokes_le_four hAlpha hu h
    omega
  exact c.twelve_middle_spoke_grade_excluded hAlpha hu (by omega)

open Classical in
theorem Context.twelve_six_spokes_grade_le_ten (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) (hSix : spokes G H u = 6) :
    bareDegree G u ≤ 10 := by
  by_contra! hBig
  have hMax := (bare_degree_le_independence_number G u).trans_eq hAlpha
  have hNot12 : bareDegree G u ≠ 12 := fun h => by
    have := c.twelve_grade_twelve_spokes_le_four hAlpha hu h
    omega
  exact c.twelve_middle_spoke_grade_excluded hAlpha hu (by omega)

#print axioms Context.twelve_six_spokes_grade_le_ten

end
end Erdos151.Order67.TenHighThirteen
