import Order67TenHighTwelveGradeCaps

/-! Eight-spoke rigidity and the uniform grade cap at independence twelve. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.twelve_grade_spoke_sum_cap (c : Context G H)
    (hAlpha : G.indepNum = 12) {v : Fin 67} (hv : v ∈ H) :
    bareDegree G v + spokes G H v ≤ 16 + if spokes G H v = 8 then 1 else 0 := by
  have hUpper := c.twelve_spokes_eight hAlpha v hv
  have hGrade := (bare_degree_le_independence_number G v).trans_eq hAlpha
  have hTypes : spokes G H v ≤ 4 ∨ spokes G H v = 5 ∨ spokes G H v = 6 ∨
      spokes G H v = 7 ∨ spokes G H v = 8 := by omega
  rcases hTypes with hLow | hFive | hSix | hSeven | hEight
  · omega
  · have hNot12 : bareDegree G v ≠ 12 := fun h => by
      have := c.twelve_grade_twelve_spokes_le_four hAlpha hv h
      omega
    omega
  · have := c.twelve_six_spokes_grade_le_ten hAlpha hv hSix
    omega
  · have := c.twelve_seven_spokes_grade_le_nine hAlpha hv hSeven
    omega
  · have := c.twelve_eight_spokes_grade_le_nine hAlpha hv hEight
    rw [if_pos hEight]
    omega

open Classical in
/-- Raw grade, selected spokes and centered excess share one sum budget. -/
theorem Context.effective_grade_spoke_sum (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∉ I) :
    effective G I + (bareContacts G (I \ H) u - 2) + (∑ v ∈ I ∩ H, spokes G H v) ≤
      5 * (I \ H).card + (∑ v ∈ I ∩ H, (bareDegree G v + spokes G H v)) := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hPart := bareContacts_partition (I := I) (H := H) (G := G) u
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, hu⟩)
  have hCut := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  have hDiff : I \ (I ∩ H) = I \ H := by ext v; simp
  rw [hDiff] at hCut
  have hLow := c.low_raw_cap (J := I \ H) (fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
  rw [sum_add_distrib]
  omega

open Classical in
/-- An eight-spoke vertex has no bare high edges. -/
theorem Context.twelve_eight_spokes_grade (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) (hEight : spokes G H u = 8) :
    bareDegree G u = 8 := by
  rw [← hEight]
  apply bare_grade_eq_spokes_of_no_high
  intro v hv huv
  let C := (lows H).filter (Bare G u)
  let B := insert v C
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC8 : C.card = 8 := hEight
  have hvC : v ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hv
  have hB9 : B.card = 9 := by simp [B, hvC, hC8]
  have hBH : (B ∩ H).card = 1 := by simp [B, hv, low_inter_empty hCL]
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hSub : B ⊆ univ.filter (Bare G u) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, huv⟩
    · exact mem_filter.mpr ⟨mem_univ _, hOld x hx⟩
  have hB : G.IsIndepSet B := (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 9 + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  obtain ⟨huI, hContact⟩ := retained_low_spokes_of_chain hCL (subset_insert v C) hOld hI hChain (by omega)
  rw [hC8] at hContact
  have hMark := c.marked_spoke_shortfall_budget hI (mem_sdiff.mpr ⟨hu, huI⟩) (s := 8)
    (fun w hw => c.twelve_spokes_eight hAlpha w (mem_inter.mp hw).2)
  have hMarked := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hRaw := c.effective_grade_spoke_sum hI huI
  have hSum : (∑ w ∈ I ∩ H, (bareDegree G w + spokes G H w)) ≤ 17 * (I ∩ H).card := by
    have hAt (w : Fin 67) (hw : w ∈ I ∩ H) : bareDegree G w + spokes G H w ≤ 17 := by
      have := c.twelve_grade_spoke_sum_cap hAlpha (mem_inter.mp hw).2
      split at this <;> omega
    simpa [Nat.mul_comm] using sum_le_sum hAt
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl | rfl <;> simp [hSize, rankFloor] at hFloor <;> omega

open Classical in
theorem Context.twelve_grade_spoke_sum_le_sixteen (c : Context G H)
    (hAlpha : G.indepNum = 12) {v : Fin 67} (hv : v ∈ H) :
    bareDegree G v + spokes G H v ≤ 16 := by
  have hCap := c.twelve_grade_spoke_sum_cap hAlpha hv
  split at hCap
  · have := c.twelve_eight_spokes_grade hAlpha hv (by assumption)
    omega
  · omega

open Classical in
/-- Retained highs with at most seven spokes contribute their full deficit. -/
theorem retained_high_shortfall_of_chain {A B I : Finset (Fin 67)} {m : Nat}
    (hAB : A ⊆ B) (hAH : A ⊆ H) (hSpoke : ∀ v ∈ A, spokes G H v ≤ 7)
    (hChain : EnlargementChain B I m) :
    A.card - m ≤ ∑ v ∈ I ∩ H, (8 - spokes G H v) := by
  have hLoss : (A \ I).card ≤ m := by
    have hSub : A \ I ⊆ B \ I := fun v hv =>
      mem_sdiff.mpr ⟨hAB (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
    exact (card_le_card hSub).trans (enlargement_chain_bounds hChain).2.1
  have hPart := card_sdiff_add_card_inter A I
  have hRetain : A.card - m ≤ (A ∩ I).card := by omega
  have hAt (v : Fin 67) (hv : v ∈ A ∩ I) : 1 ≤ 8 - spokes G H v := by
    have := hSpoke v (mem_inter.mp hv).1
    omega
  have hOne : (A ∩ I).card ≤ ∑ v ∈ A ∩ I, (8 - spokes G H v) := by
    simpa using sum_le_sum hAt
  have hSub : A ∩ I ⊆ I ∩ H := fun v hv =>
    mem_inter.mpr ⟨(mem_inter.mp hv).2, hAH (mem_inter.mp hv).1⟩
  exact hRetain.trans (hOne.trans (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)))

open Classical in
theorem Context.twelve_bare_grade_le_ten (c : Context G H) (hAlpha : G.indepNum = 12)
    (u : Fin 67) : bareDegree G u ≤ 10 := by
  by_contra! hBig
  have hu : u ∈ H := by
    by_contra hOut
    have := c.lowGrade u hOut
    omega
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  let A := B ∩ H
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hBSize : B.card = bareDegree G u := rfl
  have hCSize : C.card = spokes G H u := rfl
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := bare_center_low_subset u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hASub : A ⊆ H.erase u := fun v hv =>
    mem_erase.mpr ⟨fun h => huB (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
  have hAWidth : A.card ≤ 9 := by
    have h := card_le_card hASub
    rw [card_erase_of_mem hu, c.ten] at h
    omega
  have hInitial := bare_neighborhood_width (G := G) (H := H) u
  change A.card + spokes G H u = bareDegree G u at hInitial
  have hASpoke (v : Fin 67) (hv : v ∈ A) : spokes G H v ≤ 7 :=
    bare_neighbor_spokes_le_of_isolated_top hu (mem_filter.mp (mem_inter.mp hv).1).2
      (c.twelve_spokes_eight hAlpha v (mem_inter.mp hv).2)
      (c.twelve_eight_spokes_grade hAlpha (mem_inter.mp hv).2)
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (I ∩ H).card + (A \ I).card ≤ A.card + 2 * m at hWidth
  have hMax := hI.card_le_indepNum
  have hSize : I.card = bareDegree G u + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  obtain ⟨huI, hContact⟩ := retained_low_spokes_of_chain hCL hCB hOld hI hChain (by omega)
  rw [hCSize] at hContact
  have hDeficit := retained_high_shortfall_of_chain (A := A) (H := H) inter_subset_left
    inter_subset_right hASpoke hChain
  have hBudget := c.marked_spoke_shortfall_budget hI (mem_sdiff.mpr ⟨hu, huI⟩) (s := 8)
    (fun v hv => c.twelve_spokes_eight hAlpha v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hRanks : I.card = 11 ∨ I.card = 12 := by omega
  rcases hRanks with h11 | h12
  · simp [h11, rankFloor] at hFloor
    omega
  · simp [h12, rankFloor] at hFloor
    omega

#print axioms Context.twelve_bare_grade_le_ten

end
end Erdos151.Order67.TenHighThirteen
