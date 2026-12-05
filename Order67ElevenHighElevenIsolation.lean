import Order67ElevenHighThirteenAfterNine

/-! An eight-spoke high at independence eleven has exactly its eight bare low neighbors. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Combine the marked spoke cap with the centered excess in the raw degree sum. -/
theorem Context.raw_add_spoke_budget (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} {s : Nat}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I)
    (hGrade : ∀ v ∈ I ∩ H, bareDegree G v + spokes G H v ≤ s) :
    2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) +
      (∑ v ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) v)) ≤
    10 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  let S := I ∩ H
  have hMark := c.marked_spoke_budget hI hu
  change effective G I + bareContacts G (I \ H) u +
    (∑ v ∈ (H \ I).erase u, (2 - bareContacts G S v)) ≤
      5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hRawSplit
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hExcess := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩)
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hSel := sum_le_sum (s := S) hGrade
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm S.card s] at hSel
  change 2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) +
    (∑ v ∈ (H \ I).erase u, (2 - bareContacts G S v)) ≤
      10 * (I \ H).card + s * S.card + 2 * (H \ I).card
  omega

open Classical in
private theorem full_bare_neighborhood_high_count (u : Fin 67) :
    ((univ.filter (Bare G u)) ∩ H).card = bareContacts G H u := by
  have hEq : (univ.filter (Bare G u)) ∩ H = H.filter (Bare G u) := by
    ext v
    simp [and_comm]
  exact congrArg card hEq

open Classical in
theorem Context.eleven_grade_eleven_spokes_le_six (c : Context G H)
    (hAlpha : G.indepNum = 11) {u : Fin 67} (hGrade : bareDegree G u = 11) :
    spokes G H u ≤ 6 := by
  let B := univ.filter (Bare G u)
  have hB : B.card = 11 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hLocal := ordinary_local_of_maximum_independent hInd (hB.trans hAlpha.symm)
  have hFloor := c.local_rank_floor hInd hLocal (by omega) (by omega)
  simp [rankFloor, hB] at hFloor
  have hPart := bare_grade_spoke_split (G := G) (H := H) u
  have hWidth : (B ∩ H).card = bareContacts G H u :=
    full_bare_neighborhood_high_count (G := G) (H := H) u
  have hCut := card_sdiff_add_card_inter B H
  have hRaw := c.retained_raw_budget (C := B) (u := u) (s := 11)
    (fun _ hv => (mem_filter.mp hv).2) hInd (EnlargementChain.refl B) (by omega)
    (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
  omega

open Classical in
theorem Context.eleven_eight_spokes_grade_le_nine (c : Context G H)
    (hAlpha : G.indepNum = 11) {u : Fin 67} (hu8 : spokes G H u = 8) :
    bareDegree G u ≤ 9 := by
  by_contra! hLarge
  have hTop := bare_degree_le_independence_number G u
  have hGrade : bareDegree G u = 10 := by
    by_contra hNe
    have hSix := c.eleven_grade_eleven_spokes_le_six hAlpha (u := u) (by omega)
    omega
  let B := univ.filter (Bare G u)
  have hB : B.card = 10 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hPart := bare_grade_spoke_split (G := G) (H := H) u
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [show (B ∩ H).card = bareContacts G H u from
    full_bare_neighborhood_high_count (G := G) (H := H) u] at hWidth
  have hCut := card_sdiff_add_card_inter I H
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hRaw := c.retained_raw_budget (C := B) (u := u) (s := 11)
    (fun _ hv => (mem_filter.mp hv).2) hI hChain (by omega)
    (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
  have hCases : I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h <;> simp [rankFloor, h] at hFloor <;> omega

theorem Context.eleven_grade_add_spokes_le_seventeen (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u + spokes G H u ≤ 17 := by
  have hTop := bare_degree_le_independence_number G u
  have hCap := hSpokes u hu
  by_cases hGrade : bareDegree G u = 11
  · have := c.eleven_grade_eleven_spokes_le_six hAlpha hGrade
    omega
  by_cases hEight : spokes G H u = 8
  · have := c.eleven_eight_spokes_grade_le_nine hAlpha hEight
    omega
  omega

open Classical in
theorem Context.eleven_eight_spoke_neighbors_are_low_spokes (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {u y : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (huy : G.Adj u y) :
    y ∈ (lows H).filter (Bare G u) := by
  let C := (lows H).filter (Bare G u)
  let B := insert y C
  by_contra hyC
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hB9 : B.card = 9 := by
    change (insert y C).card = 9
    rw [card_insert_of_notMem (show y ∉ C from hyC), hC8]
  have hB : G.IsIndepSet B := indep_insert_of_misses hC fun v hv hyv =>
    (mem_filter.mp hv).2.2 ⟨y, huy.symm, hyv⟩
  have hBH : (B ∩ H).card ≤ 1 := by
    have hSub : B ∩ H ⊆ {y} := by
      intro v hv
      obtain ⟨hvB, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvB with rfl | hvC
      · exact mem_singleton_self _
      · exact False.elim ((mem_sdiff.mp (hCL hvC)).2 hvH)
    simpa using card_le_card hSub
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hKeep := enlargement_chain_retains_lows hChain (empty_subset B)
    (show C ⊆ B from subset_insert _ _) (by simp)
  simp at hKeep
  have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro v hv
    obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp (hCL hvC)).2⟩,
      (mem_filter.mp hvC).2⟩
  have hQ : 8 - m ≤ bareContacts G (I \ H) u := by
    have h := card_le_card hSub
    change (C ∩ I).card ≤ bareContacts G (I \ H) u at h
    omega
  have hP : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have huI : u ∉ I := by
    intro h
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
    obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
    have huv := (mem_filter.mp hvC).2.1
    exact hI h hvI huv.ne huv
  have hCap := c.raw_add_spoke_budget (s := 17) hI (mem_sdiff.mpr ⟨hu, huI⟩)
    (fun v hv => c.eleven_grade_add_spokes_le_seventeen hAlpha hSpokes (mem_inter.mp hv).2)
  have hCut := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h | h
  · simp [rankFloor, h] at hFloor
    have hRawCap := c.raw_rank_cap (I := I)
    rw [hAlpha] at hRawCap
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega

#print axioms Context.eleven_grade_add_spokes_le_seventeen
#print axioms Context.eleven_eight_spoke_neighbors_are_low_spokes

end Erdos151.Order67.ElevenHighThirteen
