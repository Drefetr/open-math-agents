import Order67ElevenHighThirteenAfterNine

/-! Spoke bounds for eleven highs at ordinary independence eleven. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A maximum bare neighborhood uses at least four highs. -/
theorem Context.eleven_grade_eleven_spokes_le_seven (c : Context G H)
    (hAlpha : G.indepNum = 11) {u : Fin 67} (hGrade : bareDegree G u = 11) :
    spokes G H u ≤ 7 := by
  let B := univ.filter (Bare G u)
  have hB : B.card = 11 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hWidth := c.maximum_four_highs (by omega) (by omega) hInd (by omega)
  have hHigh : (B ∩ H).card = bareContacts G H u := by
    have hEq : B ∩ H = H.filter (Bare G u) := by
      ext v
      simp [B, and_comm]
    exact congrArg card hEq
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  omega

open Classical in
/-- Adding a neighbor outside a bare low nine would start a ten-set of width at most one. -/
private theorem Context.eleven_nine_spoke_neighbors_are_low_spokes (c : Context G H)
    (hAlpha : G.indepNum = 11) {u v : Fin 67} (hu9 : spokes G H u = 9)
    (huv : G.Adj u v) : v ∈ (lows H).filter (Bare G u) := by
  let C := (lows H).filter (Bare G u)
  let B := insert v C
  by_contra hvC
  have hC : C.card = 9 := hu9
  have hB : B.card = 10 := by
    change (insert v C).card = 10
    rw [card_insert_of_notMem (show v ∉ C from hvC), hC]
  have hInd : G.IsIndepSet B := indep_insert_of_misses
    (bareNeighbors_independent G (lows H) u) fun w hw hvw =>
      (mem_filter.mp hw).2.2 ⟨v, huv.symm, hvw⟩
  have hWidth : (B ∩ H).card ≤ 1 := by
    have hSub : B ∩ H ⊆ {v} := by
      intro w hw
      obtain ⟨hwB, hwH⟩ := mem_inter.mp hw
      rcases mem_insert.mp hwB with rfl | hwC
      · exact mem_singleton_self _
      · exact False.elim ((mem_sdiff.mp (mem_filter.mp hwC).1).2 hwH)
    simpa using card_le_card hSub
  have hRaw := bareDegree_sum_eq_effective_add_excess hInd
  change (∑ w ∈ B, bareDegree G w) = effective G B + _ at hRaw
  have hCap := c.raw_rank_cap (I := B)
  rw [hAlpha] at hCap
  have hPart := card_sdiff_add_card_inter B H
  have hNonlocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor := c.local_rank_floor hInd hLocal (by omega) (by omega)
    simp [rankFloor, hB] at hFloor
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hInd hNonlocal
  have hI11 : I.card = 11 := by rw [hStep.size, hB]
  have hGain := step_high_bound (H := H) hStep
  have hFour := c.maximum_four_highs (by omega) (by omega) hI (hI11.trans hAlpha.symm)
  omega

open Classical in
private theorem Context.eleven_nine_spoke_bare_neighborhood (c : Context G H)
    (hAlpha : G.indepNum = 11) {u : Fin 67} (hu9 : spokes G H u = 9) :
    univ.filter (Bare G u) = (lows H).filter (Bare G u) := by
  apply Subset.antisymm
  · intro v hv
    exact c.eleven_nine_spoke_neighbors_are_low_spokes hAlpha hu9 (mem_filter.mp hv).2.1
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩

open Classical in
/-- The local floors exclude a nine-spoke high without a separate low-nine graph screen. -/
theorem Context.eleven_spokes_eight (c : Context G H) (hAlpha : G.indepNum = 11)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 8 := by
  have hSpoke (v : Fin 67) : spokes G H v ≤ 9 := by
    have h := c.spokes_two_below (by omega) (by omega) v
    omega
  have hGrade (v : Fin 67) : bareDegree G v + spokes G H v ≤ 18 := by
    have hBare := bare_degree_le_independence_number G v
    have hSpokeV := hSpoke v
    by_cases hv9 : spokes G H v = 9
    · have hEq := congrArg card (c.eleven_nine_spoke_bare_neighborhood hAlpha hv9)
      change bareDegree G v = spokes G H v at hEq
      omega
    by_cases hv11 : bareDegree G v = 11
    · have := c.eleven_grade_eleven_spokes_le_seven hAlpha hv11
      omega
    omega
  by_contra! hTooMany
  have hu9 : spokes G H u = 9 := by have := hSpoke u; omega
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hBC : B = C := c.eleven_nine_spoke_bare_neighborhood hAlpha hu9
  have hB : B.card = 9 := (congrArg card hBC).trans hu9
  have hBare : bareDegree G u = 9 := hB
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hChainC : EnlargementChain C I m := hBC ▸ hChain
  have hWidth := low_chain_high_bound (show C ⊆ lows H from filter_subset _ _) hChainC
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hPart := card_sdiff_add_card_inter I H
  have hHighPart := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h | h
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    have hBudget := c.bare_chain_raw_add_spoke_budget (s := 18) hu hI hChain (by omega)
      (fun v _ => hGrade v)
    omega

#print axioms Context.eleven_spokes_eight

end Erdos151.Order67.ElevenHighThirteen
