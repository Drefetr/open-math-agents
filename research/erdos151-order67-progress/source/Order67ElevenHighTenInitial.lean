import Order67ElevenHighThirteenInitial

/-! Initial spoke restrictions for eleven highs at ordinary independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.ten_maximum_width_ge_three (c : Context G H) (hAlpha : G.indepNum = 10)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hSize : I.card = 10) :
    3 ≤ (I ∩ H).card := by
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hSize.trans hAlpha.symm)) hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := c.raw_rank_cap (I := I)
  have hPart := card_sdiff_add_card_inter I H
  rw [hAlpha] at hCap
  omega

open Classical in
theorem Context.ten_low_independence_le_eight (c : Context G H) (hAlpha : G.indepNum = 10)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hLow : I ⊆ lows H) : I.card ≤ 8 := by
  by_contra! hLarge
  obtain ⟨C, hCI, hC9⟩ := exists_subset_card_eq hLarge
  have hC := hI.mono (coe_subset.mpr hCI)
  have hCL := hCI.trans hLow
  have hLocal : OrdinaryLocal G C := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hC hNot
    have hJ10 : J.card = 10 := by rw [hStep.size, hC9]
    have hWidth := step_high_bound (H := H) hStep
    rw [low_inter_empty hCL, card_empty, zero_add] at hWidth
    have hLower := c.ten_maximum_width_ge_three hAlpha hJ hJ10
    omega
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal hC9
  have hRaw := bareDegree_sum_eq_effective_add_excess hC
  have hCap := c.low_raw_cap hCL
  omega

open Classical in
theorem Context.ten_spokes_at_most_eight (c : Context G H) (hAlpha : G.indepNum = 10)
    (u : Fin 67) : spokes G H u ≤ 8 :=
  c.ten_low_independence_le_eight hAlpha (bareNeighbors_independent G (lows H) u)
    (filter_subset _ _)

open Classical in
/-- Every ordinary neighbor of a vertex of maximum bare degree is bare. -/
theorem Context.ten_grade_ten_adj_bare (_c : Context G H) (hAlpha : G.indepNum = 10)
    {u v : Fin 67} (hu10 : bareDegree G u = 10) (huv : G.Adj u v) : Bare G u v := by
  by_contra hn
  let B := univ.filter (Bare G u)
  have hB10 : B.card = 10 := hu10
  have hvB : v ∉ B := fun hv => hn (mem_filter.mp hv).2
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hI := indep_insert_of_misses hB (fun w hw hvw =>
    (mem_filter.mp hw).2.2 ⟨v, huv.symm, hvw⟩)
  have hUpper := hI.card_le_indepNum
  rw [card_insert_of_notMem hvB, hB10, hAlpha] at hUpper
  omega

open Classical in
theorem Context.ten_grade_ten_ordinary_degree (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu10 : bareDegree G u = 10) : G.degree u = 10 := by
  rw [← G.card_neighborFinset_eq_degree, ← hu10]
  apply congrArg card
  ext v
  simp only [mem_neighborFinset, mem_filter, mem_univ, true_and]
  exact ⟨c.ten_grade_ten_adj_bare hAlpha hu10, And.left⟩

open Classical in
theorem Context.ten_grade_ten_spokes_at_most_five (c : Context G H)
    (hAlpha : G.indepNum = 10) {u : Fin 67} (hu10 : bareDegree G u = 10) :
    spokes G H u ≤ 5 := by
  let B := univ.filter (Bare G u)
  have hB10 : B.card = 10 := hu10
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hLow : (B \ H).card = spokes G H u := by
    change (B \ H).card = ((lows H).filter (Bare G u)).card
    apply congrArg card
    ext v
    simp [B, lows, and_comm]
  have hCap := c.retained_raw_budget (C := B) (u := u) (s := 10)
    (fun _ hv => (mem_filter.mp hv).2) hB (.refl B) (by omega)
    (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hB
    (ordinary_local_of_maximum_independent hB (hB10.trans hAlpha.symm)) hB10
  change 63 ≤ effective G B at hFloor
  have hPart := card_sdiff_add_card_inter B H
  omega

open Classical in
/-- An eight-spoke vertex has only its eight bare low neighbors. -/
theorem Context.ten_eight_spoke_neighbors_are_low_spokes (c : Context G H)
    (hAlpha : G.indepNum = 10) {u y : Fin 67} (hu8 : spokes G H u = 8)
    (huy : G.Adj u y) : y ∈ (lows H).filter (Bare G u) := by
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
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    have hCap := c.raw_rank_cap (I := B)
    rw [hAlpha] at hCap
    have hPart := card_sdiff_add_card_inter B H
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hB9]
  have hWidth := step_high_bound (H := H) hStep
  have hLost : (C \ I).card ≤ 1 :=
    (card_le_card (show C \ I ⊆ B \ I from fun v hv =>
      mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩)).trans hStep.lost
  have hKeep : 7 ≤ (C ∩ I).card := by
    have hCut := card_sdiff_add_card_inter C I
    omega
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := fun hu =>
    let huv := (mem_filter.mp (mem_inter.mp hv).1).2.1
    hI hu (mem_inter.mp hv).2 huv.ne huv
  have hSub : C ∩ I ⊆ I.filter (Bare G u) := fun w hw =>
    mem_filter.mpr ⟨(mem_inter.mp hw).2, (mem_filter.mp (mem_inter.mp hw).1).2⟩
  have hQ : 7 ≤ bareContacts G I u := hKeep.trans (card_le_card hSub)
  have hExcess := single_le_sum (f := fun w => bareContacts G I w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.ten_eight_spoke_grade (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu8 : spokes G H u = 8) : bareDegree G u = 8 := by
  rw [← hu8]
  apply congrArg card
  ext v
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => mem_filter.mp (c.ten_eight_spoke_neighbors_are_low_spokes hAlpha hu8 h.1),
    And.right⟩

#print axioms Context.ten_maximum_width_ge_three
#print axioms Context.ten_low_independence_le_eight
#print axioms Context.ten_spokes_at_most_eight
#print axioms Context.ten_grade_ten_spokes_at_most_five
#print axioms Context.ten_grade_ten_ordinary_degree
#print axioms Context.ten_eight_spoke_neighbors_are_low_spokes
#print axioms Context.ten_eight_spoke_grade

end Erdos151.Order67.ElevenHighThirteen
