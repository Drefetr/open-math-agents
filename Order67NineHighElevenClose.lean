import Order67NineHighEleven
import Order67NineHighUpperRanks
import Order67AtMostFiveHighCommon
import Order67TenAnchorResidueBudget

/-! The nine-high independence-eleven rank, using the local contact floors. -/

namespace Erdos151.Order67.NineHighUpper

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts oneContact fiber fiber_contact fiber_private
  sum_fiber_sizes induced_local_of_no_enlargement induced_incidence_bound
  fiber_card_le_two low_holder_seen swap_two four_clique_absurd)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem keep_through_enlargement {C I J : Finset (Fin 67)}
    (hStep : OrdinaryEnlargementStep G I J) : (C ∩ I).card ≤ (C ∩ J).card + 1 := by
  let S := C ∩ I
  have hLost : (S \ J).card ≤ 1 := by
    apply (card_le_card ?_).trans hStep.lost
    intro x hx
    obtain ⟨hxS, hxJ⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, hxJ⟩
  have hKeep : (S ∩ J).card ≤ (C ∩ J).card := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
  have hCount := card_sdiff_add_card_inter S J
  change (C ∩ I).card ≤ (C ∩ J).card + 1
  change (S \ J).card + (S ∩ J).card = (C ∩ I).card at hCount
  omega

open Classical in
private theorem center_contacts_of_retained_lows {C I : Finset (Fin 67)} {u : Fin 67}
    (hCL : C ⊆ lows H) (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hPositive : 0 < (C ∩ I).card) :
    u ∉ I ∧ (C ∩ I).card ≤ bareContacts G (I \ H) u := by
  obtain ⟨x, hx⟩ := card_pos.mp hPositive
  have hux := hOld x (mem_inter.mp hx).1
  refine ⟨fun hu => hI hu (mem_inter.mp hx).2 hux.1.ne hux.1, ?_⟩
  apply card_le_card
  intro x hx
  obtain ⟨hxC, hxI⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp (hCL hxC)).2⟩, hOld x hxC⟩

open Classical in
private theorem Context.exact_retained_low_budget (c : Context G H)
    {C I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I) (hPositive : 0 < (C ∩ I).card) :
    effective G I + (C ∩ I).card ≤ 5 * (I \ H).card + (∑ x ∈ I ∩ H, spokes G H x) +
      2 * (H \ I).card := by
  obtain ⟨huI, hKept⟩ := center_contacts_of_retained_lows hCL hOld hI hPositive
  have hCharge := single_le_sum (s := H \ I) (f := bareContacts G (I \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hu, huI⟩)
  have hCap := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  change effective G I + _ ≤ 5 * (I \ H).card + (∑ x ∈ I ∩ H, spokes G H x) +
    2 * (H \ I).card at hCap
  omega

open Classical in
private theorem Context.marked_raw_of_retained_lows (_c : Context G H)
    {C I : Finset (Fin 67)} {u : Fin 67} (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I) (hPositive : 0 < (C ∩ I).card) :
    effective G I + ((C ∩ I).card - 2) ≤ ∑ x ∈ I, bareDegree G x := by
  obtain ⟨huI, hKept⟩ := center_contacts_of_retained_lows hCL hOld hI hPositive
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) u
  have hCharge := single_le_sum (s := univ \ I) (f := fun y => bareContacts G I y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  omega

open Classical in
private theorem Context.eight_spoke_cap_at_eleven (c : Context G H) (hAlpha : G.indepNum = 11) :
    ∀ x ∈ H, spokes G H x ≤ 8 := by
  exact c.eleven_spokes_eight hAlpha

open Classical in
private theorem Context.ten_local_near_eight_spokes (c : Context G H) (hAlpha : G.indepNum = 11)
    {C I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 3) (hKeep : 6 ≤ (C ∩ I).card) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ11 : J.card = 11 := by have := hStep.size; omega
  have hWidthJ := AtMostFiveHigh.step_high_bound (H := H) hStep
  have hKeepJ := keep_through_enlargement (C := C) hStep
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  change 74 ≤ effective G J at hFloor
  have hBudget := c.exact_retained_low_budget hu hCL hOld hJ (by omega)
  have hSum : (∑ x ∈ J ∩ H, spokes G H x) ≤ 8 * (J ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := J ∩ H) fun x hx =>
      c.eight_spoke_cap_at_eleven hAlpha x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter J H
  have hOutside := c.high_partition J
  omega

open Classical in
private theorem Context.no_two_high_ten_near_eight_spokes (c : Context G H) (hAlpha : G.indepNum = 11)
    {C I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 2) (hKeep : 8 ≤ (C ∩ I).card) : False := by
  have hLocal := c.ten_local_near_eight_spokes hAlpha hu hCL hOld hI hI10 (by omega) (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  have hBudget := c.exact_retained_low_budget hu hCL hOld hI (by omega)
  have hSum : (∑ x ∈ I ∩ H, spokes G H x) ≤ 8 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) fun x hx =>
      c.eight_spoke_cap_at_eleven hAlpha x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter I H
  have hOutside := c.high_partition I
  omega

open Classical in
private theorem Context.eight_spoke_high_has_at_most_one_bare_peer (c : Context G H)
    (hAlpha : G.indepNum = 11) {u : Fin 67} (hu : u ∈ H) (hEight : spokes G H u = 8) :
    bareContacts G H u ≤ 1 := by
  by_contra! hMany
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hEight
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have : 1 < (H.filter (Bare G u)).card := hMany
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp this
  obtain ⟨hvH, huv⟩ := mem_filter.mp hv
  obtain ⟨hwH, huw⟩ := mem_filter.mp hw
  have hVW : ¬ G.Adj v w := fun h => huv.2 ⟨w, huw.1.symm, h.symm⟩
  have hMiss (z : Fin 67) (huz : G.Adj u z) (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj z x :=
    fun h => (hOld x hx).2 ⟨z, huz.symm, h⟩
  have hvC : v ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hvH
  have hwC : w ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hwH
  let I := insert v (insert w C)
  have hWI := indep_insert_of_misses hC (hMiss w huw.1)
  have hI : G.IsIndepSet I := indep_insert_of_misses hWI (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxC
    · exact hVW
    · exact hMiss v huv.1 x hxC)
  have hvNew : v ∉ insert w C := by simp [hvw, hvC]
  have hI10 : I.card = 10 := by rw [show I = insert v (insert w C) by rfl,
    card_insert_of_notMem hvNew, card_insert_of_notMem hwC, hC8]
  have hSub : I ∩ H ⊆ {v, w} := by
    intro x hx
    obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxI with rfl | hxI
    · exact mem_insert_self _ _
    · rcases mem_insert.mp hxI with rfl | hxC
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact ((mem_sdiff.mp (hCL hxC)).2 hxH).elim
  have hWide : (I ∩ H).card ≤ 2 := (card_le_card hSub).trans card_le_two
  have hKeep : (C ∩ I).card = 8 := by
    rw [inter_eq_left.mpr ((subset_insert w C).trans (subset_insert v (insert w C))), hC8]
  exact c.no_two_high_ten_near_eight_spokes hAlpha hu hCL hOld hI hI10 hWide (by omega)

open Classical in
private theorem bare_degree_split (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (x : Fin 67) :
    bareDegree G x = spokes G H x + bareContacts G H x := by
  simpa [spokes, lows, bareDegree, bareContacts] using
    (bareContacts_partition (I := univ) (H := H) (G := G) x).symm

open Classical in
private theorem Context.raw_with_exact_high_sum (c : Context G H) (I : Finset (Fin 67)) :
    (∑ x ∈ I, bareDegree G x) ≤ 5 * (I \ H).card + ∑ x ∈ I ∩ H, bareDegree G x := by
  have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I \ H) fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hDiff : I \ (I ∩ H) = I \ H := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [hDiff] at hSplit
  omega

open Classical in
private theorem sum_grade_add_spokes_bound {I : Finset (Fin 67)} {d : Nat}
    (hTerm : ∀ x ∈ I ∩ H, bareDegree G x + 2 * spokes G H x ≤ d) :
    (∑ x ∈ I ∩ H, bareDegree G x) + 2 * (∑ x ∈ I ∩ H, spokes G H x) ≤ d * (I ∩ H).card := by
  have hSum := sum_le_sum (s := I ∩ H) hTerm
  rw [sum_add_distrib, ← mul_sum] at hSum
  simpa [Nat.mul_comm] using hSum

open Classical in
private theorem Context.no_three_high_ten_near_eight_spokes (c : Context G H) (hAlpha : G.indepNum = 11)
    {C I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 3) (hKeep : 6 ≤ (C ∩ I).card) : False := by
  have hLocal := c.ten_local_near_eight_spokes hAlpha hu hCL hOld hI hI10 hWidth hKeep
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  have hBudget := c.exact_retained_low_budget hu hCL hOld hI (by omega)
  have hSum := sum_grade_add_spokes_bound (G := G) (H := H) (I := I) (d := 25) (fun x hx => by
    have hxH := (mem_inter.mp hx).2
    have hSpoke := c.eight_spoke_cap_at_eleven hAlpha x hxH
    by_cases hEight : spokes G H x = 8
    · have hPeer := c.eight_spoke_high_has_at_most_one_bare_peer hAlpha hxH hEight
      have hSplit := bare_degree_split G H x
      omega
    · have hGrade := bare_degree_le_independence_number G x
      omega)
  have hRaw := c.raw_with_exact_high_sum I
  have hNoExcess := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hNoExcess
  have hCharged := c.marked_raw_of_retained_lows hCL hOld hI (by omega)
  have hPart := card_sdiff_add_card_inter I H
  have hOutside := c.high_partition I
  omega

open Classical in

open Classical in
private theorem Context.near_eight_meets_high_at_eleven (c : Context G H) (hAlpha : G.indepNum = 11)
    {C J : Finset (Fin 67)} {u v : Fin 67} (hu : u ∈ H) (hv : v ∈ H) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H)
    (hJ8 : J.card = 8) (hKeep : 7 ≤ (C ∩ J).card) : 0 < ordinaryContacts G J v := by
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
    intro hAdj
    have hPos : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hAdj⟩⟩
    omega
  have hvJ : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
  let I := insert v J
  have hI : G.IsIndepSet I := indep_insert_of_misses hJ hMiss
  have hI9 : I.card = 9 := by simp [I, hvJ, hJ8]
  have hWidth : (I ∩ H).card ≤ 1 := by
    have hSub : I ∩ H ⊆ {v} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxJ
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (hJL hxJ)).2 hxH).elim
    simpa using card_le_card hSub
  have hNonlocal : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    change 52 ≤ effective G I at hFloor
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    have hCap := c.raw_rank_cap (I := I)
    rw [hAlpha] at hCap
    have hPart := card_sdiff_add_card_inter I H
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
  have hK10 : K.card = 10 := by have := hStep.size; omega
  have hWidthK := AtMostFiveHigh.step_high_bound (H := H) hStep
  have hKeepI : (C ∩ J).card ≤ (C ∩ I).card := card_le_card (by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_insert_of_mem (mem_inter.mp hx).2⟩)
  have hKeepK := keep_through_enlargement (C := C) hStep
  exact c.no_three_high_ten_near_eight_spokes hAlpha hu hCL hOld hK hK10 (by omega) (by omega)

open Classical in
private theorem Context.eight_spoke_high_misses_highs (c : Context G H) (hAlpha : G.indepNum = 11)
    {u : Fin 67} (hu : u ∈ H) (hEight : spokes G H u = 8) : ∀ v ∈ H, ¬ G.Adj u v := by
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hEight
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  intro v hv huv
  have hPos := c.near_eight_meets_high_at_eleven hAlpha hu hv hCL hOld hC hCL hC8 (by simp [hC8])
  obtain ⟨x, hx⟩ := card_pos.mp hPos
  obtain ⟨hxC, hvx⟩ := mem_filter.mp hx
  exact (hOld x hxC).2 ⟨v, huv.symm, hvx⟩

open Classical in
private theorem Context.bare_grade_ten_at_eleven (c : Context G H) (hAlpha : G.indepNum = 11) :
    ∀ u, bareDegree G u ≤ 10 := by
  intro u
  by_contra! hBig
  have huMax := bare_degree_le_independence_number G u
  have hu11 : bareDegree G u = 11 := by omega
  have huH : u ∈ H := by
    by_contra hu
    have := c.lowGrade u hu
    omega
  let I := univ.filter (Bare G u)
  have hI11 : I.card = 11 := hu11
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hSpoke (x : Fin 67) (hx : x ∈ I ∩ H) : spokes G H x ≤ 7 := by
    have hxH := (mem_inter.mp hx).2
    have hAt := c.eight_spoke_cap_at_eleven hAlpha x hxH
    by_contra! hxBig
    have hx8 : spokes G H x = 8 := by omega
    exact c.eight_spoke_high_misses_highs hAlpha hxH hx8 u huH (mem_filter.mp (mem_inter.mp hx).1).2.1.symm
  have hCap := c.effective_rank_cap hI hSpoke
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
  change 74 ≤ effective G I at hFloor
  have hPart := card_sdiff_add_card_inter I H
  have hOutside := c.high_partition I
  omega

open Classical in
/-- A seven-spoke high cannot have bare degree ten at independence twelve. -/
theorem Context.eleven_seven_spokes_grade_le_nine (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    {u : Fin 67} (hu : u ∈ H) (hSeven : spokes G H u = 7) :
    bareDegree G u ≤ 9 := by
  by_contra! hLarge
  have hU : bareDegree G u = 10 := by have h := hGrade u hu; omega
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = 10 := hU
  have hC : C.card = 7 := hSeven
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hBH : (B ∩ H).card = 3 := by
    have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
    have hEq : B ∩ H = H.filter (Bare G u) := by
      ext x
      simp [B, and_comm]
    rw [hEq]
    change bareContacts G H u = 3
    omega
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hBare (x : Fin 67) (hx : x ∈ B) : Bare G u x := (mem_filter.mp hx).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hUpper := hI.card_le_indepNum
  have hm : m ≤ 1 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hBare hI hChain (by omega)
    (s := 10) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hBudget := c.retained_subset_spoke_budget hu hCLow hCB hOld hI hChain
    (by omega) (s := 8) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 10 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 := by omega
  rcases hCases with rfl | rfl <;> simp [rankFloor] at hFloor <;> omega


open Classical in
private theorem Context.four_high_ten_local_near_eight (c : Context G H)
    (hAlpha : G.indepNum = 11)
    {C I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hKeep : 6 ≤ (C ∩ I).card) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ11 : J.card = 11 := by have := hStep.size; omega
  have hWidthJ := AtMostFiveHigh.step_high_bound (H := H) hStep
  have hKeepJ := keep_through_enlargement (C := C) hStep
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  change 74 ≤ effective G J at hFloor
  have hBudget := c.exact_retained_low_budget hu hCL hOld hJ (by omega)
  have hEach (x : Fin 67) (hx : x ∈ J ∩ H) : spokes G H x ≤ 8 :=
    c.eight_spoke_cap_at_eleven hAlpha x (mem_inter.mp hx).2
  have hSum := sum_le_sum (s := J ∩ H) hEach
  simp only [sum_const, smul_eq_mul] at hSum
  have hPart := card_sdiff_add_card_inter J H
  have hOutside := c.high_partition J
  have hJWidth : (J ∩ H).card = 6 := by omega
  have hEq : (∑ x ∈ J ∩ H, spokes G H x) = ∑ _x ∈ J ∩ H, (8 : Nat) := by
    simp only [sum_const, smul_eq_mul]
    omega
  have hAll := (sum_eq_sum_iff_of_le hEach).mp hEq
  have hCap := independent_bare_sum_high_low_cap (I := J) c.lowGrade (r := 8)
    (fun x hx => by
      have hxH := (mem_inter.mp hx).2
      have hEight := hAll x hx
      have hMiss := c.eight_spoke_high_misses_highs hAlpha hxH (hAll x hx)
      have hZero : bareContacts G H x = 0 := by
        change (H.filter (Bare G x)).card = 0
        rw [filter_false_of_mem (fun y hy hb => hMiss y hy hb.1), card_empty]
      have hSplit := bare_degree_split G H x
      omega)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  omega

open Classical in
private theorem Context.no_four_high_ten_near_eight_spokes (c : Context G H) (hAlpha : G.indepNum = 11)
    {C I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hKeep : 6 ≤ (C ∩ I).card) : False := by
  by_cases hSmall : (I ∩ H).card ≤ 3
  · exact c.no_three_high_ten_near_eight_spokes hAlpha hu hCL hOld hI hI10 hSmall hKeep
  have hLocal := c.four_high_ten_local_near_eight hAlpha hu hCL hOld hI hI10 hWidth hKeep
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  have hBudget := c.exact_retained_low_budget hu hCL hOld hI (by omega)
  have hSum := sum_le_sum (s := I ∩ H)
    (f := fun x => bareDegree G x + spokes G H x) (g := fun _ => 16) (fun x hx => by
    have hxH := (mem_inter.mp hx).2
    have hSpoke := c.eight_spoke_cap_at_eleven hAlpha x hxH
    by_cases hEight : spokes G H x = 8
    · have hMissing := c.eight_spoke_high_misses_highs hAlpha hxH hEight
      have hZero : bareContacts G H x = 0 := by
        change (H.filter (Bare G x)).card = 0
        rw [filter_false_of_mem (fun y hy hb => hMissing y hy hb.1), card_empty]
      have hSplit := bare_degree_split G H x
      omega
    · by_cases hSeven : spokes G H x = 7
      · have hGrade10 (v : Fin 67) (_ : v ∈ H) : bareDegree G v ≤ 10 :=
          c.bare_grade_ten_at_eleven hAlpha v
        have hGrade := c.eleven_seven_spokes_grade_le_nine hAlpha
          (c.eight_spoke_cap_at_eleven hAlpha) hGrade10 hxH hSeven
        omega
      · have hGrade := c.bare_grade_ten_at_eleven hAlpha x
        omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  have hRaw := c.raw_with_exact_high_sum I
  have hCharged := c.marked_raw_of_retained_lows hCL hOld hI (by omega)
  have hPart := card_sdiff_add_card_inter I H
  have hOutside := c.high_partition I
  omega

open Classical in
private theorem Context.no_low_nine_near_eight_spokes (c : Context G H) (hAlpha : G.indepNum = 11)
    {C I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hIL : I ⊆ lows H) (hKeep : 7 ≤ (C ∩ I).card) : False := by
  have hNonlocal : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hCap := c.low_raw_cap hIL
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
  have hJ10 : J.card = 10 := by have := hStep.size; omega
  have hWidth := AtMostFiveHigh.step_high_bound (H := H) hStep
  rw [AtMostFiveHigh.low_inter_empty hIL, card_empty, zero_add] at hWidth
  have hKeepJ := keep_through_enlargement (C := C) hStep
  exact c.no_three_high_ten_near_eight_spokes hAlpha hu hCL hOld hJ hJ10 (by omega) (by omega)

open Classical in
private theorem Context.singleton_high_fiber_is_clique (c : Context G H) (hAlpha : G.indepNum = 11)
    {C : Finset (Fin 67)} {u a : Fin 67} (hu : u ∈ H) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hC : G.IsIndepSet C) (hC8 : C.card = 8) (ha : a ∈ C) :
    G.IsClique (fiber G C H a : Set (Fin 67)) := by
  intro x hx y hy hxy
  by_contra hNonedge
  have hxOut : x ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 (mem_filter.mp hx).1
  have hyOut : y ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 (mem_filter.mp hy).1
  let I := insert x (insert y (C.erase a))
  obtain ⟨hI, hSize⟩ := swap_two hC ha (fiber_private hx hxOut) (fiber_private hy hyOut) hxy hNonedge
  have hI9 : I.card = 9 := by change I.card = C.card + 1 at hSize; omega
  have hWidth : (I ∩ H).card ≤ 2 := by
    have hSub : I ∩ H ⊆ {x, y} := by
      intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvI with rfl | hvI
      · exact mem_insert_self _ _
      · rcases mem_insert.mp hvI with rfl | hvOld
        · exact mem_insert_of_mem (mem_singleton_self _)
        · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hvOld))).2 hvH).elim
    exact (card_le_card hSub).trans card_le_two
  have hKeep : 7 ≤ (C ∩ I).card := by
    have hSub : C.erase a ⊆ C ∩ I := fun v hv =>
      mem_inter.mpr ⟨mem_of_mem_erase hv, mem_insert_of_mem (mem_insert_of_mem hv)⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem ha, hC8] at h
    exact h
  have hNonlocal : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    change 52 ≤ effective G I at hFloor
    have hBudget := c.marked_raw_of_retained_lows (I := I) hCL hOld hI (by omega)
    have hCap := independent_bare_sum_high_low_cap (I := I) c.lowGrade
      (fun v _ => c.bare_grade_ten_at_eleven hAlpha v)
    have hPart := card_sdiff_add_card_inter I H
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step (I := I) hI hNonlocal
  have hJ10 : J.card = 10 := by have := hStep.size; omega
  have hWidthJ := AtMostFiveHigh.step_high_bound (H := H) (I := I) hStep
  have hKeepJ := keep_through_enlargement (C := C) (I := I) hStep
  exact c.no_four_high_ten_near_eight_spokes hAlpha hu hCL hOld hJ hJ10 (by omega) (by omega)

open Classical in
private theorem Context.seven_spoke_cap_at_eleven (c : Context G H) (hAlpha : G.indepNum = 11) :
    ∀ u ∈ H, spokes G H u ≤ 7 := by
  intro u hu
  by_contra! hBig
  have hC8' := c.eight_spoke_cap_at_eleven hAlpha u hu
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := by change C.card ≤ 8 at hC8'; change 7 < C.card at hBig; omega
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hNo : ¬ AtMostFiveHigh.enlargesIn G C (lows H) := by
    rintro ⟨I, hIL, hI, hSize, hLost⟩
    have hRetain := card_sdiff_add_card_inter C I
    exact c.no_low_nine_near_eight_spokes hAlpha hu hCL hOld hI (by omega) hIL (by omega)
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hC hCL hNo
  let q := (oneContact G C (lows H \ C)).card
  let s := (oneContact G C H).card
  let d := ordinaryContacts G C
  have hBoth (a : Fin 67) (ha : a ∈ C) :
      (fiber G C (lows H \ C) a).card + (fiber G C H a).card ≤ 2 := by
    let P := fiber G C (lows H \ C) a
    let U := fiber G C H a
    have hP := hFib a ha
    have hU := c.singleton_high_fiber_is_clique hAlpha hu hCL hOld hC hC8 ha
    have hBridge (v : Fin 67) (hv : v ∈ U) (x : Fin 67) (hx : x ∈ P) : G.Adj v x :=
      low_holder_seen hC hCL hC8 ha hv hx (fun K hKL hK hK8 hKeep =>
        c.near_eight_meets_high_at_eleven hAlpha hu (mem_filter.mp hv).1 hCL hOld hK hKL hK8 hKeep)
    have hDis : Disjoint P U := Finset.disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2 (mem_filter.mp hy).1
    have hClique : G.IsClique ((P ∪ U : Finset (Fin 67)) : Set (Fin 67)) := by
      intro x hx y hy hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hP hx hy hxy
      · exact (hBridge y hy x hx).symm
      · exact hBridge x hx y hy
      · exact hU hx hy hxy
    change P.card + U.card ≤ 2
    rw [← card_union_of_disjoint hDis]
    by_contra! hBig
    obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (show 3 ≤ (P ∪ U).card by omega)
    have hTri : G.IsNClique 3 T := ⟨hClique.subset (coe_subset.mpr hT), hT3⟩
    have hAdj (x : Fin 67) (hx : x ∈ T) : G.Adj a x := by
      rcases mem_union.mp (hT hx) with hxP | hxU
      · exact (fiber_contact hxP).2.symm
      · exact (fiber_contact hxU).2.symm
    exact c.fourFree _ (hTri.insert (a := a) hAdj)
  have hQS : q + s ≤ 16 := by
    have h := sum_le_sum (s := C) hBoth
    rw [sum_add_distrib, sum_fiber_sizes G C (lows H \ C), sum_fiber_sizes G C H,
      sum_const, smul_eq_mul, hC8] at h
    exact h
  have hLowInc := induced_incidence_bound hC hCL hDom
  change 2 * ((lows H).card - C.card) ≤ (∑ x ∈ C, ordinaryContacts G (lows H) x) + q at hLowInc
  rw [c.low_size, hC8] at hLowInc
  have hTotal : (∑ x ∈ C, G.degree x) ≤ 104 := by
    simpa [hC8] using (sum_le_sum (s := C) fun x _ => c.degree x)
  have hSplit : (∑ x ∈ C, ordinaryContacts G (lows H) x) + (∑ v ∈ H, d v) = ∑ x ∈ C, G.degree x := by
    have hCross : (∑ v ∈ H, d v) = ∑ x ∈ C, ordinaryContacts G H x :=
      sum_induced_cross_contacts_comm C H
    rw [hCross, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => ordinary_degree_high_low_partition G H x
  have hCenter : d u = 8 := by
    change (C.filter (G.Adj u)).card = 8
    rw [filter_eq_self.mpr (fun x hx => (hOld x hx).1), hC8]
  have hPeer8 : (H.erase u).card = 8 := by rw [card_erase_of_mem hu, c.nine]
  have hEach (x : Fin 67) (hx : x ∈ H.erase u) : 0 < d x :=
    c.near_eight_meets_high_at_eleven hAlpha hu (mem_of_mem_erase hx) hCL hOld hC hCL hC8 (by simp [hC8])
  have hPeerAtLeast : 8 ≤ ∑ x ∈ H.erase u, d x := by
    simpa [hPeer8] using (sum_le_sum (s := H.erase u) fun x hx => Nat.succ_le_of_lt (hEach x hx))
  have hTerm (x : Fin 67) (hx : x ∈ H.erase u) : 2 ≤ d x + (if d x = 1 then 1 else 0) := by
    have := hEach x hx
    split <;> omega
  have hPeerSum := sum_le_sum (s := H.erase u) hTerm
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, mul_one, hPeer8] at hPeerSum
  have hSingle : ((H.erase u).filter (fun x => d x = 1)).card ≤ s := by
    exact card_le_card (filter_subset_filter (fun x => d x = 1) (erase_subset _ _))
  have hUnsplit := sum_erase_add H d hu
  omega

open Classical in
theorem Context.eleven_impossible (c : Context G H) (hAlpha : G.indepNum = 11) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI11 : I.card = 11 := hMax.card_eq.trans hAlpha
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI hMax.card_eq) hI11
  change 74 ≤ effective G I at hFloor
  have hCap := c.effective_rank_cap hI
    (fun x hx => c.seven_spoke_cap_at_eleven hAlpha x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter I H
  have hOutside := c.high_partition I
  omega

#print axioms Context.eleven_impossible

end Erdos151.Order67.NineHighUpper
