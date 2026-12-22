import Order67TenHighThirteenRigidity

/-! Initial grade and spoke bounds for ten highs at ordinary independence twelve. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem bare_grade_spoke_partition (u : Fin 67) :
    bareDegree G u = spokes G H u + bareContacts G H u := by
  simpa [bareDegree, bareContacts, spokes, lows] using
    (bareContacts_partition (I := univ) (H := H) (G := G) u).symm

open Classical in
theorem bare_grade_eq_spokes_of_no_high {u : Fin 67}
    (hNo : ∀ v ∈ H, ¬ Bare G u v) : bareDegree G u = spokes G H u := by
  have hEmpty : H.filter (Bare G u) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun v hv => (hNo v (mem_filter.mp hv).1) (mem_filter.mp hv).2
  rw [bare_grade_spoke_partition (H := H) u]
  simp [bareContacts, hEmpty]

open Classical in
/-- A selected bare neighbor cannot be bare-isolated among the highs. -/
theorem bare_neighbor_spokes_le_of_isolated_top {u v : Fin 67} {s : Nat}
    (hu : u ∈ H) (hEdge : Bare G u v) (hCap : spokes G H v ≤ s + 1)
    (hTop : spokes G H v = s + 1 → bareDegree G v = s + 1) : spokes G H v ≤ s := by
  by_contra! hBig
  have hSpoke : spokes G H v = s + 1 := by omega
  have hPart := bare_grade_spoke_partition (G := G) (H := H) v
  have hReverse : Bare G v u :=
    ⟨hEdge.1.symm, fun ⟨x, hxv, hxu⟩ => hEdge.2 ⟨x, hxu, hxv⟩⟩
  have hPos : 0 < bareContacts G H v := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hReverse⟩⟩
  have := hTop hSpoke
  omega

open Classical in
private theorem Context.twelve_large_spokes_no_high (c : Context G H)
    (hAlpha : G.indepNum = 12) {s : Nat} (hs : s = 9 ∨ s = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ s) {u v : Fin 67} (hu : u ∈ H) (hv : v ∈ H)
    (hTop : spokes G H u = s) (huv : Bare G u v) : False := by
  let C := (lows H).filter (Bare G u)
  let B := insert v C
  have hCL : C ⊆ lows H := filter_subset _ _
  have hvC : v ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hv
  have hC : C.card = s := hTop
  have hB : B.card = s + 1 := by simp [B, hvC, hC]
  have hBH : (B ∩ H).card = 1 := by simp [B, hv, low_inter_empty hCL]
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hSub : B ⊆ univ.filter (Bare G u) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, huv⟩
    · exact mem_filter.mpr ⟨mem_univ _, hOld x hx⟩
  have hInd : G.IsIndepSet B :=
    (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hMax := hI.card_le_indepNum
  have hSize : I.card = s + 1 + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hBudget := c.retained_subset_spoke_budget hu hCL (subset_insert v C) hOld hI hChain
    (by omega) (s := s) (fun w hw => hSpokes w (mem_inter.mp hw).2)
  rw [hC] at hBudget
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  rcases hs with rfl | rfl
  · have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm with rfl | rfl | rfl <;> simp [hSize, rankFloor] at hFloor <;> omega
  · have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl <;> simp [hSize, rankFloor] at hFloor <;> omega

open Classical in
private theorem Context.twelve_ten_spokes_grade (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) (hTen : spokes G H u = 10) :
    bareDegree G u = 10 := by
  rw [← hTen]
  apply bare_grade_eq_spokes_of_no_high
  intro v hv huv
  exact c.twelve_large_spokes_no_high hAlpha (Or.inr rfl)
    (fun x _ => by have := c.spokes_two_below (by omega) (by omega) x; omega) hu hv hTen huv

open Classical in
/-- There are at most nine bare low spokes at independence twelve. -/
theorem Context.twelve_spokes_nine (c : Context G H) (hAlpha : G.indepNum = 12) :
    ∀ u ∈ H, spokes G H u ≤ 9 := by
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hSpokes (v : Fin 67) : spokes G H v ≤ 10 := by
    have := c.spokes_two_below (by omega) (by omega) v
    omega
  have hC10 : C.card = 10 := by change spokes G H u = 10; have := hSpokes u; omega
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCL hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 10 + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hBudget := c.retained_spoke_budget hu hCL hOld hI hChain (by omega)
    (s := 10) (fun v _ => hSpokes v)
  rw [hC10] at hBudget
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl | rfl
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    have hW4 : (I ∩ H).card = 4 := by omega
    obtain ⟨huI, _⟩ := retained_center_contact hOld hI hChain (by omega)
    have hMarked := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
    have hLost : 8 ≤ bareContacts G (I \ H) u := by
      have hRetain : 8 ≤ (C ∩ I).card := by have := card_sdiff_add_card_inter C I; omega
      refine hRetain.trans (card_le_card ?_)
      intro v hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,
        (mem_sdiff.mp (hCL (mem_inter.mp hv).1)).2⟩, hOld v (mem_inter.mp hv).1⟩
    have hFull (v : Fin 67) (hv : v ∈ I ∩ H) : spokes G H v = 10 := by
      by_contra hNe
      have hStrict : spokes G H v < 10 := lt_of_le_of_ne (hSpokes v) hNe
      have hSum := sum_lt_sum (s := I ∩ H) (fun w _ => hSpokes w) ⟨v, hv, hStrict⟩
      have hLess : (∑ w ∈ I ∩ H, spokes G H w) < 40 := by simpa [hW4] using hSum
      omega
    have hRawCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 10)
      (fun v hv => (c.twelve_ten_spokes_grade hAlpha (mem_inter.mp hv).2 (hFull v hv)).le)
    omega

open Classical in
theorem Context.twelve_nine_spokes_grade (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) (hNine : spokes G H u = 9) :
    bareDegree G u = 9 := by
  rw [← hNine]
  exact bare_grade_eq_spokes_of_no_high fun v hv huv =>
    c.twelve_large_spokes_no_high hAlpha (Or.inl rfl) (c.twelve_spokes_nine hAlpha) hu hv hNine huv

open Classical in
/-- The bare row of a grade-twelve high selects at least eight highs. -/
theorem Context.twelve_grade_twelve_spokes_le_four (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 12) :
    spokes G H u ≤ 4 := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := B \ H
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB12 : B.card = 12 := hGrade
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp (mem_sdiff.mp hv).1).2
  have hSpoke (v : Fin 67) (hv : v ∈ B ∩ H) : spokes G H v ≤ 8 :=
    bare_neighbor_spokes_le_of_isolated_top hu (mem_filter.mp (mem_inter.mp hv).1).2
      (c.twelve_spokes_nine hAlpha v (mem_inter.mp hv).2)
      (c.twelve_nine_spokes_grade hAlpha (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter B H
  have hHigh := c.high_partition B
  have hWidth : (B ∩ H).card ≤ 10 := (card_le_card inter_subset_right).trans_eq c.ten
  have hC : C.card = spokes G H u := by
    change (B \ H).card = ((lows H).filter (Bare G u)).card
    congr 1
    ext v
    simp [B, lows]
    tauto
  have hCL : C ⊆ lows H := fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩
  have hSize : 0 < C.card := by change 0 < (B \ H).card; omega
  have hBudget := c.retained_subset_spoke_budget hu hCL (sdiff_subset (s := B) (t := H))
    hOld hB (EnlargementChain.refl B) hSize hSpoke
  rw [hC, Nat.sub_zero] at hBudget
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hB
    (ordinary_local_of_maximum_independent hB (hB12.trans hAlpha.symm)) hB12
  change 84 ≤ effective G B at hFloor
  change (B \ H).card = spokes G H u at hC
  omega

open Classical in
/-- Even with nine-spoke highs still allowed, eight spokes give grade at most ten. -/
theorem Context.twelve_eight_spokes_grade_le_ten (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) (hEight : spokes G H u = 8) :
    bareDegree G u ≤ 10 := by
  by_contra! hBig
  have hAlphaCap := (bare_degree_le_independence_number G u).trans_eq hAlpha
  have hNot12 : bareDegree G u ≠ 12 := by
    intro h12
    have := c.twelve_grade_twelve_spokes_le_four hAlpha hu h12
    omega
  have h11 : bareDegree G u = 11 := by omega
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB11 : B.card = 11 := h11
  have hC8 : C.card = 8 := hEight
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := filter_subset_filter _ (subset_univ _)
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hLowPart : B \ H = C := by ext v; simp [B, C, lows]; tauto
  have hBH : (B ∩ H).card = 3 := by
    have hPart := card_sdiff_add_card_inter B H
    rw [hLowPart, hC8] at hPart
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 11 + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hBudget := c.retained_subset_spoke_budget hu hCL hCB hOld hI hChain (by omega)
    (s := 9) (fun v hv => c.twelve_spokes_nine hAlpha v (mem_inter.mp hv).2)
  rw [hC8] at hBudget
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hm : m = 0 ∨ m = 1 := by omega
  rcases hm with rfl | rfl <;> simp [hSize, rankFloor] at hFloor <;> omega

#print axioms Context.twelve_eight_spokes_grade_le_ten

end
end Erdos151.Order67.TenHighThirteen
