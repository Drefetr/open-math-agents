import Order67NineHighUpperRanks

/-! Nine highs at ordinary independence twelve. -/
namespace Erdos151.Order67.NineHighUpper
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Two enlargements from a−2 bare lows exclude that many spokes. -/
theorem Context.twelve_spokes_nine (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 12)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u + 3 ≤ a := by
  by_contra! hLarge
  let N := (lows H).filter (Bare G u)
  have hN : a - 2 ≤ N.card := by change a - 2 ≤ spokes G H u; omega
  obtain ⟨C, hCN, hCSize⟩ := exists_subset_card_eq hN
  have hC : G.IsIndepSet C := (bareNeighbors_independent G (lows H) u).mono (coe_subset.mpr hCN)
  have hCLow : C ⊆ lows H := hCN.trans (filter_subset _ _)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp (hCN hx)).2
  have hCNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    have hCap := c.low_raw_cap hCLow
    have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal (by omega)
    omega
  obtain ⟨J, hJ, hStep1⟩ := exists_ordinary_enlargement_step hC hCNot
  have hJWidth : (J ∩ H).card ≤ 2 := by
    have h := step_high_bound (H := H) hStep1
    rw [low_inter_empty hCLow] at h
    simp at h
    omega
  have hJNot : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    have hCap := c.raw_rank_cap (I := J)
    rw [hAlpha, ha] at hCap
    have hPart := card_sdiff_add_card_inter J H
    have hJSize := hStep1.size
    have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal (by omega)
    omega
  obtain ⟨K, hK, hStep2⟩ := exists_ordinary_enlargement_step hJ hJNot
  have hChain : EnlargementChain C K 2 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.refl K))
  have hKSize : K.card = a := by have h1 := hStep1.size; have h2 := hStep2.size; omega
  have hWidth := low_chain_high_bound hCLow hChain
  have hBudget := c.retained_spoke_budget hu hCLow hOld hK hChain (by omega)
    (s := a - 2) (fun v hv => by
      have h := c.spokes_two_below (by rw [hAlpha]; omega)
        (by rw [hAlpha]; omega) v
      omega)
  simp only [ha] at hBudget
  have hPart := card_sdiff_add_card_inter K H
  have hHigh := c.high_partition K
  have hLocal := ordinary_local_of_maximum_independent hK (by omega)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hK hLocal (by omega)
  change 84 ≤ effective G K at hFloor
  omega



open Classical in
/-- A nine-spoke center cannot start a row with one bare high neighbor. -/
theorem Context.twelve_nine_spokes_no_high (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {u y : Fin 67} (hu : u ∈ H) (hy : y ∈ H)
    (hNine : spokes G H u = 9) (huy : Bare G u y) : False := by
  let C := (lows H).filter (Bare G u)
  let B := insert y C
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hyC : y ∉ C := fun h => (mem_sdiff.mp (hCLow h)).2 hy
  have hC : C.card = 9 := hNine
  have hB : B.card = 10 := by simp [B, hyC, hC]
  have hBH : (B ∩ H).card = 1 := by
    have hCH : C ∩ H = ∅ := low_inter_empty hCLow
    simp [B, insert_inter, hy, hCH]
  have hSub : B ⊆ univ.filter (Bare G u) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, huy⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hInd : G.IsIndepSet B :=
    (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hUpper := hI.card_le_indepNum
  have hm : m ≤ 2 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hBudget := c.retained_subset_spoke_budget hu hCLow (subset_insert y C) hOld hI hChain
    (by omega) (s := 9) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 10 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hCases with rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega


open Classical in
theorem Context.twelve_nine_spokes_grade (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hNine : spokes G H u = 9) :
    bareDegree G u = 9 := by
  have hEmpty : (H.filter (Bare G u)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyH, huy⟩ := mem_filter.mp hy
    exact c.twelve_nine_spokes_no_high hAlpha hSpokes hu hyH hNine huy
  have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
    simpa [bareDegree, bareContacts, spokes, lows] using
      (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
  have hZero : bareContacts G H u = 0 := by simp [bareContacts, hEmpty]
  omega



open Classical in
/-- Starting with nine bare lows, each possible terminal violates its floor. -/
theorem Context.twelve_low_nine_nonlocal (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {C I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hu : u ∈ H) (hC : C.card = 9) (hCLow : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hm : 1 ≤ m ∧ m ≤ 3) :
    ¬ OrdinaryLocal G I := by
  intro hLocal
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCLow hChain
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hOld hI hChain (by omega)
    (s := 12) (fun v hv => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hMarked := c.retained_spoke_budget hu hCLow hOld hI hChain (by omega)
    (s := 9) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 9 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with rfl | rfl | rfl
  · simp [rankFloor] at hFloor
    omega
  · simp [rankFloor] at hFloor
    have hEach := c.retained_nine_equality hu hC hCLow hOld hI hChain (Or.inl rfl) hSpokes (by simpa using hFloor)
    have hTight := c.retained_raw_budget hOld hI hChain (by omega) (s := 9)
      (fun v hv => (c.twelve_nine_spokes_grade hAlpha hSpokes (mem_inter.mp hv).2 (hEach v hv)).le)
    omega
  · simp [rankFloor] at hFloor
    have hEach := c.retained_nine_equality hu hC hCLow hOld hI hChain (Or.inr rfl) hSpokes (by simpa using hFloor)
    have hTight := c.retained_raw_budget hOld hI hChain (by omega) (s := 9)
      (fun v hv => (c.twelve_nine_spokes_grade hAlpha hSpokes (mem_inter.mp hv).2 (hEach v hv)).le)
    omega



open Classical in
theorem Context.twelve_spokes_eight (c : Context G H) (hAlpha : G.indepNum = 12) :
    ∀ v ∈ H, spokes G H v ≤ 8 := by
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 9 := by
    have h := c.twelve_spokes_nine hAlpha rfl hv
    omega
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC : C.card = 9 := by change spokes G H u = 9; have h := hSpokes u hu; omega
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hInd
    have hCap := c.low_raw_cap hCLow
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hInd hLocal hC
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hm : 1 ≤ m ∧ m ≤ 3 := by
    constructor
    · by_contra! h
      have hm0 : m = 0 := by omega
      subst m
      cases hChain
      exact hNot hLocal
    · omega
  exact c.twelve_low_nine_nonlocal hAlpha hSpokes hu hC hCLow hOld hI hChain hm hLocal


open Classical in
/-- At independence twelve no high has twelve bare neighbors. -/
theorem Context.twelve_bare_grade_le_eleven (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 11 := by
  by_contra! hLarge
  have hGrade : bareDegree G u = 12 := by
    have h := bare_degree_le_independence_number G u
    omega
  let I := univ.filter (Bare G u)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI12 : I.card = 12 := hGrade
  have huI : u ∉ I := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hWidth : (I ∩ H).card ≤ 8 := by
    have hSub : I ∩ H ⊆ H.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have h := card_le_card hSub
    simp [hu, c.nine] at h
    exact h
  let C := I \ H
  have hCLow : C ⊆ lows H := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x :=
    (mem_filter.mp (mem_sdiff.mp hx).1).2
  have hPart := card_sdiff_add_card_inter I H
  have hCpos : 0 < C.card := by dsimp [C]; omega
  have hBudget := c.retained_subset_spoke_budget hu hCLow sdiff_subset hOld hI
    (EnlargementChain.refl I) (m := 0) (s := 8) (by omega)
    (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hHigh := c.high_partition I
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  change 84 ≤ effective G I at hFloor
  dsimp [C] at hCpos hBudget
  omega

open Classical in
/-- An eight-spoke high has no bare high neighbor at independence twelve. -/
theorem Context.twelve_eight_spokes_no_high (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 11)
    {u y : Fin 67} (hu : u ∈ H) (hy : y ∈ H)
    (hEight : spokes G H u = 8) (huy : Bare G u y) : False := by
  let C := (lows H).filter (Bare G u)
  let B := insert y C
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hyC : y ∉ C := fun h => (mem_sdiff.mp (hCLow h)).2 hy
  have hC : C.card = 8 := hEight
  have hB : B.card = 9 := by simp [B, hyC, hC]
  have hBH : (B ∩ H).card = 1 := by
    have hCH : C ∩ H = ∅ := low_inter_empty hCLow
    simp [B, hy, hCH]
  have hSub : B ⊆ univ.filter (Bare G u) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, huy⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hInd : G.IsIndepSet B :=
    (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hBare (x : Fin 67) (hx : x ∈ B) : Bare G u x := (mem_filter.mp (hSub hx)).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hUpper := hI.card_le_indepNum
  have hm : m ≤ 3 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hBare hI hChain (by omega)
    (s := 11) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hBudget := c.retained_subset_spoke_budget hu hCLow (subset_insert y C) hOld hI hChain
    (by omega) (s := 8) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 9 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega

open Classical in
theorem Context.twelve_eight_spokes_grade (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 11)
    {u : Fin 67} (hu : u ∈ H) (hEight : spokes G H u = 8) :
    bareDegree G u = 8 := by
  have hEmpty : H.filter (Bare G u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyH, huy⟩ := mem_filter.mp hy
    exact c.twelve_eight_spokes_no_high hAlpha hSpokes hGrade hu hyH hEight huy
  have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
    simpa [bareDegree, bareContacts, spokes, lows] using
      (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
  have hZero : bareContacts G H u = 0 := by simp [bareContacts, hEmpty]
  omega

open Classical in
/-- Bare degree eleven would force an impossible saturated terminal row. -/
theorem Context.twelve_bare_grade_le_ten (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 11)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 10 := by
  by_contra! hLarge
  have hGradeU : bareDegree G u = 11 := by have h := hGrade u hu; omega
  let B := univ.filter (Bare G u)
  have hB : B.card = 11 := hGradeU
  have hBInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBSpoke (v : Fin 67) (hv : v ∈ B ∩ H) : spokes G H v ≤ 7 := by
    have hvH := (mem_inter.mp hv).2
    have huv : Bare G u v := (mem_filter.mp (mem_inter.mp hv).1).2
    have hCap := hSpokes v hvH
    by_contra! h
    have he : spokes G H v = 8 := by omega
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
    exact c.twelve_eight_spokes_no_high hAlpha hSpokes hGrade hvH hu he hvu
  have hBNot : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hBInd hLocal hB
    change 74 ≤ effective G B at hFloor
    have hCap := c.effective_rank_cap hBInd (s := 7) hBSpoke
    have hPart := card_sdiff_add_card_inter B H
    have hHigh := c.high_partition B
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hBInd hBNot
  have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
  have hBounds := enlargement_chain_bounds hChain
  have hI12 : I.card = 12 := by omega
  have hRetain : 10 ≤ (B ∩ I).card := by
    have h := card_sdiff_add_card_inter B I
    omega
  have huI : u ∉ I := by
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (B ∩ I).card by omega)
    intro huI
    have huw := (mem_filter.mp (mem_inter.mp hw).1).2
    exact hI huI (mem_inter.mp hw).2 huw.1.ne huw.1
  have hWidth : (I ∩ H).card ≤ 8 := by
    have hSub : I ∩ H ⊆ H.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have h := card_le_card hSub
    simpa [hu, c.nine] using h
  let C := (B ∩ I) \ H
  have hCLow : C ⊆ lows H := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have hCI : C ⊆ I := by
    intro x hx
    exact (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x :=
    (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hx).1).1).2
  have hPartRet := card_sdiff_add_card_inter (B ∩ I) H
  have hRetHigh : ((B ∩ I) ∩ H).card ≤ (I ∩ H).card :=
    card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).2,
      (mem_inter.mp hx).2⟩)
  have hC2 : 2 ≤ C.card := by dsimp [C]; omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  change 84 ≤ effective G I at hFloor
  have hBudget := c.retained_subset_spoke_budget hu hCLow hCI hOld hI
    (EnlargementChain.refl I) (m := 0) (s := 8) (by omega)
    (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hW8 : (I ∩ H).card = 8 := by dsimp [C] at hC2 hBudget; omega
  have hCeq : C.card = 2 := by dsimp [C] at hBudget ⊢; omega
  have hRetH : 0 < ((B ∩ I) ∩ H).card := by dsimp [C] at hCeq; omega
  obtain ⟨v, hv⟩ := card_pos.mp hRetH
  have hvI : v ∈ I ∩ H :=
    mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2, (mem_inter.mp hv).2⟩
  have hv7 := hBSpoke v (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1,
    (mem_inter.mp hv).2⟩)
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hMarked
  have hContact : C.card ≤ bareContacts G (I \ H) u := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hCI hx, (mem_sdiff.mp (hCLow hx)).2⟩, hOld x hx⟩
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hCharge := single_le_sum (f := fun z => bareContacts G (I \ H) z)
    (fun _ _ => Nat.zero_le _) huOut
  have hUpper : (∑ x ∈ I ∩ H, spokes G H x) ≤
      ∑ _x ∈ I ∩ H, (8 : Nat) :=
    sum_le_sum (fun x hx => hSpokes x (mem_inter.mp hx).2)
  have hEq : (∑ x ∈ I ∩ H, spokes G H x) =
      ∑ _x ∈ I ∩ H, (8 : Nat) := by
    simp only [sum_const, smul_eq_mul] at hUpper ⊢
    omega
  have hEach := (sum_eq_sum_iff_of_le
    (fun x hx => hSpokes x (mem_inter.mp hx).2)).mp hEq
  have := hEach v hvI
  omega

open Classical in
/-- A seven-spoke high cannot have bare degree ten at independence twelve. -/
theorem Context.twelve_seven_spokes_grade_le_nine (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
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
  have hm : m ≤ 2 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hBare hI hChain (by omega)
    (s := 10) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hBudget := c.retained_subset_spoke_budget hu hCLow hCB hOld hI hChain
    (by omega) (s := 8) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 10 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hCases with rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega

open Classical in
theorem Context.twelve_grade_spoke_sum_le_sixteen (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) :
    bareDegree G u + spokes G H u ≤ 16 := by
  have hSpokes := c.twelve_spokes_eight hAlpha
  have hGrade11 (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 11 :=
    c.twelve_bare_grade_le_eleven hAlpha hSpokes hv
  have hGrade10 (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 10 :=
    c.twelve_bare_grade_le_ten hAlpha hSpokes hGrade11 hv
  have hc := hSpokes u hu
  have hb := hGrade10 u hu
  by_cases hEight : spokes G H u = 8
  · have h := c.twelve_eight_spokes_grade hAlpha hSpokes hGrade11 hu hEight
    omega
  · by_cases hSeven : spokes G H u = 7
    · have h := c.twelve_seven_spokes_grade_le_nine hAlpha hSpokes hGrade10 hu hSeven
      omega
    · omega

open Classical in
/-- A chain from eight bare low neighbors has no local endpoint through rank twelve. -/
theorem Context.twelve_low_eight_nonlocal (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 16)
    {C I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hu : u ∈ H) (hC : C.card = 8) (hCLow : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hm : 1 ≤ m ∧ m ≤ 4) :
    ¬ OrdinaryLocal G I := by
  intro hLocal
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCLow hChain
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hOld hI hChain (by omega)
    (s := 10) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hMarked := c.retained_spoke_budget hu hCLow hOld hI hChain (by omega)
    (s := 8) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 8 + m := by omega
  rw [hSize] at hFloor
  have hRetain : 8 - m ≤ (C ∩ I).card := by
    have h := card_sdiff_add_card_inter C I
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := by
    intro huI
    have huw := hOld w (mem_inter.mp hw).1
    exact hI huI (mem_inter.mp hw).2 huw.1.ne huw.1
  have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      (mem_sdiff.mp (hCLow (mem_inter.mp hx).1)).2⟩, hOld x (mem_inter.mp hx).1⟩
  have hContact : 8 - m ≤ bareContacts G (I \ H) u :=
    hRetain.trans (card_le_card hSub)
  have hFullMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hFullMarked
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hCharge := single_le_sum (f := fun z => bareContacts G (I \ H) z)
    (fun _ _ => Nat.zero_le _) huOut
  have hGradeSum := sum_le_sum (s := I ∩ H)
    (fun v hv => hSum v (mem_inter.mp hv).2)
  rw [sum_add_distrib] at hGradeSum
  simp only [sum_const, smul_eq_mul] at hGradeSum
  have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I \ H)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hDiff : I \ (I ∩ H) = I \ H := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [hDiff] at hSplit
  have hRawEq := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRawEq
  obtain ⟨_, hCenter⟩ := retained_center_contact hOld hI hChain (by omega)
  have hExcess := single_le_sum (f := fun z => bareContacts G I z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hCases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega

open Classical in
theorem Context.twelve_spokes_seven (c : Context G H) (hAlpha : G.indepNum = 12) :
    ∀ v ∈ H, spokes G H v ≤ 7 := by
  have hSpokes := c.twelve_spokes_eight hAlpha
  have hGrade11 (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 11 :=
    c.twelve_bare_grade_le_eleven hAlpha hSpokes hv
  have hGrade10 (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 10 :=
    c.twelve_bare_grade_le_ten hAlpha hSpokes hGrade11 hv
  have hSum (v : Fin 67) (hv : v ∈ H) : bareDegree G v + spokes G H v ≤ 16 :=
    c.twelve_grade_spoke_sum_le_sixteen hAlpha hv
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC : C.card = 8 := by change spokes G H u = 8; have h := hSpokes u hu; omega
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have huC : u ∉ C := fun huC => (mem_sdiff.mp (hCLow huC)).2 hu
  have hNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hOrd := ordinary_local_deficit_private_excess_bound c.fourFree hInd hLocal
      (P := ∅) (empty_subset _) (by simp) (fun v _ => c.degree v)
    have hCharge := single_le_sum (f := fun z => bareContacts G C z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huC⟩)
    have hContact : bareContacts G C u = 8 := by
      change (C.filter (Bare G u)).card = 8
      rw [filter_eq_self.mpr hOld, hC]
    rw [hContact] at hCharge
    simp only [card_empty, add_zero] at hOrd
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hm : 1 ≤ m ∧ m ≤ 4 := by
    constructor
    · by_contra! h
      have hm0 : m = 0 := by omega
      subst m
      cases hChain
      exact hNot hLocal
    · omega
  exact c.twelve_low_eight_nonlocal hAlpha hSpokes hGrade10 hSum hu hC hCLow hOld hI hChain hm hLocal

open Classical in
/-- Nine highs are incompatible with ordinary independence twelve. -/
theorem Context.twelve_impossible (c : Context G H) (hAlpha : G.indepNum = 12) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI12 : I.card = 12 := by have := hMax.card_eq; omega
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  change 84 ≤ effective G I at hFloor
  have hSpoke := c.twelve_spokes_seven hAlpha
  have hCap := c.effective_rank_cap hI (s := 7) (fun v hv => hSpoke v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

end
end Erdos151.Order67.NineHighUpper

#print axioms Erdos151.Order67.NineHighUpper.Context.twelve_spokes_nine

#print axioms Erdos151.Order67.NineHighUpper.Context.twelve_nine_spokes_grade

#print axioms Erdos151.Order67.NineHighUpper.Context.twelve_spokes_eight
#print axioms Erdos151.Order67.NineHighUpper.Context.twelve_bare_grade_le_eleven
#print axioms Erdos151.Order67.NineHighUpper.Context.twelve_eight_spokes_grade
#print axioms Erdos151.Order67.NineHighUpper.Context.twelve_bare_grade_le_ten
#print axioms Erdos151.Order67.NineHighUpper.Context.twelve_grade_spoke_sum_le_sixteen
#print axioms Erdos151.Order67.NineHighUpper.Context.twelve_impossible
