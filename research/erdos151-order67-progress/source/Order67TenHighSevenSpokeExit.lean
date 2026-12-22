import Order67TenHighDegreeTenPair
import Order67TenHighSevenSpokeGrades
import Order67SevenLowSpokes

/-! Eliminate the last seven-spoke high at rank ten or eleven. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.raw_cap_of_grade_ten_pairs (c : Context G H)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    (hAlpha : G.indepNum ≤ 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + 9 * (I ∩ H).card + 1 := by
  let S := I ∩ H
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hSum := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hSum
  rw [sdiff_inter_self_left] at hSum
  by_cases hAny : ∃ v ∈ S, bareDegree G v = 10
  · obtain ⟨v, hv, hv10⟩ := hAny
    have hOther (w : Fin 67) (hw : w ∈ S.erase v) : bareDegree G w ≤ 9 := by
      have hwS := mem_of_mem_erase hw
      have hwH := (mem_inter.mp hwS).2
      have hCap := hGrade w hwH
      by_contra! hNot
      have hw10 : bareDegree G w = 10 := by omega
      have hwv := ne_of_mem_erase hw
      have hEdge := c.grade_ten_pair_adjacent hAlpha hSpoke hSeven hwH (mem_inter.mp hv).2
        hwv hw10 hv10 (hTen v (mem_inter.mp hv).2 hv10)
      exact hI (mem_inter.mp hwS).1 (mem_inter.mp hv).1 hwv hEdge
    have hRest := sum_le_sum (s := S.erase v) (g := fun _ => 9) hOther
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv] at hRest
    have hErase := sum_erase_add S (bareDegree G) hv
    have hPos := card_pos.mpr ⟨v, hv⟩
    dsimp [S] at hRest hErase hPos hSum
    omega
  · push Not at hAny
    have hRest := sum_le_sum (s := S) (f := bareDegree G) (g := fun _ => 9) fun v hv => by
      have := hGrade v (mem_inter.mp hv).2
      have := hAny v hv
      omega
    rw [sum_const, smul_eq_mul] at hRest
    dsimp [S] at hRest hSum
    omega

open Classical in
private theorem Context.ten_with_four_spokes_local (c : Context G H)
    (hAlpha : G.indepNum ≤ 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hKeep : 4 ≤ bareContacts G (I \ H) u) : OrdinaryLocal G I := by
  by_contra hNot
  let C := (I \ H).filter (Bare G u)
  have hC4 : 4 ≤ C.card := hKeep
  have hCI : C ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hCL : C ⊆ lows H := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp (mem_filter.mp hv).1).2⟩
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ11 : J.card = 11 := by have := hStep.size; omega
  have hMax := hJ.card_le_indepNum
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hBudget := c.retained_subset_spoke_budget hu hCL hCI hOld hJ hChain (by omega)
    (s := 7) (fun v hv => hSpoke v (mem_inter.mp hv).2)
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (by omega)) hJ11
  change 74 ≤ effective G J at hFloor
  have hHigh := c.high_partition J
  have hPart := card_sdiff_add_card_inter J H
  omega

open Classical in
private theorem Context.six_spoke_grade_nine_small_peers_impossible (c : Context G H)
    (hAlpha : G.indepNum ≤ 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7)
    (hRaw : ∀ I : Finset (Fin 67), G.IsIndepSet I →
      (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + 9 * (I ∩ H).card + 1)
    {x : Fin 67} (hx : x ∈ H) (hx9 : bareDegree G x = 9) (hx6 : spokes G H x = 6)
    (hPeers : ∀ v ∈ H, Bare G x v → spokes G H v ≤ 6) : False := by
  let B := (univ : Finset (Fin 67)).filter (Bare G x)
  let C := (lows H).filter (Bare G x)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ x
  have hB9 : B.card = 9 := hx9
  have hC6 : C.card = 6 := hx6
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := bare_center_low_subset x
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G x v := (mem_filter.mp hv).2
  have hAll (v : Fin 67) (hv : v ∈ B) : Bare G x v := (mem_filter.mp hv).2
  have hBWidth := bare_neighborhood_width (G := G) (H := H) x
  change (B ∩ H).card + spokes G H x = bareDegree G x at hBWidth
  obtain ⟨hxB, hContact⟩ := retained_center_contact hAll hB (.refl B) (by omega)
  have hNot : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
    change 52 ≤ effective G B at hFloor
    have hRawEq := bareDegree_sum_eq_effective_add_excess hB
    change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRawEq
    have hCap := hRaw B hB
    have hPart := card_sdiff_add_card_inter B H
    have hCharge := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hxB⟩)
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNot
  have hI10 : I.card = 10 := by have := hStep.size; omega
  have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
  obtain ⟨hxI, hKeep⟩ := retained_low_spokes_of_chain hCL hCB hOld hI hChain (by omega)
  have hLocal := c.ten_with_four_spokes_local hAlpha hSpoke hx hI hI10 (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  have hMark := c.marked_spoke_shortfall_budget hI (mem_sdiff.mpr ⟨hx, hxI⟩)
    (s := 7) (fun v hv => hSpoke v (mem_inter.mp hv).2)
  have hSurvive : 8 ≤ (B ∩ I).card := by
    have hPart := card_sdiff_add_card_inter B I
    have hLost := (enlargement_chain_bounds hChain).2.1
    omega
  have hLow : ((B ∩ I) \ H).card ≤ bareContacts G (I \ H) x := by
    apply card_le_card
    intro v hv
    obtain ⟨hvB, hvI⟩ := mem_inter.mp (mem_sdiff.mp hv).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp hv).2⟩, hAll v hvB⟩
  have hHigh : ((B ∩ I) ∩ H).card ≤ ∑ v ∈ I ∩ H, (7 - spokes G H v) := by
    have hAt (v : Fin 67) (hv : v ∈ (B ∩ I) ∩ H) : 1 ≤ 7 - spokes G H v := by
      have := hPeers v (mem_inter.mp hv).2 (hAll v (mem_inter.mp (mem_inter.mp hv).1).1)
      omega
    have hSum := sum_le_sum hAt
    simp only [sum_const, smul_eq_mul, mul_one] at hSum
    have hSub : (B ∩ I) ∩ H ⊆ I ∩ H := fun v hv =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2, (mem_inter.mp hv).2⟩
    exact hSum.trans (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _))
  have hSurvivePart := card_sdiff_add_card_inter (B ∩ I) H
  have hPart := card_sdiff_add_card_inter I H
  have hHighPart := c.high_partition I
  omega

open Classical in
private theorem Context.seven_spoke_ten_impossible (c : Context G H)
    (hAlpha : G.indepNum ≤ 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I)
    (hRetain : 4 ≤ bareContacts G (I \ H) u) : False := by
  let S := I ∩ H
  let U := (H \ I).erase u
  let shortage := ∑ v ∈ U, (2 - bareContacts G S v)
  have hLocal := c.ten_with_four_spokes_local hAlpha hSpoke hu hI hI10 hRetain
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hMark := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G (I \ H) u + shortage ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hRawEq := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRawEq
  have hContacts := bareContacts_partition (G := G) (I := I) (H := H) u
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hSplit
  have hRawLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hGradeSpoke (v : Fin 67) (hv : v ∈ H) :
      bareDegree G v + spokes G H v ≤ 15 := by
    have hSp := hSpoke v hv
    have hDeg := hGrade v hv
    by_cases h7 : spokes G H v = 7
    · have := hSeven v hv h7
      omega
    by_cases h10 : bareDegree G v = 10
    · have := hTen v hv h10
      omega
    omega
  have hSum := sum_le_sum (s := S) (g := fun _ => 15)
    (fun v hv => hGradeSpoke v (mem_inter.mp hv).2)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  change (I \ H).card + S.card = I.card at hPart
  change (H \ I).card + S.card = 10 at hHigh
  change S.card ≤ 4 at hWidth
  have hS4 : S.card = 4 := by omega
  have hShortZero : shortage = 0 := by omega
  have hSpokeSum : (∑ v ∈ S, spokes G H v) = 25 := by omega
  have hGradeSum : (∑ v ∈ S, bareDegree G v) = 35 := by omega
  have hType (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v + spokes G H v = 15 := by
    by_contra! hBad
    have hAt := hGradeSpoke v (mem_inter.mp hv).2
    have hRest := sum_le_sum (s := S.erase v) (g := fun _ => 15)
      (fun w hw => hGradeSpoke w (mem_inter.mp (mem_of_mem_erase hw)).2)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hS4, sum_add_distrib] at hRest
    have hDelete := sum_erase_add S (fun w => bareDegree G w + spokes G H w) hv
    have hWhole : (∑ w ∈ S, (bareDegree G w + spokes G H w)) = 60 := by
      rw [sum_add_distrib, hGradeSum, hSpokeSum]
    rw [hWhole, sum_add_distrib] at hDelete
    omega
  obtain ⟨x, hx, hx6⟩ : ∃ x ∈ S, spokes G H x = 6 := by
    by_contra! hNo
    have hAll (v : Fin 67) (hv : v ∈ S) : 7 ≤ spokes G H v := by
      have hvH := (mem_inter.mp hv).2
      have hAt := hType v hv
      have hDeg := hGrade v hvH
      have hNe := hNo v hv
      by_contra! hSmall
      have h10 : bareDegree G v = 10 := by omega
      have := hTen v hvH h10
      omega
    have hMin := sum_le_sum hAll
    rw [sum_const, smul_eq_mul, hS4, hSpokeSum] at hMin
    omega
  have hx9 : bareDegree G x = 9 := by have := hType x hx; omega
  have hU : U ⊆ H := fun v hv => (mem_sdiff.mp (mem_of_mem_erase hv)).1
  have hU5 : U.card = 5 := by
    have hErase := card_erase_of_mem huOut
    change U.card = (H \ I).card - 1 at hErase
    omega
  have hDegreeSplit : (∑ v ∈ S, bareDegree G v) =
      ∑ v ∈ S, (spokes G H v + bareContacts G H v) :=
    sum_congr rfl (fun v _ => bare_grade_spoke_partition (G := G) (H := H) v)
  rw [sum_add_distrib, hGradeSum, hSpokeSum] at hDegreeSplit
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
  rw [sum_bareContacts_comm (G := G) U S] at hDemand
  change (∑ v ∈ S, bareContacts G U v) + shortage = 2 * U.card + _ at hDemand
  have hEnough : 10 ≤ ∑ v ∈ S, bareContacts G U v := by omega
  have hxContacts : bareContacts G U x = bareContacts G H x := by
    have hMono (v : Fin 67) (_ : v ∈ S) : bareContacts G U v ≤ bareContacts G H v :=
      bareContacts_mono_of_subset hU v
    have hRest := sum_le_sum (s := S.erase x) fun v hv => hMono v (mem_of_mem_erase hv)
    have hEraseU := sum_erase_add S (fun v => bareContacts G U v) hx
    have hEraseH := sum_erase_add S (fun v => bareContacts G H v) hx
    have hAt := hMono x hx
    omega
  have hFilter : U.filter (Bare G x) = H.filter (Bare G x) := by
    apply eq_of_subset_of_card_le (filter_subset_filter _ hU)
    exact hxContacts.ge
  have hPeers (v : Fin 67) (hv : v ∈ H) (hxv : Bare G x v) : spokes G H v ≤ 6 := by
    have hvU : v ∈ U := by
      have hxMem : v ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hv, hxv⟩
      rw [← hFilter] at hxMem
      exact (mem_filter.mp hxMem).1
    have hOne : 2 - bareContacts G S v ≤ shortage :=
      single_le_sum (s := U) (f := fun w => 2 - bareContacts G S w)
        (fun _ _ => Nat.zero_le _) hvU
    have hMon := bareContacts_mono_of_subset (G := G) (show S ⊆ H from inter_subset_right) v
    have hAt := bare_grade_spoke_partition (G := G) (H := H) v
    have hCap := hSpoke v hv
    by_contra! hBad
    have := hSeven v hv (by omega)
    omega
  exact c.six_spoke_grade_nine_small_peers_impossible hAlpha hSpoke
    (fun J hJ => c.raw_cap_of_grade_ten_pairs hJ hAlpha hSpoke hGrade hSeven hTen)
    (mem_inter.mp hx).2 hx9 hx6 hPeers

open Classical in
/-- Shared exit for the last seven-spoke high at ranks ten and eleven. -/
theorem Context.seven_spokes_excluded_at_most_eleven (c : Context G H)
    (hAlpha : G.indepNum ≤ 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 6 := by
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC7 : C.card = 7 := by
    have hUpper := hSpoke u hu
    change C.card ≤ 7 at hUpper
    change 6 < C.card at hLarge
    omega
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨J, hJL, hJ, hSize, hLost⟩ := bare_low_seven_enlarges_of_at_most_ten_highs
    c.fourFree c.ten.le c.degree hu hCL hC7 hOld
  have hJ8 : J.card = 8 := by omega
  have hToJ : EnlargementChain C J 1 := .step hSize hLost (.refl J)
  obtain ⟨huJ, hKeepJ⟩ := retained_center_contact hOld hJ hToJ (by omega)
  have hNLocalJ : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree hJ hLocal
      (empty_subset _) (by simp) (fun v _ => c.degree v)
    have hCharge := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huJ⟩)
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNLocalJ
  have hI9 : I.card = 9 := by have := hStep.size; omega
  have hToI : EnlargementChain C I 2 :=
    .step hSize hLost (.step hStep.size hStep.lost (.refl I))
  have hIWidth := step_high_bound (H := H) hStep
  rw [low_inter_empty hJL, card_empty, zero_add] at hIWidth
  obtain ⟨huI, hKeepI⟩ := retained_center_contact hOld hI hToI (by omega)
  have hNLocalI : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    change 52 ≤ effective G I at hFloor
    have hCap := c.raw_cap_of_grade_ten_pairs hI hAlpha hSpoke hGrade hSeven hTen
    have hEq := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hEq
    have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    have hPart := card_sdiff_add_card_inter I H
    omega
  obtain ⟨K, hK, hMove⟩ := exists_ordinary_enlargement_step hI hNLocalI
  have hK10 : K.card = 10 := by have := hMove.size; omega
  have hKWidth := step_high_bound (H := H) hMove
  have hToK : EnlargementChain C K 3 :=
    .step hSize hLost (.step hStep.size hStep.lost (.step hMove.size hMove.lost (.refl K)))
  obtain ⟨huK, hKeepK⟩ :=
    retained_low_spokes_of_chain hCL (Subset.refl C) hOld hK hToK (by omega)
  exact c.seven_spoke_ten_impossible hAlpha hSpoke hGrade hSeven hTen hK hK10 (by omega)
    hu huK (by omega)

end

#print axioms Context.seven_spokes_excluded_at_most_eleven

end Erdos151.Order67.TenHighThirteen
