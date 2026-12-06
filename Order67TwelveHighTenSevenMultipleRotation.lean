import Order67TwelveHighTenSevenMultipleMate

/-! Two seven-spoke highs force the disappearance of the six-spoke grade-nine type. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open TwelveHighUpper (low_contacts_drop_at_most_one omitted_of_positive_low_contacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_twelve_high_marked_seven_spoke_budget
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hu : u ∈ H \ I) :
    63 + bareContacts G (I \ H) u + (∑ v ∈ I ∩ H, (7 - spokes G H v)) +
      ManyHigh.markedShortage G H I u ≤ 74 := by
  let c : ManyHigh.Context G H := ⟨hG, hNo14, hH.trans_le (by decide), hLowGrade,
    fun v hv => (hSpokes v hv).trans (by decide)⟩
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
  have hMark := c.marked_budget hI hu
  change effective G I + bareContacts G (I \ H) u +
    (∑ v ∈ I ∩ H, (8 - spokes G H v)) + ManyHigh.markedShortage G H I u ≤
    5 * I.card + 2 * H.card + (I ∩ H).card at hMark
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
      8 - spokes G H v = 1 + (7 - spokes G H v) := by
    have := hSpokes v (mem_inter.mp hv).2
    omega
  rw [sum_congr rfl hEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hMark
  omega

open Classical in
private theorem ten_multiple_seven_spoke_rotated_c6_b9_row
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hMany : 2 ≤ (H.filter (fun v => spokes G H v = 7)).card)
    {s : Fin 67} (hs : s ∈ H) (hs6 : spokes G H s = 6) (hs9 : bareDegree G s = 9) :
    ∃ I : Finset (Fin 67), ∃ w ∈ I ∩ H, ∃ p ∈ (H \ I).erase s,
      G.IsIndepSet I ∧ (univ.filter (Bare G s)) ∩ H ⊆ I ∩ H ∧
        spokes G H w = 7 ∧ bareDegree G w = 8 ∧ spokes G H p = 7 ∧
        (∀ z ∈ I ∩ H, z ≠ w → bareDegree G z = 9 ∧ spokes G H z = 6) ∧
        (∀ z ∈ (H \ I).erase s, z ≠ p → 2 ≤ bareContacts G (I ∩ H) z) := by
  let A := univ.filter (Bare G s)
  have hA9 : A.card = 9 := hs9
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ s
  have hOld (z : Fin 67) (hz : z ∈ A) : Bare G s z := (mem_filter.mp hz).2
  have hsA : s ∉ A := fun h => (hOld s h).1.ne rfl
  have hCL : A \ H = (lows H).filter (Bare G s) := by ext x; simp [A, lows, and_comm]
  have hA6 : (A \ H).card = 6 := by rw [hCL]; exact hs6
  have hA3 : (A ∩ H).card = 3 := by
    have hCut := card_sdiff_add_card_inter A H
    omega
  have hNoLocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hFloor : 52 ≤ effective G A := effective_floor_at_local_nine hG hNo14 hA hLocal hA9
    have hRaw := bareDegree_sum_eq_effective_add_excess hA
    change (∑ z ∈ A, bareDegree G z) = effective G A + _ at hRaw
    have hCap := independent_bare_sum_high_low_cap (I := A) (r := 9) hLowGrade
      (fun z hz => hGrade z (mem_inter.mp hz).2)
    have hKeep : bareContacts G A s = 9 := by
      change (A.filter (Bare G s)).card = 9
      rw [filter_eq_self.mpr hOld, hA9]
    have hCharge := single_le_sum (s := univ \ A) (f := fun z => bareContacts G A z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hsA⟩)
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hA hNoLocal
  let S := I ∩ H
  let Y := (H \ I).erase s
  let M := H.filter (fun z => spokes G H z = 7)
  let D := fun z => 9 - bareDegree G z
  let E := fun z => 7 - spokes G H z
  let Q := fun z => 2 - bareContacts G S z
  have hI10 : I.card = 10 := by rw [hStep.size, hA9]
  have hChain : EnlargementChain A I 1 := .step hStep.size hStep.lost (.refl I)
  obtain ⟨hsI, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
  change A.card - 1 ≤ bareContacts G I s at hKeep
  have hLowLoss := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) s hStep
  have hLowOld : bareContacts G (A \ H) s = 6 := by
    change ((A \ H).filter (Bare G s)).card = 6
    rw [filter_eq_self.mpr (fun z hz => hOld z (mem_sdiff.mp hz).1), hA6]
  have hLowKeep : 5 ≤ bareContacts G (I \ H) s := by omega
  have hGrow := enlargement_chain_high_count (H := H) hChain
  change S.card + ((A ∩ H) \ I).card ≤ (A ∩ H).card + 2 * 1 at hGrow
  have hS5 : S.card = 5 := by
    by_contra! hNot
    exact ten_no_width_four_retaining_six_of_grade_le_nine hG hNo14 hAlpha hLowGrade
      hGrade (u := s) hI hI10 (by change S.card ≤ 4; omega) (by omega)
  have hKeepHigh : A ∩ H ⊆ S := by
    have hNone : ((A ∩ H) \ I).card = 0 := by omega
    have hSub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hNone)
    exact fun z hz => mem_inter.mpr ⟨hSub hz, (mem_inter.mp hz).2⟩
  have hFloor := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 hsI
    (by omega : 8 ≤ bareContacts G I s)
  have hCap := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  change (∑ z ∈ I, bareDegree G z) + (∑ z ∈ S, (10 - bareDegree G z)) ≤
    5 * I.card + 5 * S.card at hCap
  have hDelta : (∑ z ∈ S, (10 - bareDegree G z)) = S.card + ∑ z ∈ S, D z := by
    have hEach (z : Fin 67) (hz : z ∈ S) : 10 - bareDegree G z = 1 + D z := by
      have hB := hGrade z (mem_inter.mp hz).2
      change 10 - bareDegree G z = 1 + (9 - bareDegree G z)
      omega
    rw [sum_congr rfl hEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hD : (∑ z ∈ S, D z) ≤ 1 := by omega
  have hMarked := ten_twelve_high_marked_seven_spoke_budget hG hNo14 hAlpha hLowGrade
    hH hSpokes hI hI10 (mem_sdiff.mpr ⟨hs, hsI⟩)
  change 63 + bareContacts G (I \ H) s + (∑ z ∈ S, E z) + (∑ z ∈ Y, Q z) ≤ 74 at hMarked
  have hBudget : (∑ z ∈ S, E z) + ∑ z ∈ Y, Q z ≤ 6 := by omega
  have hOne (z : Fin 67) (hz : z ∈ M) : 1 ≤ Q z := by
    obtain ⟨hzH, hz7⟩ := mem_filter.mp hz
    have hB := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hzH hz7
    have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) z
    rw [univ_inter] at hSplit
    change spokes G H z + bareContacts G H z = bareDegree G z at hSplit
    have hContacts : bareContacts G S z ≤ bareContacts G H z :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    change 1 ≤ 2 - bareContacts G S z
    omega
  obtain ⟨w, hwS, hw7⟩ : ∃ w ∈ S, spokes G H w = 7 := by
    by_contra! hNone
    have hSub : M ⊆ Y := by
      intro y hy
      obtain ⟨hyH, hy7⟩ := mem_filter.mp hy
      refine mem_erase.mpr ⟨fun h => (show spokes G H s ≠ 7 by omega) (h ▸ hy7), ?_⟩
      exact mem_sdiff.mpr ⟨hyH, fun hyI => hNone y (mem_inter.mpr ⟨hyI, hyH⟩) hy7⟩
    have hEEach (y : Fin 67) (hy : y ∈ S) : 1 ≤ E y := by
      have hPublic := hSpokes y (mem_inter.mp hy).2
      have hNe := hNone y hy
      change 1 ≤ 7 - spokes G H y
      omega
    have hE := sum_le_sum (s := S) hEEach
    simp only [sum_const, smul_eq_mul, mul_one, hS5] at hE
    have hQ := sum_le_sum (s := M) hOne
    simp only [sum_const, smul_eq_mul, mul_one] at hQ
    have hMon := sum_le_sum_of_subset_of_nonneg (f := Q) hSub (fun _ _ _ => Nat.zero_le _)
    change 2 ≤ M.card at hMany
    omega
  have hwH := (mem_inter.mp hwS).2
  have hwGrade := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade
    hH hwH hw7
  have hwD := single_le_sum (s := S) (f := D) (fun _ _ => Nat.zero_le _) hwS
  change 9 - bareDegree G w ≤ _ at hwD
  have hw8 : bareDegree G w = 8 := by omega
  have hRestD := sum_erase_add S D hwS
  have hwOne : D w = 1 := by simp [D, hw8]
  have hOther9 (z : Fin 67) (hz : z ∈ S) (hzw : z ≠ w) : bareDegree G z = 9 := by
    have hTerm := single_le_sum (s := S.erase w) (f := D)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hzw, hz⟩)
    have hZGrade := hGrade z (mem_inter.mp hz).2
    change 9 - bareDegree G z ≤ _ at hTerm
    omega
  have hwM : w ∈ M := mem_filter.mpr ⟨hwH, hw7⟩
  have hOmit : M.erase w ⊆ Y := by
    intro p hp
    obtain ⟨hpNe, hpM⟩ := mem_erase.mp hp
    obtain ⟨hpH, hp7⟩ := mem_filter.mp hpM
    refine mem_erase.mpr ⟨fun h => (show spokes G H s ≠ 7 by omega) (h ▸ hp7), ?_⟩
    refine mem_sdiff.mpr ⟨hpH, fun hpI => ?_⟩
    have hp9 := hOther9 p (mem_inter.mpr ⟨hpI, hpH⟩) hpNe
    have hp8 := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hpH hp7
    omega
  have hZero (p : Fin 67) (hp : p ∈ M.erase w) : Q p = 2 := by
    obtain ⟨_, hpM⟩ := mem_erase.mp hp
    obtain ⟨hpH, hp7⟩ := mem_filter.mp hpM
    have hEmpty : S.filter (Bare G p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzS, hpz⟩ := mem_filter.mp hz
      have hzH := (mem_inter.mp hzS).2
      by_cases heq : z = w
      · subst z
        exact ten_twelve_high_no_bare_pair_of_seven_spoke_highs
          hG hNo14 hAlpha hLowGrade hH hSpokes hGrade hpH hwH hp7 hw7 hpz
      · exact ten_twelve_high_seven_spoke_no_grade_nine_mate
          hG hNo14 hAlpha hLowGrade hH hSpokes hGrade hpH hzH hp7 hpz (hOther9 z hzS heq)
    change 2 - (S.filter (Bare G p)).card = 2
    simp [hEmpty]
  have hMRem : 0 < (M.erase w).card := by
    have hErase := card_erase_of_mem hwM
    change 2 ≤ M.card at hMany
    omega
  obtain ⟨p, hp⟩ := card_pos.mp hMRem
  have hpY := hOmit hp
  have hp7 : spokes G H p = 7 := (mem_filter.mp (mem_of_mem_erase hp)).2
  have hQp := hZero p hp
  have hQ := single_le_sum (s := Y) (f := Q) (fun _ _ => Nat.zero_le _) hpY
  have hSix (z : Fin 67) (hz : z ∈ S.erase w) : spokes G H z ≤ 6 := by
    have hzS := mem_of_mem_erase hz
    have hz9 := hOther9 z hzS (ne_of_mem_erase hz)
    have hzH := (mem_inter.mp hzS).2
    have hCap := hSpokes z hzH
    by_contra! hLarge
    have hz7 : spokes G H z = 7 := by omega
    have hz8 := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha
      hLowGrade hH hzH hz7
    omega
  have hEEach (z : Fin 67) (hz : z ∈ S.erase w) : E z = 1 + (6 - spokes G H z) := by
    have hC := hSix z hz
    change 7 - spokes G H z = _
    omega
  have hESplit := sum_erase_add S E hwS
  have hEw : E w = 0 := by simp [E, hw7]
  rw [hEw, add_zero, sum_congr rfl hEEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    at hESplit
  have hRem4 : (S.erase w).card = 4 := by rw [card_erase_of_mem hwS, hS5]
  rw [hRem4] at hESplit
  have hExact (z : Fin 67) (hz : z ∈ S) (hzw : z ≠ w) : bareDegree G z = 9 ∧ spokes G H z = 6 := by
    have hzRem := mem_erase.mpr ⟨hzw, hz⟩
    have hCap := hSix z hzRem
    have hPaid := single_le_sum (s := S.erase w) (f := fun y => 6 - spokes G H y)
      (fun _ _ => Nat.zero_le _) hzRem
    exact ⟨hOther9 z hz hzw, by omega⟩
  have hOthers (z : Fin 67) (hz : z ∈ Y) (hzp : z ≠ p) : 2 ≤ bareContacts G S z := by
    have hSub : insert z ({p} : Finset (Fin 67)) ⊆ Y :=
      insert_subset hz (singleton_subset_iff.mpr hpY)
    have hTerm := sum_le_sum_of_subset_of_nonneg (f := Q) hSub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (show z ∉ ({p} : Finset (Fin 67)) by simpa using hzp), sum_singleton] at hTerm
    change 2 ≤ bareContacts G S z
    change (2 - bareContacts G S z) + Q p ≤ _ at hTerm
    omega
  exact ⟨I, w, hwS, p, hpY, hI, hKeepHigh, hw7, hw8, hp7, hExact, hOthers⟩

private theorem multiple_seven_bare_symm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

open Classical in
theorem ten_twelve_high_no_six_spoke_grade_nine_with_multiple_seven_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hMany : 2 ≤ (H.filter (fun v => spokes G H v = 7)).card)
    {s : Fin 67} (hs : s ∈ H) (hs6 : spokes G H s = 6) (hs9 : bareDegree G s = 9) : False := by
  obtain ⟨I, w, hwS, p, hpY, _, _, hw7, hw8, hp7, hOthers, hSaturated⟩ :=
    ten_multiple_seven_spoke_rotated_c6_b9_row hG hNo14 hAlpha hLowGrade hH hSpokes
      hGrade hMany hs hs6 hs9
  let S := I ∩ H
  have hwH := (mem_inter.mp hwS).2
  have hpH := (mem_sdiff.mp (mem_of_mem_erase hpY)).1
  have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) w
  rw [univ_inter] at hSplit
  change spokes G H w + bareContacts G H w = bareDegree G w at hSplit
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (H.filter (Bare G w)).card by
    change 0 < bareContacts G H w
    omega)
  obtain ⟨htH, hwt⟩ := mem_filter.mp ht
  have htNot9 : bareDegree G t ≠ 9 := fun hTen =>
    ten_twelve_high_seven_spoke_no_grade_nine_mate hG hNo14 hAlpha hLowGrade hH hSpokes
      hGrade hwH htH hw7 hwt hTen
  have htNotS : t ≠ s := fun h => htNot9 (h.symm ▸ hs9)
  have htNotP : t ≠ p := fun h =>
    ten_twelve_high_no_bare_pair_of_seven_spoke_highs hG hNo14 hAlpha hLowGrade hH
      hSpokes hGrade hwH hpH hw7 hp7 (h ▸ hwt)
  have htI : t ∉ I := fun h =>
    htNot9 (hOthers t (mem_inter.mpr ⟨h, htH⟩) hwt.1.ne.symm).1
  have htY : t ∈ (H \ I).erase s := mem_erase.mpr ⟨htNotS, mem_sdiff.mpr ⟨htH, htI⟩⟩
  have htNeed := hSaturated t htY htNotP
  change 2 ≤ bareContacts G S t at htNeed
  have hOnly : S.filter (Bare G t) ⊆ {w} := by
    intro z hz
    obtain ⟨hzS, htz⟩ := mem_filter.mp hz
    apply mem_singleton.mpr
    by_contra hNe
    have hzH := (mem_inter.mp hzS).2
    obtain ⟨hz9, hz6⟩ := hOthers z hzS hNe
    obtain ⟨J, a, haJ, _, _, _, hRetained, ha7, _, _, hJOther, _⟩ :=
      ten_multiple_seven_spoke_rotated_c6_b9_row hG hNo14 hAlpha hLowGrade hH hSpokes
        hGrade hMany hzH hz6 hz9
    have hzt := multiple_seven_bare_symm htz
    have htJ : t ∈ J ∩ H := hRetained
      (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzt⟩, htH⟩)
    have hta : t ≠ a := by
      intro heq
      subst t
      exact ten_twelve_high_seven_spoke_no_grade_nine_mate hG hNo14 hAlpha hLowGrade
        hH hSpokes hGrade (mem_inter.mp haJ).2 hzH ha7 htz hz9
    exact htNot9 (hJOther t htJ hta).1
  have hCard : bareContacts G S t ≤ 1 := by
    change (S.filter (Bare G t)).card ≤ 1
    simpa using card_le_card hOnly
  omega

open Classical in
theorem ten_twelve_high_five_spoke_grade_nine_pure_with_multiple_seven_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hMany : 2 ≤ (H.filter (fun v => spokes G H v = 7)).card)
    {s x : Fin 67} (hs : s ∈ H) (hs5 : spokes G H s = 5) (hs9 : bareDegree G s = 9)
    (hx : G.Adj s x) : Bare G s x := by
  by_contra hxExtra
  let A := univ.filter (Bare G s)
  let I := insert x A
  let S := I ∩ H
  let D := fun w => 9 - bareDegree G w
  have hA9 : A.card = 9 := hs9
  have hALow : A \ H = (lows H).filter (Bare G s) := by ext w; simp [A, lows, and_comm]
  have hA5 : (A \ H).card = 5 := by rw [hALow]; exact hs5
  have hA4 : (A ∩ H).card = 4 := by
    have hCut := card_sdiff_add_card_inter A H
    omega
  have hxA : x ∉ A := fun h => hxExtra (mem_filter.mp h).2
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ s
  have hOld (w : Fin 67) (hw : w ∈ A) : Bare G s w := (mem_filter.mp hw).2
  have hI : G.IsIndepSet I := indep_insert_of_misses hA
    (fun w hw hEdge => (hOld w hw).2 ⟨x, hx.symm, hEdge⟩)
  have hI10 : I.card = 10 := by
    change (insert x A).card = 10
    rw [card_insert_of_notMem hxA, hA9]
  have hsA : s ∉ A := fun h => (hOld s h).1.ne rfl
  have hsI : s ∉ I := by simp [I, hsA, hx.ne]
  have hP : 9 ≤ bareContacts G I s := by
    rw [← hA9]
    exact card_le_card (show A ⊆ I.filter (Bare G s) from fun w hw =>
      mem_filter.mpr ⟨mem_insert_of_mem hw, hOld w hw⟩)
  have hQ : 5 ≤ bareContacts G (I \ H) s := by
    rw [← hA5]
    exact card_le_card (show A \ H ⊆ (I \ H).filter (Bare G s) from fun w hw =>
      let h := mem_sdiff.mp hw
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem h.1, h.2⟩, hOld w h.1⟩)
  have hSub : S ⊆ insert x (A ∩ H) := by
    intro w hw
    obtain ⟨hwI, hwH⟩ := mem_inter.mp hw
    rcases mem_insert.mp hwI with rfl | hwA
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hwA, hwH⟩)
  have hWidth := (card_le_card hSub).trans (card_insert_le x (A ∩ H))
  have hFloor := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 hsI hP
  have hCap := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  change (∑ w ∈ I, bareDegree G w) + (∑ w ∈ S, (10 - bareDegree G w)) ≤
    5 * I.card + 5 * S.card at hCap
  have hDelta : (∑ w ∈ S, (10 - bareDegree G w)) = S.card + ∑ w ∈ S, D w := by
    have hEach (w : Fin 67) (hw : w ∈ S) : 10 - bareDegree G w = 1 + D w := by
      have hB := hGrade w (mem_inter.mp hw).2
      change 10 - bareDegree G w = 1 + (9 - bareDegree G w)
      omega
    rw [sum_congr rfl hEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hS5 : S.card = 5 := by omega
  have hEach (w : Fin 67) (hw : w ∈ S) : 2 ≤ 7 - spokes G H w := by
    have hDef := single_le_sum (s := S) (f := D) (fun _ _ => Nat.zero_le _) hw
    change 9 - bareDegree G w ≤ _ at hDef
    have hwH := (mem_inter.mp hw).2
    have hB := hGrade w hwH
    have hw9 : bareDegree G w = 9 := by omega
    have hC := hSpokes w hwH
    have hNotSeven : spokes G H w ≠ 7 := fun h =>
      (show ¬ bareDegree G w ≤ 8 by omega)
        (ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hwH h)
    have hNotSix : spokes G H w ≠ 6 := fun h =>
      ten_twelve_high_no_six_spoke_grade_nine_with_multiple_seven_spokes hG hNo14
        hAlpha hLowGrade hH hSpokes hGrade hMany hwH h hw9
    omega
  have hSum := sum_le_sum (s := S) hEach
  simp only [sum_const, smul_eq_mul, hS5] at hSum
  have hMarked := ten_twelve_high_marked_seven_spoke_budget hG hNo14 hAlpha hLowGrade
    hH hSpokes hI hI10 (mem_sdiff.mpr ⟨hs, hsI⟩)
  change 63 + bareContacts G (I \ H) s + (∑ w ∈ S, (7 - spokes G H w)) + _ ≤ 74 at hMarked
  omega

#print axioms ten_twelve_high_no_six_spoke_grade_nine_with_multiple_seven_spokes
#print axioms ten_twelve_high_five_spoke_grade_nine_pure_with_multiple_seven_spokes

end
end Erdos151.Order67.ElevenHighThirteen
