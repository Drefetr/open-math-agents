import Order67TwelveHighTenSevenSoleRotation

/-! Under the sole-seven-spoke condition, the relevant grade-nine highs are pure. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem sole_purity_bare_symm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

open Classical in
private theorem sole_grade_nine_append_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9)
    {s x : Fin 67} (hs : s ∈ H) (hs9 : bareDegree G s = 9)
    (hx : G.Adj s x) (hxExtra : ¬ Bare G s x) :
    let A := univ.filter (Bare G s)
    let I := insert x A
    let S := I ∩ H
    G.IsIndepSet I ∧ I.card = 10 ∧ s ∉ I ∧
      (x ∉ H → S = A ∩ H) ∧
      (S.card + spokes G H s = if x ∈ H then 10 else 9) ∧
      70 + (∑ w ∈ S, (9 - bareDegree G w)) ≤ 50 + 4 * S.card ∧
      spokes G H s + (∑ w ∈ S, (7 - spokes G H w)) +
        ManyHigh.markedShortage G H I s ≤ 11 := by
  let A := univ.filter (Bare G s)
  let I := insert x A
  let S := I ∩ H
  have hA9 : A.card = 9 := hs9
  have hALow : A \ H = (lows H).filter (Bare G s) := by ext w; simp [A, lows, and_comm]
  have hPart := card_sdiff_add_card_inter A H
  rw [hALow] at hPart
  change spokes G H s + (A ∩ H).card = A.card at hPart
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
  have hQ : spokes G H s ≤ bareContacts G (I \ H) s := by
    have hASub : A \ H ⊆ (I \ H).filter (Bare G s) := by
      intro w hw
      obtain ⟨hwA, hwH⟩ := mem_sdiff.mp hw
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hwA, hwH⟩, hOld w hwA⟩
    have hCount := card_le_card hASub
    rw [hALow] at hCount
    exact hCount
  have hLow (hxLow : x ∉ H) : S = A ∩ H := by
    ext w
    by_cases heq : w = x
    · subst w; simp [S, I, hxLow]
    · simp [S, I, heq]
  have hWidth : S.card + spokes G H s = if x ∈ H then 10 else 9 := by
    by_cases hxH : x ∈ H
    · have hHigh : S = insert x (A ∩ H) := by
        ext w
        by_cases heq : w = x
        · subst w; simp [S, I, hxH]
        · simp [S, I, heq]
      rw [hHigh, card_insert_of_notMem (fun h => hxA (mem_inter.mp h).1), if_pos hxH]
      omega
    · rw [hLow hxH, if_neg hxH]
      omega
  have hFloor := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 hsI hP
  have hCap := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  change (∑ w ∈ I, bareDegree G w) + (∑ w ∈ S, (10 - bareDegree G w)) ≤
    5 * I.card + 5 * S.card at hCap
  have hDelta : (∑ w ∈ S, (10 - bareDegree G w)) = S.card + ∑ w ∈ S, (9 - bareDegree G w) := by
    have hEach (w : Fin 67) (hw : w ∈ S) : 10 - bareDegree G w = 1 + (9 - bareDegree G w) := by
      have hB := hGrade w (mem_inter.mp hw).2
      omega
    rw [sum_congr rfl hEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hMarked := ten_twelve_high_marked_seven_spoke_budget hG hNo14 hAlpha hLowGrade
    hH hSpokes hI hI10 (mem_sdiff.mpr ⟨hs, hsI⟩)
  change 63 + bareContacts G (I \ H) s + (∑ w ∈ S, (7 - spokes G H w)) +
    ManyHigh.markedShortage G H I s ≤ 74 at hMarked
  refine ⟨hI, hI10, hsI, hLow, hWidth, ?_, ?_⟩
  · change 70 + (∑ w ∈ S, (9 - bareDegree G w)) ≤ 50 + 4 * S.card
    omega
  · change spokes G H s + (∑ w ∈ S, (7 - spokes G H w)) +
      ManyHigh.markedShortage G H I s ≤ 11
    omega

open Classical in
private theorem sole_grade_nine_selected_six_budget
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7)
    {I : Finset (Fin 67)} {v : Fin 67}
    (hUnique : ∀ w ∈ H, spokes G H w = 7 → w = v) (hvI : v ∉ I) :
    (∑ w ∈ I ∩ H, (7 - spokes G H w)) =
      (I ∩ H).card + ∑ w ∈ I ∩ H, (6 - spokes G H w) := by
  have hEach (w : Fin 67) (hw : w ∈ I ∩ H) :
      7 - spokes G H w = 1 + (6 - spokes G H w) := by
    obtain ⟨hwI, hwH⟩ := mem_inter.mp hw
    have hCap := hSpokes w hwH
    have hNe : spokes G H w ≠ 7 := fun h => hvI (hUnique w hwH h ▸ hwI)
    omega
  rw [sum_congr rfl hEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one]

open Classical in
private theorem sole_grade_nine_marked_shortage_term
    {I : Finset (Fin 67)} {s z : Fin 67} (hzH : z ∈ H) (hzI : z ∉ I) (hzS : z ≠ s) :
    2 - bareContacts G (I ∩ H) z ≤ ManyHigh.markedShortage G H I s :=
  single_le_sum (s := (H \ I).erase s) (f := fun w => 2 - bareContacts G (I ∩ H) w)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hzS, mem_sdiff.mpr ⟨hzH, hzI⟩⟩)

open Classical in
theorem ten_sole_seven_spoke_five_spoke_grade_nine_pure
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9)
    {v s x : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7)
    (hUnique : ∀ w ∈ H, spokes G H w = 7 → w = v)
    (hs : s ∈ H) (hs5 : spokes G H s = 5) (hs9 : bareDegree G s = 9)
    (hx : G.Adj s x) : Bare G s x := by
  by_contra hxExtra
  let I := insert x (univ.filter (Bare G s))
  let S := I ∩ H
  obtain ⟨_, _, _, _, hWidth, hRaw, hMark⟩ := sole_grade_nine_append_profile
    hG hNo14 hAlpha hLowGrade hH hSpokes hGrade hs hs9 hx hxExtra
  change S.card + spokes G H s = _ at hWidth
  change 70 + (∑ w ∈ S, (9 - bareDegree G w)) ≤ 50 + 4 * S.card at hRaw
  change spokes G H s + (∑ w ∈ S, (7 - spokes G H w)) +
    ManyHigh.markedShortage G H I s ≤ 11 at hMark
  have hWidth5 : S.card = 5 := by split at hWidth <;> omega
  have hAll9 (w : Fin 67) (hw : w ∈ S) : bareDegree G w = 9 := by
    have hTerm := single_le_sum (s := S) (f := fun w => 9 - bareDegree G w)
      (fun _ _ => Nat.zero_le _) hw
    have hCap := hGrade w (mem_inter.mp hw).2
    omega
  have hvCap := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hv hv7
  have hvI : v ∉ I := fun h => (show bareDegree G v ≠ 9 by omega) (hAll9 v (mem_inter.mpr ⟨h, hv⟩))
  have hvs : v ≠ s := fun h => (show spokes G H s ≠ 7 by omega) (h ▸ hv7)
  have hEmpty : S.filter (Bare G v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hwS, hvw⟩ := mem_filter.mp hw
    exact ten_twelve_high_seven_spoke_no_grade_nine_mate hG hNo14 hAlpha hLowGrade hH
      hSpokes hGrade hv (mem_inter.mp hwS).2 hv7 hvw (hAll9 w hwS)
  have hZero : bareContacts G S v = 0 := by simp [bareContacts, hEmpty]
  have hShort := sole_grade_nine_marked_shortage_term (G := G) hv hvI hvs
  have hCost := sole_grade_nine_selected_six_budget hSpokes hUnique hvI
  change (∑ w ∈ S, (7 - spokes G H w)) = S.card + ∑ w ∈ S, (6 - spokes G H w) at hCost
  change 2 - bareContacts G S v ≤ _ at hShort
  omega

open Classical in
theorem ten_sole_seven_spoke_three_or_four_spoke_grade_nine_pure
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9)
    {v s x : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7)
    (hUnique : ∀ w ∈ H, spokes G H w = 7 → w = v)
    (hSixExists : ∃ w ∈ H, spokes G H w = 6 ∧ bareDegree G w = 9)
    (hs : s ∈ H) (hsRange : 3 ≤ spokes G H s ∧ spokes G H s ≤ 4)
    (hs9 : bareDegree G s = 9) (hx : G.Adj s x) : Bare G s x := by
  obtain ⟨w, hw, hw6, hw9⟩ := hSixExists
  obtain ⟨_, _, _, _, _, hv8, _, _, _⟩ :=
    ten_sole_seven_spoke_six_spoke_grade_nine_rotation hG hNo14 hAlpha hLowGrade
      hH hSpokes hGrade hv hv7 hUnique hw hw6 hw9
  have hvPure (u : Fin 67) (hu : G.Adj v u) : Bare G v u :=
    ten_seven_spoke_grade_eight_neighbors_bare hG hNo14 hAlpha hLowGrade hH hSpokes hv hv8 hv7 hu
  have hvs : v ≠ s := fun h => (show spokes G H s ≠ 7 by omega) (h ▸ hv7)
  have hsvMiss : ¬ G.Adj s v := fun h =>
    ten_twelve_high_seven_spoke_no_grade_nine_mate hG hNo14 hAlpha hLowGrade
      hH hSpokes hGrade hv hs hv7 (hvPure s h.symm) hs9
  have hvPart := bareContacts_partition (G := G) (I := univ) (H := H) v
  rw [univ_inter] at hvPart
  change spokes G H v + bareContacts G H v = bareDegree G v at hvPart
  have hvOne : bareContacts G H v = 1 := by omega
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (H.filter (Bare G v)).card by
    change 0 < bareContacts G H v
    omega)
  obtain ⟨hzH, hvz⟩ := mem_filter.mp hz
  have hzGrade := ten_twelve_high_sole_seven_spoke_mate_grade_le_seven hG hNo14
    hAlpha hLowGrade hH hSpokes hGrade hv hzH hv7 hUnique hvz
  let A := univ.filter (Bare G s)
  have hOld (u : Fin 67) (hu : u ∈ A) : Bare G s u := (mem_filter.mp hu).2
  have hVOmitted {y : Fin 67} (hy : G.Adj s y) : v ∉ insert y A := by
    intro hIn
    rcases mem_insert.mp hIn with rfl | hIn
    · exact hsvMiss hy
    · exact hsvMiss (hOld v hIn).1
  have hA6Mate (u : Fin 67) (huH : u ∈ H) (hu6 : spokes G H u = 6)
      (hu9 : bareDegree G u = 9) (p : Fin 67) (hpH : p ∈ H) (hup : Bare G u p) :
      bareDegree G p = 9 ∧ 4 ≤ spokes G H p :=
    ten_sole_seven_spoke_six_spoke_grade_nine_mate_profile hG hNo14 hAlpha hLowGrade
      hH hSpokes hGrade hv hv7 hUnique huH hu6 hu9 hpH hup
  have hVCap {I : Finset (Fin 67)} : bareContacts G (I ∩ H) v ≤ 1 := by
    have hSub : (I ∩ H).filter (Bare G v) ⊆ H.filter (Bare G v) :=
      filter_subset_filter _ inter_subset_right
    exact (card_le_card hSub).trans_eq hvOne
  have hNoLow {y : Fin 67} (hyH : y ∉ H) (hy : G.Adj s y) : Bare G s y := by
    by_contra hyExtra
    let I := insert y A
    let S := I ∩ H
    have hvI : v ∉ I := hVOmitted hy
    obtain ⟨_, _, _, hLow, hWidth, hRaw, hMark⟩ :=
      sole_grade_nine_append_profile hG hNo14 hAlpha hLowGrade hH hSpokes hGrade hs hs9 hy hyExtra
    change y ∉ H → S = A ∩ H at hLow
    change S.card + spokes G H s = _ at hWidth
    rw [if_neg hyH] at hWidth
    change 70 + (∑ u ∈ S, (9 - bareDegree G u)) ≤ 50 + 4 * S.card at hRaw
    change spokes G H s + (∑ u ∈ S, (7 - spokes G H u)) +
      ManyHigh.markedShortage G H I s ≤ 11 at hMark
    have hCost := sole_grade_nine_selected_six_budget hSpokes hUnique hvI
    change (∑ u ∈ S, (7 - spokes G H u)) = S.card + ∑ u ∈ S, (6 - spokes G H u) at hCost
    have hShort := sole_grade_nine_marked_shortage_term (G := G) hv hvI hvs
    change 2 - bareContacts G S v ≤ _ at hShort
    have hV := hVCap (I := I)
    change bareContacts G S v ≤ 1 at hV
    have hUpper (u : Fin 67) (hu : u ∈ S) : spokes G H u ≤ 6 := by
      obtain ⟨huI, huH⟩ := mem_inter.mp hu
      have hCap := hSpokes u huH
      have hNe : spokes G H u ≠ 7 := fun h => hvI (hUnique u huH h ▸ huI)
      omega
    by_cases hs3 : spokes G H s = 3
    · have hEach (u : Fin 67) (hu : u ∈ S) :
          1 ≤ (9 - bareDegree G u) + (6 - spokes G H u) := by
        have huH := (mem_inter.mp hu).2
        have hCap := hGrade u huH
        have hC := hUpper u hu
        by_contra! hSmall
        have hu9 : bareDegree G u = 9 := by omega
        have hu6 : spokes G H u = 6 := by omega
        have huA := (mem_inter.mp (hLow hyH ▸ hu)).1
        have hLower := (hA6Mate u huH hu6 hu9 s hs (sole_purity_bare_symm (hOld u huA))).2
        omega
      have hSum := sum_le_sum (s := S) hEach
      simp only [sum_const, smul_eq_mul, mul_one, sum_add_distrib] at hSum
      omega
    · have hs4 : spokes G H s = 4 := by omega
      have hAll9 (u : Fin 67) (hu : u ∈ S) : bareDegree G u = 9 := by
        have hCap := hGrade u (mem_inter.mp hu).2
        have hTerm := single_le_sum (s := S) (f := fun u => 9 - bareDegree G u)
          (fun _ _ => Nat.zero_le _) hu
        omega
      have hEmpty : S.filter (Bare G v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨huS, hvu⟩ := mem_filter.mp hu
        have hMate := ten_twelve_high_sole_seven_spoke_mate_grade_le_seven hG hNo14
          hAlpha hLowGrade hH hSpokes hGrade hv (mem_inter.mp huS).2 hv7 hUnique hvu
        have hu9 := hAll9 u huS
        omega
      have hZero : bareContacts G S v = 0 := by simp [bareContacts, hEmpty]
      obtain ⟨u, huS⟩ := card_pos.mp (show 0 < S.card by omega)
      have huH := (mem_inter.mp huS).2
      have huA := (mem_inter.mp (hLow hyH ▸ huS)).1
      have hu9 := hAll9 u huS
      have hu6 : spokes G H u = 6 := by
        have hC := hUpper u huS
        have hTerm := single_le_sum (s := S) (f := fun u => 6 - spokes G H u)
          (fun _ _ => Nat.zero_le _) huS
        omega
      have hus := sole_purity_bare_symm (hOld u huA)
      obtain ⟨K, _, _, hvK, _, _, hKeep, hProfile, hBudget⟩ :=
        ten_sole_seven_spoke_six_spoke_grade_nine_rotation hG hNo14 hAlpha hLowGrade
          hH hSpokes hGrade hv hv7 hUnique huH hu6 hu9
      let R := (K ∩ H).erase v
      have hsR : s ∈ R := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hus⟩, hs⟩)
      have hSplit := sum_erase_add R (fun p => 6 - spokes G H p) hsR
      have hTwo : 6 - spokes G H s = 2 := by omega
      rw [hTwo] at hSplit
      change (∑ p ∈ R, (6 - spokes G H p)) + ManyHigh.markedShortage G H K u ≤ 2 at hBudget
      have hzK : z ∉ K := by
        intro hzK
        have hzR : z ∈ R := mem_erase.mpr ⟨Ne.symm hvz.1.ne, mem_inter.mpr ⟨hzK, hzH⟩⟩
        have hz9 := (hProfile z hzR).1
        omega
      have hzu : z ≠ u := fun h => (show bareDegree G z ≠ 9 by omega) (h.symm ▸ hu9)
      have hZShort := sole_grade_nine_marked_shortage_term (G := G) hzH hzK hzu
      have hZCap : bareContacts G (K ∩ H) z ≤ 1 := by
        have hSub : (K ∩ H).filter (Bare G z) ⊆ {v} := by
          intro p hp
          obtain ⟨hpK, hzp⟩ := mem_filter.mp hp
          apply mem_singleton.mpr
          by_contra hpNe
          have hpR : p ∈ R := mem_erase.mpr ⟨hpNe, hpK⟩
          by_cases hps : p = s
          · have hsz : Bare G s z := hps ▸ sole_purity_bare_symm hzp
            have hzS : z ∈ S := (hLow hyH).symm ▸
              mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsz⟩, hzH⟩
            have hz9 := hAll9 z hzS
            omega
          · have hpTerm := single_le_sum (s := R.erase s) (f := fun p => 6 - spokes G H p)
              (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hps, hpR⟩)
            have hpUpper := (hProfile p hpR).2.2
            have hp6 : spokes G H p = 6 := by omega
            have hz9 := (hA6Mate p (mem_inter.mp hpK).2 hp6 (hProfile p hpR).1 z hzH
              (sole_purity_bare_symm hzp)).1
            omega
        change ((K ∩ H).filter (Bare G z)).card ≤ 1
        simpa using card_le_card hSub
      omega
  have hHighExtra {y : Fin 67} (hyH : y ∈ H) (hy : G.Adj s y)
      (hyExtra : ¬ Bare G s y) : Bare G v y := by
    let I := insert y A
    let S := I ∩ H
    have hvI : v ∉ I := hVOmitted hy
    obtain ⟨_, _, _, _, hWidth, _, hMark⟩ :=
      sole_grade_nine_append_profile hG hNo14 hAlpha hLowGrade hH hSpokes hGrade hs hs9 hy hyExtra
    change S.card + spokes G H s = _ at hWidth
    rw [if_pos hyH] at hWidth
    change spokes G H s + (∑ u ∈ S, (7 - spokes G H u)) +
      ManyHigh.markedShortage G H I s ≤ 11 at hMark
    have hCost := sole_grade_nine_selected_six_budget hSpokes hUnique hvI
    change (∑ u ∈ S, (7 - spokes G H u)) = S.card + ∑ u ∈ S, (6 - spokes G H u) at hCost
    have hShort := sole_grade_nine_marked_shortage_term (G := G) hv hvI hvs
    change 2 - bareContacts G S v ≤ _ at hShort
    have hV := hVCap (I := I)
    change bareContacts G S v ≤ 1 at hV
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (S.filter (Bare G v)).card by
      change 0 < bareContacts G S v
      omega)
    obtain ⟨hpS, hvp⟩ := mem_filter.mp hp
    obtain ⟨hpI, hpH⟩ := mem_inter.mp hpS
    have hp6 : spokes G H p = 6 := by
      have hpCap := hSpokes p hpH
      have hpNe : spokes G H p ≠ 7 := fun h => hvI (hUnique p hpH h ▸ hpI)
      have hTerm := single_le_sum (s := S) (f := fun u => 6 - spokes G H u)
        (fun _ _ => Nat.zero_le _) hpS
      omega
    have hpCap := ten_twelve_high_sole_seven_spoke_mate_grade_le_seven hG hNo14
      hAlpha hLowGrade hH hSpokes hGrade hv hpH hv7 hUnique hvp
    have hPart := bareContacts_partition (G := G) (I := univ) (H := H) p
    rw [univ_inter] at hPart
    change spokes G H p + bareContacts G H p = bareDegree G p at hPart
    have hPOne : (H.filter (Bare G p)).card ≤ 1 := by
      change bareContacts G H p ≤ 1
      omega
    rcases mem_insert.mp hpI with rfl | hpA
    · exact hvp
    · have hvP : v ∈ H.filter (Bare G p) := mem_filter.mpr ⟨hv, sole_purity_bare_symm hvp⟩
      have hsP : s ∈ H.filter (Bare G p) :=
        mem_filter.mpr ⟨hs, sole_purity_bare_symm (hOld p hpA)⟩
      exact (hvs (card_le_one.mp hPOne v hvP s hsP)).elim
  by_contra hxExtra
  have hxH : x ∈ H := by
    by_contra hxH
    exact hxExtra (hNoLow hxH hx)
  obtain ⟨y, hys, hyx⟩ : ∃ y, G.Adj y s ∧ G.Adj y x := by
    by_contra hNone
    exact hxExtra ⟨hx, hNone⟩
  have hyExtra : ¬ Bare G s y := fun hBare => hBare.2 ⟨x, hx.symm, hyx.symm⟩
  have hyH : y ∈ H := by
    by_contra hyH
    exact hyExtra (hNoLow hyH hys.symm)
  have hxV : x ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hxH, hHighExtra hxH hx hxExtra⟩
  have hyV : y ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hyH, hHighExtra hyH hys.symm hyExtra⟩
  exact hyx.ne (card_le_one.mp (show (H.filter (Bare G v)).card ≤ 1 by
    change bareContacts G H v ≤ 1
    omega) y hyV x hxV)

#print axioms ten_sole_seven_spoke_five_spoke_grade_nine_pure
#print axioms ten_sole_seven_spoke_three_or_four_spoke_grade_nine_pure

end
end Erdos151.Order67.ElevenHighThirteen
