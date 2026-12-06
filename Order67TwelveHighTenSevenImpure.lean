import Order67TwelveHighTenSevenDegreeTen

/-! The two additional neighbors of an impure mate and their retained ten-sets. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open TwelveHighUpper (low_contacts_drop_at_most_one omitted_of_positive_low_contacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem ten_width_four_retaining_grade_ten_with_low_four_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {I : Finset (Fin 67)} {s u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hs : s ∈ H) (huI : u ∈ I ∩ H) (hu10 : bareDegree G u = 10) (hu4 : spokes G H u ≤ 4)
    (hWidth : (I ∩ H).card ≤ 4) (hQ : 5 ≤ bareContacts G (I \ H) s)
    (hP : 7 ≤ bareContacts G I s) : False := by
  let S := I ∩ H
  have hFour : S.card = 4 := by
    change S.card ≤ 4 at hWidth
    by_contra! hNot
    exact ten_no_width_three_retaining_five_lows hG hNo14 hAlpha hLowGrade (u := s)
      hI hI10 (by change S.card ≤ 3; omega) hQ
  have hsI := omitted_of_positive_low_contacts hI
    (by omega : 0 < bareContacts G (I \ H) s)
  have hFloor := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 hsI hP
  have hCap := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  change (∑ w ∈ I, bareDegree G w) + (∑ w ∈ S, (10 - bareDegree G w)) ≤
    5 * I.card + 5 * S.card at hCap
  have hMarked := ten_twelve_high_marked_spoke_deficit_bound hG hNo14 hAlpha hLowGrade hH
    hI hI10 (mem_sdiff.mpr ⟨hs, hsI⟩)
  change 63 + bareContacts G (I \ H) s + (∑ w ∈ S, (8 - spokes G H w)) ≤ 74 + S.card at hMarked
  have hEach (w : Fin 67) (hw : w ∈ S) :
      3 + (if w = u then 1 else 0) ≤ (10 - bareDegree G w) + (8 - spokes G H w) := by
    by_cases hEq : w = u
    · subst w
      simp only [if_true, hu10, Nat.sub_self, zero_add]
      omega
    · have hPair := ten_twelve_high_grade_add_spokes_le_fifteen hG hNo14 hAlpha hLowGrade hH
        hSpokes (mem_inter.mp hw).2
      simp only [hEq, if_false, add_zero]
      omega
  have hMem : u ∈ S := huI
  have hUnit : (∑ w ∈ S, if w = u then (1 : Nat) else 0) = 1 := by simp [hMem]
  have hSum := sum_le_sum (s := S) hEach
  simp only [sum_add_distrib, sum_const, smul_eq_mul, hFour, hUnit] at hSum
  omega

open Classical in
private theorem ten_six_spoke_grade_eight_append_has_successor
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    {s x : Fin 67} (hs8 : bareDegree G s = 8) (hs6 : spokes G H s = 6)
    (hx : G.Adj s x) (hxExtra : ¬ Bare G s x)
    (hRawCap : ∑ w ∈ insert x (univ.filter (Bare G s)), bareDegree G w ≤ 57) :
    let J := insert x (univ.filter (Bare G s))
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 10 ∧ OrdinaryEnlargementStep G J I ∧
      7 ≤ bareContacts G I s ∧ 5 ≤ bareContacts G (I \ H) s ∧
      (∀ w ∈ J ∩ H, w ∉ I → 6 ≤ bareContacts G (I \ H) s) := by
  dsimp only
  let A := univ.filter (Bare G s)
  let C := (lows H).filter (Bare G s)
  let J := insert x A
  have hA8 : A.card = 8 := hs8
  have hC6 : C.card = 6 := hs6
  have hCA : C ⊆ A := filter_subset_filter _ (subset_univ _)
  have hxA : x ∉ A := fun h => hxExtra (mem_filter.mp h).2
  have hAJ : A ⊆ J := subset_insert _ _
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ s
  have hJ : G.IsIndepSet J := indep_insert_of_misses hA
    (fun w hw hEdge => (mem_filter.mp hw).2.2 ⟨x, hx.symm, hEdge⟩)
  have hJ9 : J.card = 9 := by
    change (insert x A).card = 9
    rw [card_insert_of_notMem hxA, hA8]
  have hQJ : 6 ≤ bareContacts G (J \ H) s := by
    rw [← hC6]
    exact card_le_card (show C ⊆ (J \ H).filter (Bare G s) from fun w hw =>
      let hwC := mem_filter.mp hw
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (hCA hw), (mem_sdiff.mp hwC.1).2⟩,
        hwC.2⟩)
  have hPJ : 8 ≤ bareContacts G J s := by
    rw [← hA8]
    exact card_le_card (show A ⊆ J.filter (Bare G s) from fun w hw =>
      mem_filter.mpr ⟨mem_insert_of_mem hw, (mem_filter.mp hw).2⟩)
  have hsJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) s)
  have hNoLocal : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hJ9
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ w ∈ J, bareDegree G w) = effective G J + _ at hRaw
    change (∑ w ∈ J, bareDegree G w) ≤ 57 at hRawCap
    have hCharge := single_le_sum (s := univ \ J) (f := fun w => bareContacts G J w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hsJ⟩)
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNoLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hJ9]
  have hASub : A \ I ⊆ J \ I := sdiff_subset_sdiff_left I hAJ
  have hALost := (card_le_card hASub).trans hStep.lost
  have hAPart := card_sdiff_add_card_inter A I
  have hAContacts : (A ∩ I).card ≤ bareContacts G I s := card_le_card
    (show A ∩ I ⊆ I.filter (Bare G s) from fun w hw =>
      mem_filter.mpr ⟨(mem_inter.mp hw).2, (mem_filter.mp (mem_inter.mp hw).1).2⟩)
  have hQDiff := low_contacts_drop_at_most_one (H := H) s hStep
  refine ⟨I, hI, hI10, hStep, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro w hw hwI
    have hCI : C ⊆ I := by
      intro z hz
      by_contra hzI
      have hwz : w ≠ z := fun heq =>
        (mem_sdiff.mp (mem_filter.mp hz).1).2 (heq ▸ (mem_inter.mp hw).2)
      have hPair : ({w, z} : Finset (Fin 67)) ⊆ J \ I :=
        insert_subset (mem_sdiff.mpr ⟨(mem_inter.mp hw).1, hwI⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hAJ (hCA hz), hzI⟩))
      have hCard := card_le_card hPair
      have hOneLost : (J \ I).card ≤ 1 := hStep.lost
      simp [hwz] at hCard
      omega
    rw [← hC6]
    exact card_le_card (show C ⊆ (I \ H).filter (Bare G s) from fun z hz =>
      let hzC := mem_filter.mp hz
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hCI hz, (mem_sdiff.mp hzC.1).2⟩, hzC.2⟩)

open Classical in
theorem ten_twelve_high_impure_mate_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {s u v : Fin 67} (hs : s ∈ H) (hu : u ∈ H) (hv : v ∈ H)
    (hs8 : bareDegree G s = 8) (hs6 : spokes G H s = 6)
    (hu10 : bareDegree G u = 10) (hv7 : spokes G H v = 7)
    (hsu : Bare G s u) (hsv : Bare G s v)
    (hImpure : ¬ (∀ w, G.Adj s w → Bare G s w)) : False := by
  let A := univ.filter (Bare G s)
  let C := (lows H).filter (Bare G s)
  let B := univ.filter (Bare G u)
  have hA8 : A.card = 8 := hs8
  have hC6 : C.card = 6 := hs6
  have hVA : v ∈ A := mem_filter.mpr ⟨mem_univ v, hsv⟩
  have hUA : u ∈ A := mem_filter.mpr ⟨mem_univ u, hsu⟩
  have huv : u ≠ v := by
    intro heq
    subst v
    have hLimit := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hu10
    omega
  obtain ⟨hUnique, _, _, hOther, hu4⟩ :=
    ten_twelve_high_grade_ten_profile_if_seven_spokes hG hNo14 hAlpha hLowGrade hH
      hSpokes hu hu10 hv hv7
  have hLowEq : A \ H = C := by ext w; simp [A, C, lows, and_comm]
  have hS2 : (A ∩ H).card = 2 := by
    have hPart := card_sdiff_add_card_inter A H
    rw [hLowEq] at hPart
    omega
  have hHighEq : A ∩ H = {u, v} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_inter.mpr ⟨hUA, hu⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hVA, hv⟩))
    · simp [hS2, huv]
  have hv8 : bareDegree G v = 8 := by
    have hCap := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hv hv7
    have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) v
    rw [univ_inter] at hSplit
    change spokes G H v + bareContacts G H v = bareDegree G v at hSplit
    have hvBare : Bare G v s := ⟨hsv.1.symm, fun ⟨z, hzv, hzs⟩ => hsv.2 ⟨z, hzs, hzv⟩⟩
    have hPos : 0 < bareContacts G H v := card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, hvBare⟩⟩
    omega
  have hOldRaw : (∑ w ∈ A, bareDegree G w) ≤ 48 := by
    have hSum := sum_sdiff (f := bareDegree G) (show A ∩ H ⊆ A from inter_subset_left)
    rw [sdiff_inter_self_left, hLowEq, hHighEq] at hSum
    rw [sum_insert (show u ∉ ({v} : Finset (Fin 67)) by simpa using huv),
      sum_singleton, hu10, hv8] at hSum
    have hLow (w : Fin 67) (hw : w ∈ C) : bareDegree G w ≤ 5 :=
      hLowGrade w (mem_sdiff.mp (mem_filter.mp hw).1).2
    have hLowSum := sum_le_sum (s := C) hLow
    simp only [sum_const, smul_eq_mul, hC6] at hLowSum
    omega
  have hAppend (x : Fin 67) (hx : G.Adj s x) (hxExtra : ¬ Bare G s x) :
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 10 ∧
        OrdinaryEnlargementStep G (insert x A) I ∧ 7 ≤ bareContacts G I s ∧
        5 ≤ bareContacts G (I \ H) s ∧ (∀ w ∈ (insert x A) ∩ H, w ∉ I →
          6 ≤ bareContacts G (I \ H) s) := by
    have hxA : x ∉ A := fun h => hxExtra (mem_filter.mp h).2
    have hxB : bareDegree G x ≤ 9 := by
      have hTop := (bare_degree_le_independence_number G x).trans hAlpha.le
      by_contra! hMany
      have hx10 : bareDegree G x = 10 := by omega
      have hReverse := ten_grade_ten_neighbors_bare hAlpha hx10 hx.symm
      exact hxExtra ⟨hx, fun ⟨z, hzs, hzx⟩ => hReverse.2 ⟨z, hzx, hzs⟩⟩
    have hCap : (∑ w ∈ insert x A, bareDegree G w) ≤ 57 := by
      rw [sum_insert hxA]
      omega
    exact ten_six_spoke_grade_eight_append_has_successor hG hNo14 hs8 hs6 hx hxExtra hCap
  have hExtraHigh (x : Fin 67) (hx : G.Adj s x) (hxExtra : ¬ Bare G s x) : x ∈ H := by
    by_contra hxLow
    obtain ⟨I, hI, hI10, hStep, hP, hQ, hLoss⟩ := hAppend x hx hxExtra
    have hSub : (insert x A) ∩ H ⊆ A ∩ H := by
      intro z hz
      obtain ⟨hzA, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzA with rfl | hzA
      · exact (hxLow hzH).elim
      · exact mem_inter.mpr ⟨hzA, hzH⟩
    have hCap := card_le_card hSub
    have hWidth := step_high_bound (H := H) hStep
    by_cases huI : u ∈ I
    · exact ten_width_four_retaining_grade_ten_with_low_four_impossible
        hG hNo14 hAlpha hLowGrade hH hSpokes hI hI10 hs (mem_inter.mpr ⟨huI, hu⟩)
        hu10 hu4 (by omega) hQ hP
    · have hQ6 := hLoss u (mem_inter.mpr ⟨mem_insert_of_mem hUA, hu⟩) huI
      exact ten_twelve_high_no_width_four_retaining_seven_and_six hG hNo14 hAlpha hLowGrade
        hH hSpokes hI hI10 hs (by omega) hQ6 hP
  have hExtraRow (x : Fin 67) (hx : G.Adj s x) (hxExtra : ¬ Bare G s x) :
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ u ∈ I ∧ x ∈ I ∧
        spokes G H x = 6 ∧ (∀ y ∈ (H \ I).erase s, 2 ≤ bareContacts G (I ∩ H) y) := by
    obtain ⟨I, hI, hI10, hStep, hP, hQ, hLoss⟩ := hAppend x hx hxExtra
    let J := insert x A
    let S := I ∩ H
    let W := (H \ I).erase s
    let D := fun y => 2 - bareContacts G S y
    let c : ManyHigh.Context G H := ⟨hG, hNo14, hH.trans_le (by decide), hLowGrade,
      fun y hy => (hSpokes y hy).trans (by decide)⟩
    have hxH := hExtraHigh x hx hxExtra
    have hxA : x ∉ A := fun h => hxExtra (mem_filter.mp h).2
    have hxu : x ≠ u := fun h => hxA (h.symm ▸ hUA)
    have hxv : x ≠ v := fun h => hxA (h.symm ▸ hVA)
    have hChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
    have hCount := enlargement_chain_high_count (H := H) hChain
    have hSub : J ∩ H ⊆ insert x (A ∩ H) := by
      intro z hz
      obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzJ with rfl | hzA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hzA, hzH⟩)
    have hJWidth : (J ∩ H).card ≤ 3 := by
      have h := (card_le_card hSub).trans (card_insert_le x (A ∩ H))
      omega
    have huJ : u ∈ J ∩ H := mem_inter.mpr ⟨mem_insert_of_mem hUA, hu⟩
    have hKeep : J ∩ H ⊆ I := by
      intro y hyJ
      by_contra hyI
      have hSomeLost : 0 < ((J ∩ H) \ I).card :=
        card_pos.mpr ⟨y, mem_sdiff.mpr ⟨hyJ, hyI⟩⟩
      have hQ6 := hLoss y hyJ hyI
      exact ten_twelve_high_no_width_four_retaining_seven_and_six hG hNo14 hAlpha hLowGrade
        hH hSpokes hI hI10 hs (by omega) hQ6 hP
    have huS : u ∈ S := mem_inter.mpr ⟨hKeep huJ, hu⟩
    have hvS : v ∈ S := mem_inter.mpr
      ⟨hKeep (mem_inter.mpr ⟨mem_insert_of_mem hVA, hv⟩), hv⟩
    have hxS : x ∈ S := mem_inter.mpr
      ⟨hKeep (mem_inter.mpr ⟨mem_insert_self _ _, hxH⟩), hxH⟩
    have hS5 : S.card = 5 := by
      change (I ∩ H).card = 5
      by_contra! hNot
      exact ten_width_four_retaining_grade_ten_with_low_four_impossible
        hG hNo14 hAlpha hLowGrade hH hSpokes hI hI10 hs huS hu10 hu4 (by omega) hQ hP
    have hsI := omitted_of_positive_low_contacts hI
      (by omega : 0 < bareContacts G (I \ H) s)
    have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten hG hNo14 hI
      (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
    have hMarked := c.marked_budget hI (mem_sdiff.mpr ⟨hs, hsI⟩)
    change effective G I + bareContacts G (I \ H) s +
      (∑ y ∈ S, (8 - spokes G H y)) + (∑ y ∈ W, D y) ≤
      5 * I.card + 2 * H.card + S.card at hMarked
    have hSix (y : Fin 67) (hy : y ∈ H) (hyv : y ≠ v) : spokes G H y ≤ 6 := by
      have hCap := hSpokes y hy
      by_contra! hMost
      exact hyv (hUnique y hy (by omega))
    have hx6 := hSix x hxH hxv
    have hEach (y : Fin 67) (hy : y ∈ S) :
        2 + (if y = u then 2 else 0) + (if y = x then 6 - spokes G H x else 0) ≤
        (8 - spokes G H y) + (if y = v then 1 else 0) := by
      by_cases hEqU : y = u
      · subst y
        simp only [if_true, hxu.symm, huv, if_false, add_zero]
        omega
      by_cases hEqV : y = v
      · subst y
        simp [huv.symm, hxv.symm, hv7]
      by_cases hEqX : y = x
      · subst y
        simp only [hxu, hxv, if_true, if_false, add_zero]
        omega
      · have hCap := hSix y (mem_inter.mp hy).2 hEqV
        simp only [hEqU, hEqV, hEqX, if_false, add_zero]
        omega
    have hSum := sum_le_sum (s := S) hEach
    simp only [sum_add_distrib, sum_const, smul_eq_mul, hS5] at hSum
    have hUIndicator : (∑ y ∈ S, if y = u then (2 : Nat) else 0) = 2 := by simp [huS]
    have hVIndicator : (∑ y ∈ S, if y = v then (1 : Nat) else 0) = 1 := by simp [hvS]
    have hXIndicator : (∑ y ∈ S, if y = x then 6 - spokes G H x else 0) = 6 - spokes G H x := by
      simp [hxS]
    rw [hUIndicator, hVIndicator, hXIndicator] at hSum
    have hxEq : spokes G H x = 6 := by omega
    refine ⟨I, hI, (mem_inter.mp huS).1, (mem_inter.mp hxS).1, hxEq, ?_⟩
    intro y hy
    change y ∈ W at hy
    have hTerm := single_le_sum (s := W) (f := D) (fun _ _ => Nat.zero_le _) hy
    change 2 - bareContacts G S y ≤ _ at hTerm
    change 2 ≤ bareContacts G S y
    omega

  push Not at hImpure
  obtain ⟨x, hx, hxExtra⟩ := hImpure
  obtain ⟨y, hys, hyx⟩ : ∃ y, G.Adj y s ∧ G.Adj y x := by
    by_contra hNone
    exact hxExtra ⟨hx, hNone⟩
  have hyExtra : ¬ Bare G s y := fun h => h.2 ⟨x, hx.symm, hyx.symm⟩
  have hyH := hExtraHigh y hys.symm hyExtra
  obtain ⟨I, hI, huI, hxI, _, hSaturated⟩ := hExtraRow x hx hxExtra
  obtain ⟨_, _, _, _, hy6, _⟩ := hExtraRow y hys.symm hyExtra
  have hyI : y ∉ I := fun h => hI h hxI hyx.ne hyx
  have hysNe : y ≠ s := hys.ne
  have hyContacts := hSaturated y (mem_erase.mpr ⟨hysNe, mem_sdiff.mpr ⟨hyH, hyI⟩⟩)
  have hy8 : bareDegree G y ≤ 8 := by
    have hTop := (bare_degree_le_independence_number G y).trans hAlpha.le
    by_contra! hLarge
    by_cases hy10 : bareDegree G y = 10
    · have hCap := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hy10
      omega
    · have hy9 : bareDegree G y = 9 := by omega
      have hReverse := ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs
        hG hNo14 hAlpha hLowGrade hH hyH hy9 hy6 hys
      exact hyExtra ⟨hys.symm, fun ⟨z, hzs, hzy⟩ => hReverse.2 ⟨z, hzy, hzs⟩⟩
  have hyHighCap : bareContacts G H y ≤ 2 := by
    have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) y
    rw [univ_inter] at hSplit
    change spokes G H y + bareContacts G H y = bareDegree G y at hSplit
    omega
  have hAllHigh : (I ∩ H).filter (Bare G y) = H.filter (Bare G y) := by
    apply eq_of_subset_of_card_le (filter_subset_filter _ inter_subset_right)
    change bareContacts G H y ≤ bareContacts G (I ∩ H) y
    omega
  have hyB : y ∉ B := by
    intro hyB
    have huy := (mem_filter.mp hyB).2.1
    exact hsu.2 ⟨y, hys, huy.symm⟩
  have hyv : y ≠ v := fun h => hyExtra (h.symm ▸ hsv)
  have hyBOut : y ∈ (H \ B).erase u :=
    mem_erase.mpr ⟨fun h => hyExtra (h.symm ▸ hsu), mem_sdiff.mpr ⟨hyH, hyB⟩⟩
  have hBack := hOther y hyBOut hyv
  change 2 ≤ bareContacts G (B ∩ H) y at hBack
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((B ∩ H).filter (Bare G y)).card by
    change 0 < bareContacts G (B ∩ H) y
    omega)
  have hzB := (mem_inter.mp (mem_filter.mp hz).1).1
  have hzI : z ∈ I := by
    have hzH := (mem_inter.mp (mem_filter.mp hz).1).2
    have hzHigh : z ∈ H.filter (Bare G y) := mem_filter.mpr ⟨hzH, (mem_filter.mp hz).2⟩
    rw [← hAllHigh] at hzHigh
    exact (mem_inter.mp (mem_filter.mp hzHigh).1).1
  have huz := (mem_filter.mp hzB).2.1
  exact hI huI hzI huz.ne huz

#print axioms ten_twelve_high_impure_mate_impossible

end
end Erdos151.Order67.ElevenHighThirteen
