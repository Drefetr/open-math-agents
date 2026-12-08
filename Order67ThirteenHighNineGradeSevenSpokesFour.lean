import Order67ThirteenHighNineGradeSevenSpokesTwo
import Order67TenAnchorLinkCaps

/-!
# The `t = 3` grade-seven case at thirteen highs

Reference: `Erdos 151 Order 67 Proof.md`, lines 3306-3308.

At a grade-seven hub `u` with four low bare spokes (`t = 3` high bare neighbours
`S`), the bare seven-set `A = N_b(u)` has width three.  Any independent eight-set
`J ⊆ K = lows H ∪ S` retaining six of `A` would enlarge to a maximum nine-set of
width five; the budget then forces every selected high to have bare degree seven.
Writing `D` for the total ordinary contacts of the omitted highs `W` and
`e = D - 9`, the incidence and slot counts give

* `q_L ≥ 12 + e` one-contact lows and `q_W ≥ 9 - e` one-contact highs;
* a fibre-size cap `h_a ≤ 5` (empty), `2` (singleton), `0` (full).

For `e ≥ 1` the caps and the slot budget are already contradictory.  For `e = 0`
the four available slots force an empty private fibre carrying at least four sole
holders `M`.  The group `M` is triangle-free with independence at most two, so
every member lies in a nonadjacent pair; swapping that pair in forces bare degree
seven and hence three bare high neighbours, all lying outside `M`.  Capacity two
per receiver then yields `3m ≤ 2(9 - m)`, contradicting `m ≥ 4`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem thirteen_bare_symm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzx, hzy⟩ => h.2 ⟨z, hzy, hzx⟩⟩

open Classical in
/-- A sole high holder of an anchor sees every low private vertex of that anchor,
provided every eight-set retaining enough of `A` meets it. -/
private theorem thirteen_holder_sees_private
    {J A K W : Finset (Fin 67)} {a v x : Fin 67}
    (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (ha : a ∈ J) (hJK : J ⊆ K)
    (hv : v ∈ fiber G J W a) (hvNotJ : v ∉ J)
    (hx : x ∈ fiber G J (K \ J) a) (hLost : (A \ J).card ≤ 1)
    (hMeet : ∀ T ⊆ K, G.IsIndepSet T → T.card = 8 → (A \ T).card ≤ 2 →
      0 < ordinaryContacts G T v) :
    G.Adj v x := by
  have hxOut : x ∉ J := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hxpriv : OrdinaryPrivateAt G J a x := fiber_private hx hxOut
  obtain ⟨hT, hTcard⟩ := swap_one hJ ha hxpriv
  have hT8 : (insert x (J.erase a)).card = 8 := by rw [hTcard, hJ8]
  have hxK : x ∈ K := (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hTK : insert x (J.erase a) ⊆ K := insert_subset hxK ((erase_subset _ _).trans hJK)
  have hLostT : (A \ insert x (J.erase a)).card ≤ 2 := by
    have hsub : A \ insert x (J.erase a) ⊆ (A \ J) ∪ ({a} : Finset (Fin 67)) := by
      intro z hz
      obtain ⟨hzA, hzT⟩ := mem_sdiff.mp hz
      by_cases hzJ : z ∈ J
      · have hza : z = a := by
          by_contra hne
          exact hzT (mem_insert_of_mem (mem_erase.mpr ⟨hne, hzJ⟩))
        exact mem_union_right _ (mem_singleton.mpr hza)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hzA, hzJ⟩)
    have hcard := card_le_card hsub
    have h2 := card_union_le (A \ J) ({a} : Finset (Fin 67))
    simp only [card_singleton] at h2
    omega
  obtain ⟨y, hy⟩ := card_pos.mp (hMeet _ hTK hT hT8 hLostT)
  have hyT := (mem_filter.mp hy).1
  have hvy := (mem_filter.mp hy).2
  rcases mem_insert.mp hyT with rfl | hyJ
  · exact hvy
  · have hvOne : J.filter (G.Adj v) = {a} := (mem_filter.mp hv).2
    have hy' : y ∈ J.filter (G.Adj v) :=
      mem_filter.mpr ⟨mem_of_mem_erase hyJ, hvy⟩
    rw [hvOne] at hy'
    exact absurd (mem_singleton.mp hy') (ne_of_mem_erase hyJ)

open Classical in
/-- A maximum nine-set of width at most five retaining five bare neighbours of
an omitted hub has width exactly five and all its high vertices have bare
degree seven. -/
private theorem thirteen_width_five_grades
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 9)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (huI : u ∉ I)
    (hWidth : (I ∩ H).card ≤ 5) (hRetain : 5 ≤ bareContacts G I u) :
    (I ∩ H).card = 5 ∧ ∀ v ∈ I ∩ H, bareDegree G v = 7 := by
  have hFloor := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  change 52 ≤ effective G I at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCharge := single_le_sum (s := univ \ I) (f := fun z => bareContacts G I z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hBudget := nine_grade_seven_raw_budget hG hNo14 hAlpha hLowGrade hGrade hI hI9
  have hWidth5 : (I ∩ H).card = 5 := by omega
  have hExcess : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 3 := by omega
  constructor
  · exact hWidth5
  · intro v hv
    by_contra hNot
    have hvLt : bareDegree G v < 7 := by
      have := hGrade v (mem_inter.mp hv).2
      omega
    have hStrict := sum_lt_sum (s := I ∩ H) (g := fun _ => 7)
      (fun x hx => hGrade x (mem_inter.mp hx).2) ⟨v, hv, hvLt⟩
    have hHighRaw : (∑ x ∈ I ∩ H, bareDegree G x) < 35 := by
      simpa [hWidth5] using hStrict
    have hLowCard : (I \ H).card = 4 := by
      have hPart := card_sdiff_add_card_inter I H
      omega
    have hLowRaw : (∑ x ∈ I \ H, bareDegree G x) ≤ 20 := by
      simpa [hLowCard] using sum_le_sum (s := I \ H)
        (fun x hx => hLowGrade x (mem_sdiff.mp hx).2)
    have hCut := sum_sdiff (f := bareDegree G) (inter_subset_left : I ∩ H ⊆ I)
    rw [sdiff_inter_self_left] at hCut
    omega

open Classical in
/-- At thirteen highs and ordinary independence nine, a grade-seven high with a
uniform four-spoke bound has at most three low bare spokes. -/
theorem thirteen_nine_grade_seven_spokes_le_three
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 4)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7) :
    spokes G H u ≤ 3 := by
  classical
  by_contra! hBig
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  let S := A ∩ H
  let K := lows H ∪ S
  let W := H \ insert u S
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hA7 : A.card = 7 := hu7
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G u x := (mem_filter.mp hx).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hSH : S ⊆ H := inter_subset_right
  have huS : u ∉ S := fun h => huA (mem_inter.mp h).1
  have hSWidth : S.card = bareContacts G H u := by
    change (A ∩ H).card = (H.filter (Bare G u)).card
    apply congrArg card
    ext x
    simp [A, and_comm]
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hSpokesEq : spokes G H u = 4 := le_antisymm (hSeven u hu hu7) hBig
  have hS3 : S.card = 3 := by omega
  have hAK : A ⊆ K := by
    intro x hx
    by_cases hxH : x ∈ H
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxH⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, hxH⟩)
  have hKHigh : K ∩ H = S := by
    ext x
    simp only [K, lows, mem_inter, mem_union, mem_sdiff, mem_univ, true_and]
    exact ⟨fun ⟨h, hxH⟩ => h.resolve_left (fun hxNH => hxNH hxH),
      fun hxS => ⟨Or.inr hxS, hSH hxS⟩⟩
  have huW : u ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hCover : insert u W = H \ S := by
    ext x
    by_cases hx : x = u
    · subst x
      simp [hu, huS]
    · simp [W, hx]
  have hK : K = univ \ insert u W := by
    rw [hCover]
    ext x
    simp [K, lows]
    tauto
  have huK : u ∉ K := by
    rw [hK]
    exact fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hWOutside (v : Fin 67) (hv : v ∈ W) : v ∉ K := by
    rw [hK]
    exact fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hv)
  have hLSize : (lows H).card = 54 := by simp [lows, card_sdiff, hH]
  have hKSize : K.card = 54 + S.card := by
    rw [← hLSize]
    exact card_union_of_disjoint (disjoint_left.mpr fun x hxL hxS =>
      (mem_sdiff.mp hxL).2 (hSH hxS))
  have hWSize : W.card + S.card = 12 := by
    have hCut := card_sdiff_add_card_eq_card (insert_subset hu hSH)
    change W.card + (insert u S).card = H.card at hCut
    rw [card_insert_of_notMem huS, hH] at hCut
    omega
  have hWcard : W.card = 9 := by omega
  have hKcard : K.card = 57 := by rw [hKSize, hS3]
  have hKeep (I : Finset (Fin 67)) :
      A.card - (A \ I).card ≤ bareContacts G I u := by
    have hPart := card_sdiff_add_card_inter A I
    have hSub : A ∩ I ⊆ I.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2, hOld x (mem_inter.mp hx).1⟩
    have hCount : (A ∩ I).card ≤ bareContacts G I u := card_le_card hSub
    omega
  have hMeet (I : Finset (Fin 67)) (hIK : I ⊆ K) (hI : G.IsIndepSet I)
      (hI8 : I.card = 8) (hLost : (A \ I).card ≤ 2) (v : Fin 67) (hv : v ∈ W) :
      0 < ordinaryContacts G I v := by
    by_contra! hZero
    have hvI : v ∉ I := fun h => hWOutside v hv (hIK h)
    let P := insert v I
    have hP : G.IsIndepSet P := indep_insert_of_misses hI (fun x hx hvx => by
      have hPos : 0 < ordinaryContacts G I v :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
      omega)
    have hP9 : P.card = 9 := by simp [P, hvI, hI8]
    have hSub : P ∩ H ⊆ insert v S := by
      intro x hx
      obtain ⟨hxP, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxP with rfl | hxI
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hKHigh ▸ mem_inter.mpr ⟨hIK hxI, hxH⟩)
    have hWidth := (card_le_card hSub).trans (card_insert_le v S)
    have huP : u ∉ P := by
      intro h
      rcases mem_insert.mp h with hvu | huI
      · exact huW (hvu ▸ hv)
      · exact huK (hIK huI)
    have hLostP := (card_le_card (show A \ P ⊆ A \ I from fun x hx =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem h)⟩)).trans hLost
    have hRetain := hKeep P
    have hCharge := single_le_sum (s := univ \ P) (f := fun w => bareContacts G P w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huP⟩)
    have hBudget := nine_grade_seven_raw_budget hG hNo14 hAlpha hLowGrade hGrade hP hP9
    omega
  have hNo : ¬ enlargesIn G A K := by
    rintro ⟨J, hJK, hJ, hSize, hLost⟩
    have hJ8 : J.card = 8 := by omega
    have huJ : u ∉ J := fun h => huK (hJK h)
    have hJKeep : 6 ≤ bareContacts G J u := by have := hKeep J; omega
    have hNonlocal := eight_not_ordinary_local_of_five_bare_contacts hG hDegree
      hJ hJ8 huJ (by omega : 5 ≤ bareContacts G J u)
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNonlocal
    have hI9 : I.card = 9 := by rw [hStep.size, hJ8]
    have hChain : EnlargementChain A I 2 :=
      .step (by omega) hLost (.step hStep.size hStep.lost (.refl I))
    obtain ⟨huI, hRetain⟩ := retained_center_contact hOld hI hChain (by omega)
    have hJS : J ∩ H ⊆ S := by rw [← hKHigh]; exact inter_subset_inter hJK (Subset.refl H)
    have hJWidth : (J ∩ H).card ≤ 3 := by
      have := card_le_card hJS
      omega
    have hGrowth := step_high_bound (H := H) hStep
    have hBudgetI := nine_grade_seven_raw_budget hG hNo14 hAlpha hLowGrade hGrade hI hI9
    have hChargeI := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hIWidth : (I ∩ H).card = 5 := by omega
    have hSCard : S.card = 3 := by omega
    have hJHigh : J ∩ H = S := eq_of_subset_of_card_le hJS (by omega)
    have hSJ : S ⊆ J := hJHigh.symm ▸ inter_subset_left
    have hStepChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
    have hHighKeep := enlargement_chain_high_count (H := H) hStepChain
    rw [hIWidth, hJHigh, hSCard] at hHighKeep
    have hSI : S ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have hGrades := thirteen_width_five_grades hG hNo14 hAlpha hLowGrade hGrade
      hI hI9 huI (by omega) (by omega : 5 ≤ bareContacts G I u)
    have hAllGrade (x : Fin 67) (hx : x ∈ I ∩ H) : bareDegree G x = 7 :=
      hGrades.2 x hx
    have hSOrd (v : Fin 67) (hv : v ∈ S) : G.degree v ≤ 12 :=
      nine_degree_le_twelve_of_bare_seven hG hAlpha
        (hAllGrade v (mem_inter.mpr ⟨hSI hv, hSH hv⟩))
    have hRest : (J \ S).card = 5 := by
      have hCut := card_sdiff_add_card_eq_card hSJ
      omega
    have hDegSum : (∑ v ∈ J, G.degree v) ≤ 101 := by
      have hRestSum : (∑ v ∈ J \ S, G.degree v) ≤ 65 := by
        simpa [hRest] using sum_le_sum (s := J \ S) (fun v _ => hDegree v)
      have hSSum : (∑ v ∈ S, G.degree v) ≤ 36 := by
        simpa [hSCard] using sum_le_sum (s := S) hSOrd
      have hCut := sum_sdiff (f := fun v => G.degree v) hSJ
      omega
    have hDom (v : Fin 67) (hv : v ∈ K \ J) : 0 < ordinaryContacts G J v := by
      by_contra! hZero
      obtain ⟨hvK, hvJ⟩ := mem_sdiff.mp hv
      let P := insert v J
      have hP : G.IsIndepSet P := indep_insert_of_misses hJ (fun x hx hvx => by
        have hPos : 0 < ordinaryContacts G J v :=
          card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
        omega)
      have hP9 : P.card = 9 := by simp [P, hvJ, hJ8]
      have hPK : P ⊆ K := insert_subset hvK hJK
      have hPS : P ∩ H ⊆ S := by rw [← hKHigh]; exact inter_subset_inter hPK (Subset.refl H)
      have hWidth := card_le_card hPS
      have hBudget := nine_grade_seven_raw_budget hG hNo14 hAlpha hLowGrade hGrade hP hP9
      omega
    have hLostMore {P : Finset (Fin 67)} {a : Fin 67} (h : J.erase a ⊆ P) :
        (A \ P).card ≤ 2 := by
      have hSub : A \ P ⊆ insert a (A \ J) := by
        intro v hv
        obtain ⟨hvA, hvP⟩ := mem_sdiff.mp hv
        by_cases e : v = a
        · exact mem_insert.mpr (Or.inl e)
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hvA, fun hvJ =>
            hvP (h (mem_erase.mpr ⟨e, hvJ⟩))⟩)
      exact ((card_le_card hSub).trans (card_insert_le a (A \ J))).trans (by omega)
    have hHub : 6 ≤ ordinaryContacts G J u := by
      have hSub : J.filter (Bare G u) ⊆ J.filter (G.Adj u) := fun v hv =>
        mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
      exact hJKeep.trans (card_le_card hSub)
    have hMixed (a : Fin 67) (ha : a ∈ J) (x y : Fin 67)
        (hx : OrdinaryPrivateAt G J a x) (hy : OrdinaryPrivateAt G J a y)
        (hxL : x ∉ H) (hxy : x ≠ y) : G.Adj x y := by
      have hxK : x ∈ K := mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, hxL⟩)
      by_cases hyH : y ∈ H
      · have hyu : y ≠ u := by
          intro e
          subst y
          have hSub : J.filter (G.Adj u) ⊆ {a} := fun v hv => mem_singleton.mpr (by
            by_contra hNe
            exact hy.2.2 v (mem_filter.mp hv).1 hNe (mem_filter.mp hv).2)
          have hCap : ordinaryContacts G J u ≤ 1 := by simpa using card_le_card hSub
          omega
        have hyW : y ∈ W := mem_sdiff.mpr ⟨hyH, fun h =>
          (mem_insert.mp h).elim hyu (fun hyS => hy.1 (hSJ hyS))⟩
        let P := insert x (J.erase a)
        obtain ⟨hP, hPSize⟩ := swap_one hJ ha hx
        have hPK : P ⊆ K := insert_subset hxK ((erase_subset _ _).trans hJK)
        obtain ⟨v, hv⟩ := card_pos.mp (hMeet P hPK hP (hPSize.trans hJ8)
          (hLostMore (subset_insert x (J.erase a))) y hyW)
        obtain ⟨hvP, hyv⟩ := mem_filter.mp hv
        rcases mem_insert.mp hvP with rfl | hvJ
        · exact hyv.symm
        · exact (hy.2.2 v (mem_of_mem_erase hvJ) (ne_of_mem_erase hvJ) hyv).elim
      · by_contra hMiss
        let P := insert x (insert y (J.erase a))
        have hyK : y ∈ K := mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, hyH⟩)
        obtain ⟨hP, hCard⟩ := swap_two hJ ha hx hy hxy hMiss
        have hP9 : P.card = 9 := hCard.trans (by omega)
        have hPK : P ⊆ K := insert_subset hxK (insert_subset hyK ((erase_subset _ _).trans hJK))
        have hPS : P ∩ H ⊆ S := by rw [← hKHigh]; exact inter_subset_inter hPK (Subset.refl H)
        have hWidth := card_le_card hPS
        have hBudget := nine_grade_seven_raw_budget hG hNo14 hAlpha hLowGrade hGrade
          (I := P) hP hP9
        omega
    -- Counting data at `J`.
    have hFiberClique (a : Fin 67) (ha : a ∈ J) :
        G.IsClique (fiber G J (K \ J) a : Set (Fin 67)) := by
      intro x hx y hy hxy
      have hxK : x ∈ K := (mem_sdiff.mp (mem_filter.mp hx).1).1
      have hxOut : x ∉ J := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hyOut : y ∉ J := (mem_sdiff.mp (mem_filter.mp hy).1).2
      have hxLow : x ∉ H := by
        have hxLS : x ∈ lows H ∪ S := by simpa [K] using hxK
        rcases mem_union.mp hxLS with hxL | hxS
        · exact (mem_sdiff.mp hxL).2
        · exact absurd (hSJ hxS) hxOut
      exact hMixed a ha x y (fiber_private hx hxOut) (fiber_private hy hyOut) hxLow hxy
    have hFiberTwo (a : Fin 67) (ha : a ∈ J) :
        (fiber G J (K \ J) a).card ≤ 2 :=
      fiber_card_le_two hG (hFiberClique a ha)
    have hHolderPriv (a : Fin 67) (ha : a ∈ J) {x : Fin 67}
        (hx : x ∈ fiber G J W a) : x ∉ J := by
      have hxW : x ∈ W := (mem_filter.mp hx).1
      exact fun h => hWOutside x hxW (hJK h)
    have hSees (a : Fin 67) (ha : a ∈ J) (x : Fin 67) (hx : x ∈ fiber G J W a)
        (z : Fin 67) (hz : z ∈ fiber G J (K \ J) a) : G.Adj x z :=
      thirteen_holder_sees_private hJ hJ8 ha hJK hx (hHolderPriv a ha hx) hz hLost
        (fun T hTK hT hT8 hL => hMeet T hTK hT hT8 hL x (mem_filter.mp hx).1)
    have hHolderSmall (a : Fin 67) (ha : a ∈ J) (T : Finset (Fin 67))
        (hT : T ⊆ fiber G J W a) (hInd : G.IsIndepSet T) : T.card ≤ 2 := by
      by_contra! hBig3
      obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
      have hRsub := hRT.trans hT
      have hRind : G.IsIndepSet R := hInd.mono (coe_subset.mpr hRT)
      let I10 := J.erase a ∪ R
      have hI10 : G.IsIndepSet I10 := by
        intro x hx y hy hxy hAdj
        rcases mem_union.mp hx with hxJ | hxR <;> rcases mem_union.mp hy with hyJ | hyR
        · exact hJ (mem_of_mem_erase hxJ) (mem_of_mem_erase hyJ) hxy hAdj
        · have hyOut := hHolderPriv a ha (hRsub hyR)
          exact (fiber_private (hRsub hyR) hyOut).2.2 x (mem_of_mem_erase hxJ)
            (ne_of_mem_erase hxJ) hAdj.symm
        · have hxOut := hHolderPriv a ha (hRsub hxR)
          exact (fiber_private (hRsub hxR) hxOut).2.2 y (mem_of_mem_erase hyJ)
            (ne_of_mem_erase hyJ) hAdj
        · exact hRind hxR hyR hxy hAdj
      have hDis : Disjoint (J.erase a) R := disjoint_left.mpr fun x hxJ hxR =>
        (fiber_private (hRsub hxR) (hHolderPriv a ha (hRsub hxR))).1 (mem_of_mem_erase hxJ)
      have hCard : I10.card = 10 := by
        change (J.erase a ∪ R).card = 10
        rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hJ8, hR3]
      have := hI10.card_le_indepNum
      omega
    have hHolderTri (a : Fin 67) (ha : a ∈ J) :
        G.CliqueFreeOn (fiber G J W a : Set (Fin 67)) 3 := by
      intro T hT hTri
      obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := is3Clique_iff.mp hTri
      have hxT : x ∈ T := by rw [hTeq]; simp
      have hyT : y ∈ T := by rw [hTeq]; simp
      have hzT : z ∈ T := by rw [hTeq]; simp
      have hx := hT hxT
      have hy := hT hyT
      have hz := hT hzT
      exact four_clique_absurd (a := a) (b := x) (x := y) (y := z) hG
        (fiber_contact hy).2.symm (fiber_contact hz).2.symm hyz (fiber_contact hx).2 hxy hxz
    have hFiveHolders (a : Fin 67) (ha : a ∈ J)
        (_ : (fiber G J (K \ J) a).card = 0) :
        (fiber G J W a).card ≤ 5 :=
      triangleFree_independentTwo_card_le_five (hHolderTri a ha)
        (fun T hT hInd => hHolderSmall a ha T hT hInd)
    have hTwoHolders (a : Fin 67) (ha : a ∈ J)
        (h1 : (fiber G J (K \ J) a).card = 1) :
        (fiber G J W a).card ≤ 2 := by
      obtain ⟨z, hzEq⟩ := card_eq_one.mp h1
      have hz : z ∈ fiber G J (K \ J) a := by rw [hzEq]; exact mem_singleton_self z
      have hzOut : z ∉ J := (mem_sdiff.mp (mem_filter.mp hz).1).2
      have hzPriv : OrdinaryPrivateAt G J a z := fiber_private hz hzOut
      have hIndep : G.IsIndepSet (fiber G J W a) := by
        intro x hx y hy hxy hxyAdj
        exact four_clique_absurd (a := a) (b := x) (x := y) (y := z) hG
          (fiber_contact hy).2.symm hzPriv.2.1.symm (hSees a ha y hy z hz)
          (fiber_contact hx).2 hxyAdj (hSees a ha x hx z hz)
      exact hHolderSmall a ha _ (fun x hx => hx) hIndep
    have hZeroHolders (a : Fin 67) (ha : a ∈ J)
        (h0 : (fiber G J (K \ J) a).card ≠ 0)
        (h1 : (fiber G J (K \ J) a).card ≠ 1) :
        (fiber G J W a).card = 0 := by
      have hTwo : (fiber G J (K \ J) a).card = 2 := by
        have := hFiberTwo a ha
        omega
      obtain ⟨z1, z2, hz12, hzEq⟩ := card_eq_two.mp hTwo
      have hz1 : z1 ∈ fiber G J (K \ J) a := by rw [hzEq]; simp
      have hz2 : z2 ∈ fiber G J (K \ J) a := by rw [hzEq]; simp
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxz1 := hSees a ha x hx z1 hz1
      have hxz2 := hSees a ha x hx z2 hz2
      have hzz : G.Adj z1 z2 := hFiberClique a ha hz1 hz2 hz12
      exact four_clique_absurd (a := a) (b := x) (x := z1) (y := z2) hG
        (fiber_contact hz1).2.symm (fiber_contact hz2).2.symm hzz
        (fiber_contact hx).2 hxz1 hxz2
    have hSlotCap (a : Fin 67) (ha : a ∈ J) :
        (fiber G J W a).card ≤
          5 * (if (fiber G J (K \ J) a).card = 0 then 1 else 0) +
          2 * (if (fiber G J (K \ J) a).card = 1 then 1 else 0) := by
      by_cases h0 : (fiber G J (K \ J) a).card = 0
      · have h5 := hFiveHolders a ha h0
        simp [h0]
        omega
      · by_cases h1 : (fiber G J (K \ J) a).card = 1
        · have h2 := hTwoHolders a ha h1
          simp [h0, h1]
          omega
        · have hz := hZeroHolders a ha h0 h1
          simp [h0, h1, hz]
    set zc := (J.filter fun a => (fiber G J (K \ J) a).card = 0).card with hzc
    set t1 := (J.filter fun a => (fiber G J (K \ J) a).card = 1).card with ht1
    have hzsum : (∑ a ∈ J, (if (fiber G J (K \ J) a).card = 0 then (1 : ℕ) else 0)) = zc := by
      rw [hzc, ← sum_filter]
      simp
    have ht1sum : (∑ a ∈ J, (if (fiber G J (K \ J) a).card = 1 then (1 : ℕ) else 0)) = t1 := by
      rw [ht1, ← sum_filter]
      simp
    have hQWBound : (oneContact G J W).card ≤ 5 * zc + 2 * t1 := by
      rw [← sum_fiber_sizes G J W]
      calc
        (∑ a ∈ J, (fiber G J W a).card) ≤
            ∑ a ∈ J, (5 * (if (fiber G J (K \ J) a).card = 0 then 1 else 0) +
              2 * (if (fiber G J (K \ J) a).card = 1 then 1 else 0)) :=
          sum_le_sum hSlotCap
        _ = 5 * (∑ a ∈ J, (if (fiber G J (K \ J) a).card = 0 then (1 : ℕ) else 0)) +
            2 * (∑ a ∈ J, (if (fiber G J (K \ J) a).card = 1 then (1 : ℕ) else 0)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ = 5 * zc + 2 * t1 := by rw [hzsum, ht1sum]
    have hSlots : (oneContact G J (K \ J)).card + 2 * zc + t1 ≤ 16 := by
      have hPoint (a : Fin 67) (ha : a ∈ J) :
          (fiber G J (K \ J) a).card +
              2 * (if (fiber G J (K \ J) a).card = 0 then 1 else 0) +
              (if (fiber G J (K \ J) a).card = 1 then 1 else 0) ≤ 2 := by
        have := hFiberTwo a ha
        split_ifs <;> omega
      have hsum := sum_le_sum (s := J) hPoint
      have hEq : (oneContact G J (K \ J)).card + 2 * zc + t1 =
          ∑ a ∈ J, ((fiber G J (K \ J) a).card +
            2 * (if (fiber G J (K \ J) a).card = 0 then 1 else 0) +
            (if (fiber G J (K \ J) a).card = 1 then 1 else 0)) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hzsum, ht1sum,
          sum_fiber_sizes G J (K \ J)]
      rw [hEq]
      simpa [sum_const, smul_eq_mul, hJ8, Nat.mul_comm] using hsum
    have hDWlower : 9 ≤ ∑ w ∈ W, ordinaryContacts G J w := by
      have hEach : ∀ w ∈ W, 1 ≤ ordinaryContacts G J w := fun w hw =>
        hMeet J hJK hJ hJ8 (by omega) w hw
      have := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, hWcard] at this
      omega
    have hSlotsW : 18 ≤ (∑ w ∈ W, ordinaryContacts G J w) + (oneContact G J W).card := by
      have hRows (v : Fin 67) (hv : v ∈ W) :
          2 ≤ ordinaryContacts G J v + (if ordinaryContacts G J v = 1 then 1 else 0) := by
        have := hMeet J hJK hJ hJ8 (by omega) v hv
        split <;> omega
      have hSlots := sum_le_sum (s := W) hRows
      simp only [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, mul_one] at hSlots
      change W.card * 2 ≤ (∑ v ∈ W, ordinaryContacts G J v) + (oneContact G J W).card at hSlots
      rw [hWcard] at hSlots
      exact hSlots
    set e := (∑ w ∈ W, ordinaryContacts G J w) - 9 with he
    have hDWe : 9 + e = ∑ w ∈ W, ordinaryContacts G J w := by
      rw [he]
      exact Nat.add_sub_of_le hDWlower
    have hInc := induced_incidence_bound hJ hJK hDom
    change 2 * (K.card - J.card) ≤
      (∑ v ∈ J, ordinaryContacts G K v) + (oneContact G J (K \ J)).card at hInc
    rw [hKcard, hJ8] at hInc
    have hOrdSplit : (∑ v ∈ J, ordinaryContacts G K v) +
        (ordinaryContacts G J u + ∑ v ∈ W, ordinaryContacts G J v) =
        ∑ v ∈ J, G.degree v := by
      rw [← sum_insert huW, ← sum_ordinary_contacts_comm J (insert u W), ← sum_add_distrib]
      exact sum_congr rfl (fun v _ => by
        rw [hK]; exact ordinary_degree_high_low_partition G (insert u W) v)
    have hQLbound : 12 + e ≤ (oneContact G J (K \ J)).card := by
      omega
    have hSlotsBound : 2 * zc + t1 ≤ 4 - e := by omega
    have hE4 : e ≤ 4 := by omega
    by_cases he0 : e = 0
    · have hSsum9 : (∑ w ∈ W, ordinaryContacts G J w) = 9 := by
        rw [← hDWe, he0]
      have hq : 9 ≤ (oneContact G J W).card := by omega
      have hZpos : ∃ a ∈ J, (fiber G J (K \ J) a).card = 0 ∧
          4 ≤ (fiber G J W a).card := by
        by_contra hno
        have hBound (a : Fin 67) (ha : a ∈ J) :
            (fiber G J W a).card ≤
              3 * (if (fiber G J (K \ J) a).card = 0 then 1 else 0) +
              2 * (if (fiber G J (K \ J) a).card = 1 then 1 else 0) := by
          by_cases h0 : (fiber G J (K \ J) a).card = 0
          · have hle3 : (fiber G J W a).card ≤ 3 := by
              by_contra hbig
              exact hno ⟨a, ha, h0, by omega⟩
            simp [h0]
            omega
          · by_cases h1 : (fiber G J (K \ J) a).card = 1
            · have h2 := hTwoHolders a ha h1
              simp [h0, h1]
              omega
            · have hz := hZeroHolders a ha h0 h1
              simp [h0, h1, hz]
        have hsum := sum_le_sum (s := J) hBound
        rw [sum_fiber_sizes G J W] at hsum
        have hEq : (∑ a ∈ J, (3 * (if (fiber G J (K \ J) a).card = 0 then 1 else 0) +
              2 * (if (fiber G J (K \ J) a).card = 1 then 1 else 0))) =
            3 * zc + 2 * t1 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hzsum, ht1sum]
        rw [hEq] at hsum
        omega
      obtain ⟨a0, ha0J, hf0, hfour⟩ := hZpos
      set M := fiber G J W a0 with hMdef
      have hMsubW : M ⊆ W := by rw [hMdef]; exact filter_subset _ _
      have hMsubH : M ⊆ H := hMsubW.trans sdiff_subset
      have hMnotS : ∀ w ∈ M, w ∉ S := by
        intro w hw hwS
        exact (mem_sdiff.mp (hMsubW hw)).2 (mem_insert_of_mem hwS)
      have hMnotU : ∀ w ∈ M, w ≠ u := by
        intro w hw hwu
        have hmem : w ∈ insert u S := by rw [hwu]; exact mem_insert_self u S
        exact (mem_sdiff.mp (hMsubW hw)).2 hmem
      have hTriangleM : G.CliqueFreeOn (M : Set (Fin 67)) 3 := by
        intro T hT hTri
        obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := is3Clique_iff.mp hTri
        have hxT : x ∈ T := by rw [hTeq]; simp
        have hyT : y ∈ T := by rw [hTeq]; simp
        have hzT : z ∈ T := by rw [hTeq]; simp
        have hx : x ∈ M := hT hxT
        have hy : y ∈ M := hT hyT
        have hz : z ∈ M := hT hzT
        have hxOut : x ∉ J := fun h => hWOutside x (hMsubW hx) (hJK h)
        have hyOut : y ∉ J := fun h => hWOutside y (hMsubW hy) (hJK h)
        have hzOut : z ∉ J := fun h => hWOutside z (hMsubW hz) (hJK h)
        have hxpriv : OrdinaryPrivateAt G J a0 x := fiber_private (hMdef ▸ hx) hxOut
        have hypriv : OrdinaryPrivateAt G J a0 y := fiber_private (hMdef ▸ hy) hyOut
        have hzpriv : OrdinaryPrivateAt G J a0 z := fiber_private (hMdef ▸ hz) hzOut
        exact four_clique_absurd (a := a0) (b := x) (x := y) (y := z) hG
          hypriv.2.1.symm hzpriv.2.1.symm hyz hxpriv.2.1 hxy hxz
      have hMsmall : ∀ T ⊆ M, G.IsIndepSet T → T.card ≤ 2 := by
        intro T hT hInd
        exact hHolderSmall a0 ha0J T (by rw [← hMdef]; exact hT) hInd
      have hPairExists : ∀ w ∈ M, ∃ w' ∈ M, w' ≠ w ∧ ¬ G.Adj w w' := by
        intro w hw
        by_contra hAll
        have hEraseInd : G.IsIndepSet (M.erase w) := by
          intro x hx y hy hxy hxyAdj
          have hxM := mem_of_mem_erase hx
          have hyM := mem_of_mem_erase hy
          have hxne : x ≠ w := (mem_erase.mp hx).1
          have hyne : y ≠ w := (mem_erase.mp hy).1
          have hxw : G.Adj x w := by
            by_contra hmiss
            exact hAll ⟨x, hxM, hxne, fun hwx => hmiss hwx.symm⟩
          have hyw : G.Adj y w := by
            by_contra hmiss
            exact hAll ⟨y, hyM, hyne, fun hwy => hmiss hwy.symm⟩
          have h3 : G.IsNClique 3 ({x, y, w} : Finset (Fin 67)) :=
            is3Clique_iff.mpr ⟨x, y, w, hxyAdj, hxw, hyw, rfl⟩
          exact hTriangleM (by
            intro z hz
            change z ∈ ({x, y, w} : Finset (Fin 67)) at hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hxM
            · exact hyM
            · exact hw) h3
        have := hMsmall (M.erase w) (erase_subset _ _) hEraseInd
        have hcard := card_erase_of_mem hw
        omega
      have hSwapSetup (w w' : Fin 67) (hw : w ∈ M) (hw' : w' ∈ M) (hne : w ≠ w')
          (hmiss : ¬ G.Adj w w') :
          G.IsIndepSet ((insert w (insert w' (J.erase a0))) : Finset (Fin 67)) ∧
            ((insert w (insert w' (J.erase a0))) : Finset (Fin 67)).card = 9 ∧
            (((insert w (insert w' (J.erase a0))) : Finset (Fin 67)) ∩ H).card ≤ 5 ∧
            u ∉ ((insert w (insert w' (J.erase a0))) : Finset (Fin 67)) ∧
            5 ≤ bareContacts G ((insert w (insert w' (J.erase a0))) : Finset (Fin 67)) u := by
        have hwOut : w ∉ J := fun h => hWOutside w (hMsubW hw) (hJK h)
        have hw'Out : w' ∉ J := fun h => hWOutside w' (hMsubW hw') (hJK h)
        have hwp : OrdinaryPrivateAt G J a0 w := fiber_private (hMdef ▸ hw) hwOut
        have hw'p : OrdinaryPrivateAt G J a0 w' := fiber_private (hMdef ▸ hw') hw'Out
        obtain ⟨hInd, hCard⟩ := swap_two hJ ha0J hwp hw'p hne hmiss
        refine ⟨hInd, ?_, ?_, ?_, ?_⟩
        · rw [hCard, hJ8]
        · have hsub : ((insert w (insert w' (J.erase a0))) : Finset (Fin 67)) ∩ H ⊆
              insert w (insert w' S) := by
            intro z hz
            obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
            rcases mem_insert.mp hzI with rfl | hzI
            · exact mem_insert_self _ _
            rcases mem_insert.mp hzI with rfl | hzE
            · exact mem_insert_of_mem (mem_insert_self _ _)
            · have hzJH : z ∈ J ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hzE, hzH⟩
              rw [hJHigh] at hzJH
              exact mem_insert_of_mem (mem_insert_of_mem hzJH)
          have hc : (insert w (insert w' S)).card ≤ 5 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, hSCard]
            · exact hMnotS w' hw'
            · intro h
              rcases mem_insert.mp h with rfl | hS
              · exact hne rfl
              · exact hMnotS w hw hS
          exact (card_le_card hsub).trans hc
        · intro h
          rcases mem_insert.mp h with huw | h
          · exact hMnotU w hw huw.symm
          rcases mem_insert.mp h with huw | hE
          · exact hMnotU w' hw' huw.symm
          · exact huJ (mem_of_mem_erase hE)
        · have hAJ : 6 ≤ (A ∩ J).card := by
            have hPart := card_sdiff_add_card_inter A J
            rw [hA7] at hPart
            omega
          have hsubA : (A ∩ J) \ {a0} ⊆
              ((insert w (insert w' (J.erase a0))) : Finset (Fin 67)).filter (Bare G u) := by
            intro z hz
            obtain ⟨hzAJ, hza0⟩ := mem_sdiff.mp hz
            have hzA := (mem_inter.mp hzAJ).1
            have hzJ := (mem_inter.mp hzAJ).2
            have hza : z ≠ a0 := by simpa using hza0
            exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem
              (mem_erase.mpr ⟨hza, hzJ⟩)), hOld z hzA⟩
          have hcard := card_le_card hsubA
          have hcut : (A ∩ J).card ≤ ((A ∩ J) \ {a0}).card + 1 := by
            have hpart := card_sdiff_add_card_inter (A ∩ J) ({a0} : Finset (Fin 67))
            have hinter : ((A ∩ J) ∩ ({a0} : Finset (Fin 67))).card ≤ 1 := by
              have := card_le_card (inter_subset_right :
                (A ∩ J) ∩ ({a0} : Finset (Fin 67)) ⊆ {a0})
              simpa using this
            omega
          change 5 ≤ ((insert w (insert w' (J.erase a0))).filter (Bare G u)).card
          omega
      have ha0NotS : a0 ∉ S := by
        intro ha0S
        obtain ⟨w, hw⟩ := card_pos.mp (show 0 < M.card by omega)
        obtain ⟨w', hw', hne, hmiss⟩ := hPairExists w hw
        obtain ⟨hInd, hCard9, _, _, hRetainJ'⟩ := hSwapSetup w w' hw hw' hne.symm hmiss
        have hWidth4 : (((insert w (insert w' (J.erase a0))) : Finset (Fin 67)) ∩ H).card ≤ 4 := by
          have hsub : ((insert w (insert w' (J.erase a0))) : Finset (Fin 67)) ∩ H ⊆
              insert w (insert w' (S.erase a0)) := by
            intro z hz
            obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
            rcases mem_insert.mp hzI with rfl | hzI
            · exact mem_insert_self _ _
            rcases mem_insert.mp hzI with rfl | hzE
            · exact mem_insert_of_mem (mem_insert_self _ _)
            · have hzJH : z ∈ J ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hzE, hzH⟩
              rw [hJHigh] at hzJH
              have hza : z ≠ a0 := (mem_erase.mp hzE).1
              exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hza, hzJH⟩))
          have hc : (insert w (insert w' (S.erase a0))).card ≤ 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem ha0S, hSCard]
            · intro h
              exact hMnotS w' hw' (mem_of_mem_erase h)
            · intro h
              rcases mem_insert.mp h with rfl | hS
              · exact hne rfl
              · exact hMnotS w hw (mem_of_mem_erase hS)
          exact (card_le_card hsub).trans hc
        have huJ' : u ∉ ((insert w (insert w' (J.erase a0))) : Finset (Fin 67)) := by
          intro h
          rcases mem_insert.mp h with huw | h
          · exact hMnotU w hw huw.symm
          rcases mem_insert.mp h with huw | hE
          · exact hMnotU w' hw' huw.symm
          · exact huJ (mem_of_mem_erase hE)
        have hChargeJ' := single_le_sum
          (s := univ \ ((insert w (insert w' (J.erase a0))) : Finset (Fin 67)))
          (f := fun z => bareContacts G ((insert w (insert w' (J.erase a0))) : Finset (Fin 67)) z - 2)
          (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huJ'⟩)
        have hRawJ' := nine_grade_seven_raw_budget hG hNo14 hAlpha hLowGrade hGrade
          hInd hCard9
        have hb : 5 ≤ bareContacts G ((insert w (insert w' (J.erase a0))) :
            Finset (Fin 67)) u := hRetainJ'
        have hS3 : 3 ≤ bareContacts G ((insert w (insert w' (J.erase a0))) :
            Finset (Fin 67)) u - 2 := by
          simpa using Nat.sub_le_sub_right hb 2
        have hex3 := hS3.trans hChargeJ'
        have h53 : 52 + 3 ≤ 45 + 2 * (((insert w (insert w' (J.erase a0))) :
            Finset (Fin 67)) ∩ H).card := (Nat.add_le_add_left hex3 52).trans hRawJ'
        have hp4 : (((insert w (insert w' (J.erase a0))) : Finset (Fin 67)) ∩ H).card ≤ 4 :=
          hWidth4
        omega
      have hAllSeven : ∀ w ∈ M, bareDegree G w = 7 := by
        intro w hw
        obtain ⟨w', hw', hne, hmiss⟩ := hPairExists w hw
        obtain ⟨hInd, hCard9, hWidth5, huJ', hRetainJ'⟩ := hSwapSetup w w' hw hw' hne.symm hmiss
        have hGradesJ' := thirteen_width_five_grades hG hNo14 hAlpha hLowGrade hGrade
          hInd hCard9 huJ' hWidth5 hRetainJ'
        exact hGradesJ'.2 w (mem_inter.mpr ⟨mem_insert_self w _, hMsubH hw⟩)
      have hBareThree : ∀ w ∈ M, 3 ≤ bareContacts G H w := by
        intro w hw
        by_contra hlt
        exact thirteen_nine_grade_seven_t_le_two hG hNo14 hH hAlpha hLowGrade hSpokes
          hGrade (hMsubH hw) (hAllSeven w hw) (by omega)
      have hOutside (w : Fin 67) (hw : w ∈ M) (x : Fin 67) (hxH : x ∈ H)
          (hx : Bare G w x) : x ∈ W \ M := by
        have hxW : x ∈ W := by
          refine mem_sdiff.mpr ⟨hxH, ?_⟩
          intro hins
          rcases mem_insert.mp hins with hxu | hxS
          · have hwA : w ∈ A := by
              have hwx : Bare G u w := by
                rw [← hxu]
                exact thirteen_bare_symm hx
              rw [show A = univ.filter (Bare G u) from rfl]
              exact mem_filter.mpr ⟨mem_univ w, hwx⟩
            exact hMnotS w hw (mem_inter.mpr ⟨hwA, hMsubH hw⟩)
          · have hxJ : x ∈ J := hSJ hxS
            have hxpriv : OrdinaryPrivateAt G J a0 w :=
              fiber_private (hMdef ▸ hw) (fun h => hWOutside w (hMsubW hw) (hJK h))
            have hxa0 : x = a0 := by
              by_contra hne
              exact hxpriv.2.2 x hxJ hne hx.1
            exact ha0NotS (hxa0 ▸ hxS)
        refine mem_sdiff.mpr ⟨hxW, ?_⟩
        intro hxM
        have hxa0 : G.Adj x a0 := (fiber_contact (hMdef ▸ hxM)).2
        have hwa0 : G.Adj w a0 := (fiber_contact (hMdef ▸ hw)).2
        exact hx.2 ⟨a0, hwa0.symm, hxa0.symm⟩
      have hLower3 : 3 * M.card ≤ ∑ w ∈ M, bareContacts G (W \ M) w := by
        have hEach : ∀ w ∈ M, 3 ≤ bareContacts G (W \ M) w := by
          intro w hw
          have hsub : H.filter (Bare G w) ⊆ (W \ M).filter (Bare G w) := by
            intro x hx
            exact mem_filter.mpr ⟨hOutside w hw x (mem_filter.mp hx).1 (mem_filter.mp hx).2,
              (mem_filter.mp hx).2⟩
          exact (hBareThree w hw).trans (card_le_card hsub)
        have hsum := sum_le_sum hEach
        rw [sum_const, smul_eq_mul] at hsum
        simpa [Nat.mul_comm] using hsum
      have hComm : (∑ w ∈ M, bareContacts G (W \ M) w) =
          ∑ v ∈ W \ M, bareContacts G M v :=
        (sum_bareContacts_comm (W \ M) M).symm
      have hUpper3 : (∑ v ∈ W \ M, bareContacts G M v) ≤ 2 * (W \ M).card := by
        have hEach : ∀ v ∈ W \ M, bareContacts G M v ≤ 2 := by
          intro v _
          have hInd : G.IsIndepSet (M.filter (Bare G v)) := bareNeighbors_independent G M v
          exact hMsmall _ (filter_subset _ _) hInd
        have hsum := sum_le_sum hEach
        rw [sum_const, smul_eq_mul] at hsum
        simpa [Nat.mul_comm] using hsum
      have hcardDiff : (W \ M).card = 9 - M.card := by
        have hpart := card_sdiff_add_card_inter W M
        have hEq : W ∩ M = M := inter_eq_right.mpr hMsubW
        rw [hEq, hWcard] at hpart
        omega
      have hFinal : 3 * M.card ≤ 2 * (9 - M.card) := by
        have h1 : 3 * M.card ≤ ∑ v ∈ W \ M, bareContacts G M v :=
          hLower3.trans_eq hComm
        rw [hcardDiff] at hUpper3
        exact h1.trans hUpper3
      omega
    · have he1 : 1 ≤ e := by omega
      omega
  obtain ⟨hDomA, hFibA⟩ := induced_local_of_no_enlargement hA hAK hNo
  let P := oneContact G A (K \ A)
  have hPriv : P.card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hA7] using sum_le_sum (s := A) (fun a ha => fiber_card_le_two hG (hFibA a ha))
  have hEach (v : Fin 67) (hv : v ∈ A) : ordinaryContacts G K v ≤ 12 := by
    have hOut : 0 < ordinaryContacts G (univ \ K) v :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, huK⟩, (hOld v hv).1.symm⟩⟩
    have hSplit := ordinary_degree_high_low_partition G K v
    change ordinaryContacts G (univ \ K) v + ordinaryContacts G K v = G.degree v at hSplit
    have := hDegree v
    omega
  have hTotal : (∑ v ∈ A, ordinaryContacts G K v) ≤ 84 := by
    simpa [hA7] using sum_le_sum (s := A) hEach
  have hInc := induced_incidence_bound hA hAK hDomA
  change 2 * (K.card - A.card) ≤ (∑ v ∈ A, ordinaryContacts G K v) + P.card at hInc
  rw [hKcard] at hInc
  omega

#print axioms thirteen_nine_grade_seven_spokes_le_three

end Erdos151.Order67.ElevenHighThirteen
