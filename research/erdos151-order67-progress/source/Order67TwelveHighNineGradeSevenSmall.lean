import Order67ManyHighNineOrdinary
import Order67ElevenHighTenSevenNeighbor
import Order67TenHighNineLedger

/-! A grade-seven high has at least four bare high neighbors when there are twelve highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem nine_grade_seven_raw_budget
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 9)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
    52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + 2 * (I ∩ H).card := by
  have hFloor := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  change 52 ≤ effective G I at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap hLowGrade (I := I)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem eight_not_ordinary_local_of_five_bare_contacts
    (hG : G.CliqueFree 4) (hDegree : ∀ v, G.degree v ≤ 13)
    {J : Finset (Fin 67)} {u : Fin 67} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (huJ : u ∉ J) (hRetain : 5 ≤ bareContacts G J u) : ¬ OrdinaryLocal G J := by
  intro hLocal
  have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) hG hJ hLocal
    (empty_subset _) (by simp) (fun v _ => hDegree v)
  have hCharge := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huJ⟩)
  omega

open Classical in
private theorem twelve_nine_near_grade_seven_fiber_budget
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 9)
    {J W : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (hW : W ⊆ H \ J)
    (hMixed : ∀ a ∈ J, ∀ x y, OrdinaryPrivateAt G J a x → OrdinaryPrivateAt G J a y →
      x ∉ H → x ≠ y → G.Adj x y) :
    5 * (oneContact G J ((univ \ J) \ H)).card + 2 * (oneContact G J W).card ≤ 80 := by
  have hNoTriple (a : Fin 67) (ha : a ∈ J) (T : Finset (Fin 67)) (hT3 : T.card = 3)
      (hPriv : ∀ x ∈ T, OrdinaryPrivateAt G J a x) : ¬ G.IsIndepSet T := by
    intro hT
    let I := J.erase a ∪ T
    have hI : G.IsIndepSet I := by
      intro x hx y hy hxy hAdj
      rcases mem_union.mp hx with hxJ | hxT <;> rcases mem_union.mp hy with hyJ | hyT
      · exact hJ (mem_of_mem_erase hxJ) (mem_of_mem_erase hyJ) hxy hAdj
      · exact (hPriv y hyT).2.2 x (mem_of_mem_erase hxJ) (ne_of_mem_erase hxJ) hAdj.symm
      · exact (hPriv x hxT).2.2 y (mem_of_mem_erase hyJ) (ne_of_mem_erase hyJ) hAdj
      · exact hT hxT hyT hxy hAdj
    have hDis : Disjoint (J.erase a) T := disjoint_left.mpr fun x hxJ hxT =>
      (hPriv x hxT).1 (mem_of_mem_erase hxJ)
    have hI10 : I.card = 10 := by
      change (J.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hJ8, hT3]
    have hCap := hI.card_le_indepNum
    omega
  let L := (univ \ J) \ H
  let R := (univ \ J) ∩ H
  have hWeight (a : Fin 67) (ha : a ∈ J) :
      5 * ((fiber G J L a).card + (fiber G J R a).card) ≤ 10 + 3 * (fiber G J R a).card :=
    ordinary_private_fiber_weight_bound hG hMixed hNoTriple ha
  have hSum := sum_le_sum (s := J) hWeight
  simp only [mul_add, sum_add_distrib, ← mul_sum, sum_fiber_sizes, sum_const, smul_eq_mul, hJ8] at hSum
  have hMonotone : (oneContact G J W).card ≤ (oneContact G J R).card := by
    apply card_le_card
    apply filter_subset_filter
    intro v hv
    obtain ⟨hvH, hvJ⟩ := mem_sdiff.mp (hW hv)
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvJ⟩, hvH⟩
  change 5 * (oneContact G J L).card + 2 * (oneContact G J W).card ≤ 80
  omega

open Classical in
theorem twelve_nine_grade_seven_spokes_le_three
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 12)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7) : spokes G H u ≤ 3 := by
  by_contra! hBig
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  let S := A ∩ H
  let K := lows H ∪ S
  let W := H \ insert u S
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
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
  have hSpoke := hSpokes u hu
  have hS1 : 1 ≤ S.card := by omega
  have hS3 : S.card ≤ 3 := by omega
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
  have hLSize : (lows H).card = 55 := by simp [lows, card_sdiff, hH]
  have hKSize : K.card = 55 + S.card := by
    rw [← hLSize]
    exact card_union_of_disjoint (disjoint_left.mpr fun x hxL hxS =>
      (mem_sdiff.mp hxL).2 (hSH hxS))
  have hWSize : W.card + S.card = 11 := by
    have hCut := card_sdiff_add_card_eq_card (insert_subset hu hSH)
    change W.card + (insert u S).card = H.card at hCut
    rw [card_insert_of_notMem huS, hH] at hCut
    omega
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
    have huP : u ∉ P := fun h => (mem_insert.mp h).elim
      (fun e => huW (e.symm ▸ hv)) (fun huI => huK (hIK huI))
    have hLostP := (card_le_card (show A \ P ⊆ A \ I from fun x hx =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem h)⟩)).trans hLost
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
    have hChain : EnlargementChain A I 2 := .step hSize hLost (.step hStep.size hStep.lost (.refl I))
    obtain ⟨huI, hRetain⟩ := retained_center_contact hOld hI hChain (by omega)
    have hJS : J ∩ H ⊆ S := by rw [← hKHigh]; exact inter_subset_inter hJK (Subset.refl H)
    have hJWidth := card_le_card hJS
    have hGrowth := step_high_bound (H := H) hStep
    have hCharge := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hBudget := nine_grade_seven_raw_budget hG hNo14 hAlpha hLowGrade hGrade hI hI9
    have hIWidth : (I ∩ H).card = 5 := by omega
    have hSCard : S.card = 3 := by omega
    have hJHigh : J ∩ H = S := eq_of_subset_of_card_le hJS (by omega)
    have hSJ : S ⊆ J := hJHigh.symm ▸ inter_subset_left
    have hStepChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
    have hHighKeep := enlargement_chain_high_count (H := H) hStepChain
    rw [hIWidth, hJHigh, hSCard] at hHighKeep
    have hSI : S ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have hAllGrade (x : Fin 67) (hx : x ∈ I ∩ H) : bareDegree G x = 7 := by
      by_contra hNot
      have hxLt : bareDegree G x < 7 := by
        have := hGrade x (mem_inter.mp hx).2
        omega
      have hStrict := sum_lt_sum (s := I ∩ H) (fun v hv => hGrade v (mem_inter.mp hv).2)
        ⟨x, hx, hxLt⟩
      have hHighRaw : (∑ v ∈ I ∩ H, bareDegree G v) < 35 := by simpa [hIWidth] using hStrict
      have hPart := card_sdiff_add_card_inter I H
      have hLowCard : (I \ H).card = 4 := by omega
      have hLowRaw : (∑ v ∈ I \ H, bareDegree G v) ≤ 20 := by
        simpa [hLowCard] using sum_le_sum (s := I \ H)
          (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
      have hCut := sum_sdiff (f := bareDegree G) (inter_subset_left : I ∩ H ⊆ I)
      rw [sdiff_inter_self_left] at hCut
      have hRaw := bareDegree_sum_eq_effective_add_excess hI
      change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
      have hFloor := effective_floor_at_local_nine hG hNo14 hI
        (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
      change 52 ≤ effective G I at hFloor
      omega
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
        have hPos : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
        omega)
      have hP9 : P.card = 9 := by simp [P, hvJ, hJ8]
      have hPK : P ⊆ K := insert_subset hvK hJK
      have hPS : P ∩ H ⊆ S := by rw [← hKHigh]; exact inter_subset_inter hPK (Subset.refl H)
      have := card_le_card hPS
      have := nine_grade_seven_raw_budget hG hNo14 hAlpha hLowGrade hGrade hP hP9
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
        have := card_le_card hPS
        have := nine_grade_seven_raw_budget hG hNo14 hAlpha hLowGrade hGrade (I := P) hP hP9
        omega
    have hWJ : W ⊆ H \ J := fun v hv =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => hWOutside v hv (hJK h)⟩
    have hFiber := twelve_nine_near_grade_seven_fiber_budget hG hAlpha hJ hJ8 hWJ hMixed
    have hLowOutside : K \ J = (univ \ J) \ H := by
      ext v
      simp only [K, lows, mem_sdiff, mem_union, mem_univ, true_and]
      exact ⟨fun ⟨hv, hvJ⟩ => ⟨hvJ, hv.resolve_right (fun hvS => hvJ (hSJ hvS))⟩,
        fun ⟨hvJ, hvH⟩ => ⟨Or.inl hvH, hvJ⟩⟩
    rw [← hLowOutside] at hFiber
    have hInc := induced_incidence_bound hJ hJK hDom
    have hOrdSplit : (∑ v ∈ J, ordinaryContacts G K v) +
        (ordinaryContacts G J u + ∑ v ∈ W, ordinaryContacts G J v) =
        ∑ v ∈ J, G.degree v := by
      rw [← sum_insert huW, ← sum_ordinary_contacts_comm J (insert u W), ← sum_add_distrib]
      exact sum_congr rfl (fun v _ => by rw [hK]; exact ordinary_degree_high_low_partition G (insert u W) v)
    have hHit (v : Fin 67) (hv : v ∈ W) : 1 ≤ ordinaryContacts G J v :=
      hMeet J hJK hJ hJ8 (by omega) v hv
    have hWMin : W.card ≤ ∑ v ∈ W, ordinaryContacts G J v := by
      simpa using sum_le_sum (s := W) hHit
    have hRows (v : Fin 67) (hv : v ∈ W) :
        2 ≤ ordinaryContacts G J v + if ordinaryContacts G J v = 1 then 1 else 0 := by
      have := hHit v hv
      split <;> omega
    have hSlots := sum_le_sum (s := W) hRows
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, mul_one] at hSlots
    change W.card * 2 ≤ (∑ v ∈ W, ordinaryContacts G J v) + (oneContact G J W).card at hSlots
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hA hAK hNo
  have hInc := induced_incidence_bound hA hAK hDom
  have hPriv : (oneContact G A (K \ A)).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hA7] using
      (sum_le_sum (s := A) fun a ha => fiber_card_le_two hG (hFib a ha))
  have hEach (v : Fin 67) (hv : v ∈ A) : ordinaryContacts G K v ≤ 12 := by
    have hOut : 0 < ordinaryContacts G (insert u W) v :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_insert_self _ _, (hOld v hv).1.symm⟩⟩
    have hSplit := ordinary_degree_high_low_partition G (insert u W) v
    rw [← hK] at hSplit
    change ordinaryContacts G K v + ordinaryContacts G (insert u W) v = G.degree v at hSplit
    have := hDegree v
    omega
  have hTotal : (∑ v ∈ A, ordinaryContacts G K v) ≤ 84 := by
    simpa [hA7] using (sum_le_sum (s := A) hEach)
  have hSCard : S.card = 1 := by omega
  have hMiss (v : Fin 67) (hv : v ∈ W) (x : Fin 67) (hx : x ∈ A) : ¬ G.Adj v x := by
    intro hvx
    have hOut : insert v ({u} : Finset (Fin 67)) ⊆ (insert u W).filter (G.Adj x) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_filter.mpr ⟨mem_insert_of_mem hv, hvx.symm⟩
      · rw [mem_singleton.mp hy]
        exact mem_filter.mpr ⟨mem_insert_self _ _, (hOld x hx).1.symm⟩
    have hvu : v ≠ u := fun e => huW (e ▸ hv)
    have hTwo : 2 ≤ ordinaryContacts G (insert u W) x := by simpa [hvu] using card_le_card hOut
    have hSplit := ordinary_degree_high_low_partition G (insert u W) x
    rw [← hK] at hSplit
    change ordinaryContacts G K x + ordinaryContacts G (insert u W) x = G.degree x at hSplit
    have := hDegree x
    have hStrict : ordinaryContacts G K x < 12 := by omega
    have hBelow : (∑ v ∈ A, ordinaryContacts G K v) < 84 := by
      simpa [hA7] using sum_lt_sum (s := A) hEach ⟨x, hx, hStrict⟩
    omega
  obtain ⟨x, hx, y, hy, hxy, hNotAdj⟩ :
      ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! hAll
    obtain ⟨Q, hQW, hQ4⟩ := exists_subset_card_eq (show 4 ≤ W.card by omega)
    exact hG Q ⟨fun a ha b hb hne => hAll a (hQW ha) b (hQW hb) hne, hQ4⟩
  let I := insert x (insert y A)
  have hI : G.IsIndepSet I := indep_insert_of_misses
    (indep_insert_of_misses hA (hMiss y hy)) (fun v hv => by
      rcases mem_insert.mp hv with rfl | hv
      · exact hNotAdj
      · exact hMiss x hx v hv)
  have hxA : x ∉ A := fun h => hWOutside x hx (hAK h)
  have hyA : y ∉ A := fun h => hWOutside y hy (hAK h)
  have hI9 : I.card = 9 := by simp [I, hxy, hxA, hyA, hA7]
  have hSub : I ∩ H ⊆ insert x (insert y S) := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvI with rfl | hvI
    · exact mem_insert_self _ _
    · rcases mem_insert.mp hvI with rfl | hvA
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hvA, hvH⟩))
  have hWidth := card_le_card hSub
  have hxInsert := card_insert_le x (insert y S)
  have hyInsert := card_insert_le y S
  have hBudget := nine_grade_seven_raw_budget hG hNo14 hAlpha hLowGrade hGrade hI hI9
  omega

#print axioms twelve_nine_grade_seven_spokes_le_three

end Erdos151.Order67.ElevenHighThirteen
