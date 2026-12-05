import Order67TenHighGradeSeven
import Order67TenHighGradeSevenCenters

/-! Exclude grade-seven highs with at most three bare high neighbors. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem nine_small_width_four_impossible_with_marked_excess
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 4) {u : Fin 67} (huI : u ∉ I)
    (hKeep : 5 ≤ bareContacts G I u) : False := by
  have hFloor := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap hLowGrade (I := I)
    (fun x hx => hGrade x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter I H
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  omega

open Classical in
private theorem nine_grade_seven_small_spokes_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card ≤ 11) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hDegree : ∀ v, G.degree v ≤ 13)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7)
    (hMin : 57 ≤ (lows H).card + bareContacts G H u)
    (hu3 : bareContacts G H u ≤ 3)
    (hSmall : bareContacts G H u ≤ 2 ∨
      ∀ v ∈ H, bareDegree G v = 7 → 3 ≤ bareContacts G H v) : False := by
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  let S := A ∩ H
  let K := lows H ∪ S
  let W := H \ insert u S
  have hA7 : A.card = 7 := hu7
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have huA : u ∉ A := fun h => G.irrefl (mem_filter.mp h).2.1
  have hSH : S ⊆ H := inter_subset_right
  have huS : u ∉ S := fun h => huA (mem_inter.mp h).1
  have hWidth : S.card = bareContacts G H u := by
    change (A ∩ H).card = (H.filter (Bare G u)).card
    apply congrArg Finset.card
    ext x
    simp [A, and_comm]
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
  have hWOutside (v : Fin 67) (hv : v ∈ W) : v ∉ K := by
    intro hvK
    rw [hK] at hvK
    exact (mem_sdiff.mp hvK).2 (mem_insert_of_mem hv)
  have hMax (I : Finset (Fin 67)) (hIK : I ⊆ K) (hI : G.IsIndepSet I) :
      I.card ≤ 8 := by
    have hNum := hI.card_le_indepNum
    by_contra! hLarge
    have hI9 : I.card = 9 := by omega
    have hW := card_le_card (show I ∩ H ⊆ K ∩ H from inter_subset_inter hIK (Subset.refl H))
    rw [hKHigh, hWidth] at hW
    have hFloor := effective_floor_at_local_nine hG hNo14 hI
      (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hCap := independent_bare_sum_high_low_cap hLowGrade (I := I)
      (fun v hv => hGrade v (mem_inter.mp hv).2)
    have hPart := card_sdiff_add_card_inter I H
    omega
  have hJExists : enlargesIn G A K := by
    by_contra hNo
    obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hA hAK hNo
    have hInc := induced_incidence_bound hA hAK hDom
    have hPriv : (oneContact G A (K \ A)).card ≤ 14 := by
      rw [← sum_fiber_sizes]
      simpa [hA7] using
        (sum_le_sum (s := A) fun a ha => fiber_card_le_two hG (hFib a ha))
    have hDisj : Disjoint (lows H) S := disjoint_left.mpr
      (fun v hvL hvS => (mem_sdiff.mp hvL).2 (hSH hvS))
    have hKSize : K.card = (lows H).card + S.card := card_union_of_disjoint hDisj
    have hTerm (v : Fin 67) (hv : v ∈ A) : ordinaryContacts G K v ≤ 12 := by
      have hvu := (mem_filter.mp hv).2.1.symm
      have hOut : 0 < ordinaryContacts G (insert u W) v :=
        card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_insert_self _ _, hvu⟩⟩
      have hSplit := ordinary_degree_high_low_partition G (insert u W) v
      rw [← hK] at hSplit
      change ordinaryContacts G K v + ordinaryContacts G (insert u W) v = G.degree v at hSplit
      have hMaxDegree := hDegree v
      omega
    have hTotal : (∑ v ∈ A, ordinaryContacts G K v) ≤ 84 := by
      simpa [hA7] using (sum_le_sum hTerm)
    omega
  obtain ⟨J, hJK, hJ, hSize, hLost⟩ := hJExists
  have hJ8 : J.card = 8 := by omega
  have hKeep {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hLost : (A \ I).card ≤ 2) :
      u ∉ I ∧ 5 ≤ bareContacts G I u := by
    have hPart := card_sdiff_add_card_inter A I
    have hSub : A ∩ I ⊆ I.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hCount := card_le_card hSub
    change (A ∩ I).card ≤ bareContacts G I u at hCount
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A ∩ I).card by omega)
    have hEdge := (mem_filter.mp (mem_inter.mp hx).1).2.1
    exact ⟨fun h => hI h (mem_inter.mp hx).2 hEdge.ne hEdge, by omega⟩
  have hMeet (I : Finset (Fin 67)) (hIK : I ⊆ K) (hI : G.IsIndepSet I)
      (hI8 : I.card = 8) (hLostI : (A \ I).card ≤ 2) (v : Fin 67) (hv : v ∈ W) :
      0 < ordinaryContacts G I v := by
    by_contra! hZero
    have hvI : v ∉ I := fun h => hWOutside v hv (hIK h)
    have hMiss (x : Fin 67) (hx : x ∈ I) : ¬ G.Adj v x := by
      intro hAdj
      have hPos : 0 < ordinaryContacts G I v :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hAdj⟩⟩
      omega
    let P := insert v I
    have hP := indep_insert_of_misses hI hMiss
    have hP9 : P.card = 9 := by simp [P, hvI, hI8]
    have hSub : P ∩ H ⊆ insert v S := by
      intro x hx
      obtain ⟨hxP, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxP with rfl | hxI
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hKHigh ▸ mem_inter.mpr ⟨hIK hxI, hxH⟩)
    have hCount := (card_le_card hSub).trans (card_insert_le v S)
    change (P ∩ H).card ≤ S.card + 1 at hCount
    have hLostP : (A \ P).card ≤ 2 :=
      (card_le_card (show A \ P ⊆ A \ I from fun x hx =>
        mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem h)⟩)).trans hLostI
    obtain ⟨huP, hRetain⟩ := hKeep hP hLostP
    exact nine_small_width_four_impossible_with_marked_excess hG hNo14 hLowGrade
      hAlpha hGrade (I := P) hP hP9
      (by omega) huP hRetain
  have hSwapLost {I : Finset (Fin 67)} {a : Fin 67} (h : J.erase a ⊆ I) :
      (A \ I).card ≤ 2 := by
    have hSub : A \ I ⊆ insert a (A \ J) := by
      intro v hv
      obtain ⟨hvA, hvI⟩ := mem_sdiff.mp hv
      by_cases hva : v = a
      · exact mem_insert.mpr (Or.inl hva)
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hvA, fun hvJ =>
          hvI (h (mem_erase.mpr ⟨hva, hvJ⟩))⟩)
    exact ((card_le_card hSub).trans (card_insert_le a (A \ J))).trans (by omega)
  have hHighFib (a : Fin 67) (ha : a ∈ J) :
      G.IsClique (fiber G J W a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNot
    have hxW := (mem_filter.mp hx).1
    have hyW := (mem_filter.mp hy).1
    have hxOut : x ∉ J := fun h => hWOutside x hxW (hJK h)
    have hyOut : y ∉ J := fun h => hWOutside y hyW (hJK h)
    let P := insert x (insert y (J.erase a))
    obtain ⟨hP, hCard⟩ := swap_two hJ ha (fiber_private hx hxOut)
      (fiber_private hy hyOut) hxy hNot
    have hP9 : P.card = 9 := by rw [hCard, hJ8]
    have hSub : P ∩ H ⊆ insert x (insert y S) := by
      intro v hv
      obtain ⟨hvP, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvP with rfl | hvP
      · exact mem_insert_self _ _
      · rcases mem_insert.mp hvP with rfl | hvP
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_of_mem (mem_insert_of_mem
            (hKHigh ▸ mem_inter.mpr ⟨hJK (mem_of_mem_erase hvP), hvH⟩))
    have hWidthP := (card_le_card hSub).trans
      ((card_insert_le x (insert y S)).trans (Nat.add_le_add_right (card_insert_le y S) _))
    change (P ∩ H).card ≤ S.card + 1 + 1 at hWidthP
    obtain ⟨huP, hRetain⟩ := hKeep hP
      (hSwapLost (fun v hv => mem_insert_of_mem (mem_insert_of_mem hv)))
    rcases hSmall with hTwo | hPeers
    · exact nine_small_width_four_impossible_with_marked_excess hG hNo14 hLowGrade
        hAlpha hGrade (I := P) hP hP9
        (by omega) huP hRetain
    · exact nine_width_five_impossible_near_three_high_spokes_of_at_most_eleven
        hG hNo14 hH hLowGrade hAlpha hGrade hPeers (I := P) hP hP9 (by omega)
        hu huP hu3 hRetain
  have hCross (a : Fin 67) (ha : a ∈ J) (x : Fin 67) (hx : x ∈ fiber G J (K \ J) a)
      (y : Fin 67) (hy : y ∈ fiber G J W a) : G.Adj x y := by
    let P := insert x (J.erase a)
    obtain ⟨hxK, hxJ⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    have hyW := (mem_filter.mp hy).1
    have hyOut : y ∉ J := fun h => hWOutside y hyW (hJK h)
    obtain ⟨hP, hPSize⟩ := swap_one hJ ha (fiber_private hx hxJ)
    have hPK : P ⊆ K := insert_subset hxK ((erase_subset _ _).trans hJK)
    obtain ⟨v, hv⟩ := card_pos.mp (hMeet P hPK hP (hPSize.trans hJ8)
      (hSwapLost (subset_insert x (J.erase a))) y hyW)
    obtain ⟨hvP, hyv⟩ := mem_filter.mp hv
    rcases mem_insert.mp hvP with rfl | hvJ
    · exact hyv.symm
    · exact ((fiber_private hy hyOut).2.2 v (mem_of_mem_erase hvJ)
        (ne_of_mem_erase hvJ) hyv).elim
  have hContact : 6 ≤ ordinaryContacts G J u := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (G.Adj u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2.1⟩
    have hCount := card_le_card hSub
    change (A ∩ J).card ≤ ordinaryContacts G J u at hCount
    omega
  exact induced_eight_five_center_contacts_impossible_of_complete_slots hG
    (fun v _ => hDegree v) hJ hJK hJ8 hMax huW hK (by omega : 5 ≤ ordinaryContacts G J u)
    (hMeet J hJK hJ hJ8 (by omega))
    hHighFib hCross

open Classical in
theorem nine_grade_seven_spokes_le_three_of_at_most_eleven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card ≤ 11) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hDegree : ∀ v, G.degree v ≤ 13)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hMin : ∀ v ∈ H, bareDegree G v = 7 → 57 ≤ (lows H).card + bareContacts G H v)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7) : spokes G H u ≤ 3 := by
  have hPeers (v : Fin 67) (hv : v ∈ H) (hv7 : bareDegree G v = 7) :
      3 ≤ bareContacts G H v := by
    by_contra! hSmall
    exact nine_grade_seven_small_spokes_impossible hG hNo14 hH hLowGrade hDegree
      hAlpha hGrade hv hv7 (hMin v hv hv7) (by omega) (Or.inl (by omega))
  have hFour : 4 ≤ bareContacts G H u := by
    by_contra! hSmall
    exact nine_grade_seven_small_spokes_impossible hG hNo14 hH hLowGrade hDegree
      hAlpha hGrade hu hu7 (hMin u hu hu7) (by omega) (Or.inr hPeers)
  have hSplit := bare_grade_spoke_partition (G := G) (H := H) u
  omega

open Classical in
theorem Context.nine_grade_seven_spokes_le_three (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7) : spokes G H u ≤ 3 :=
  nine_grade_seven_spokes_le_three_of_at_most_eleven c.fourFree c.no14
    (by rw [c.ten]; decide) c.lowGrade c.degree hAlpha hGrade
    (fun _ _ _ => by rw [c.low_size]; omega) hu hu7

open Classical in
theorem Context.nine_bare_grade_le_six_of_bare_grade_le_seven (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 6) {u : Fin 67} (hu : u ∈ H) :
    bareDegree G u ≤ 6 :=
  c.nine_bare_grade_le_six_of_three_spoke_grade_seven hAlpha hGrade hSpoke
    (fun _v hv hv7 => c.nine_grade_seven_spokes_le_three hAlpha hGrade hv hv7) hu

#print axioms nine_grade_seven_spokes_le_three_of_at_most_eleven
#print axioms Context.nine_bare_grade_le_six_of_bare_grade_le_seven

end

end Erdos151.Order67.TenHighThirteen
