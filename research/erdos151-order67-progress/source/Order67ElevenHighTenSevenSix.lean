import Order67ElevenHighTenRetainedDegree

/-! The last six-spoke grade reduction at independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.ten_maximum_retained_low_le_two_of_grade_eight_no_six_spokes
    (c : Context G H) (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hNoEightSix : ∀ v ∈ H, bareDegree G v = 8 → spokes G H v ≠ 6)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hu : u ∈ H \ I) : bareContacts G (I \ H) u ≤ 2 := by
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
  have hMark := c.ten_six_spoke_marked_budget hSpokes hI hI10 hu
  have hSum (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v + spokes G H v ≤ 13 := by
    have hvH := (mem_inter.mp hv).2
    have hB := hGrade v hvH
    have hC := hSpokes v hvH
    by_cases hEight : bareDegree G v = 8
    · have hNoSix := hNoEightSix v hvH hEight
      omega
    · omega
  have hBoth := c.raw_add_spoke_budget (s := 13) hI hu hSum
  have hRetain : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
private theorem Context.ten_six_spoke_has_no_bare_high_neighbor_of_grade_eight_no_six_spokes
    (c : Context G H) (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hNoEightSix : ∀ v ∈ H, bareDegree G v = 8 → spokes G H v ≠ 6)
    {u a : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) (ha : a ∈ H)
    (hua : Bare G u a) : False := by
  let C := (lows H).filter (Bare G u)
  let A := insert a C
  let K := insert a (lows H)
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCA : C ⊆ A := subset_insert _ _
  have hC6 : C.card = 6 := hu6
  have haL : a ∉ lows H := fun h => (mem_sdiff.mp h).2 ha
  have haC : a ∉ C := fun h => haL (hCL h)
  have hA7 : A.card = 7 := by
    change (insert a C).card = 7
    rw [card_insert_of_notMem haC, hC6]
  have hK57 : K.card = 57 := by
    change (insert a (lows H)).card = 57
    rw [card_insert_of_notMem haL, c.low_size]
  have huK : u ∉ K := fun h =>
    (mem_insert.mp h).elim hua.1.ne (fun hL => (mem_sdiff.mp hL).2 hu)
  have hBare (v : Fin 67) (hv : v ∈ A) : Bare G u v := by
    rcases mem_insert.mp hv with rfl | hvC
    · exact hua
    · exact (mem_filter.mp hvC).2
  have hA : G.IsIndepSet A := (bareNeighbors_independent G univ u).mono (coe_subset.mpr fun v hv =>
    mem_filter.mpr ⟨mem_univ v, hBare v hv⟩)
  have hAK : A ⊆ K := insert_subset (mem_insert_self _ _) (hCL.trans (subset_insert _ _))
  have hNo : ¬ enlargesIn G A K := by
    rintro ⟨J, hJK, hJ, hJSize, hJLost⟩
    have hJ8 : J.card = 8 := by omega
    have hJWidth : (J ∩ H).card ≤ 1 := by
      have hSub : J ∩ H ⊆ {a} := by
        intro v hv
        obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
        rcases mem_insert.mp (hJK hvJ) with rfl | hvL
        · exact mem_singleton_self _
        · exact ((mem_sdiff.mp hvL).2 hvH).elim
      simpa using card_le_card hSub
    obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hJ
    have hSize := (enlargement_chain_bounds hChain).1
    have hMax := hI.card_le_indepNum
    have hWidth := enlargement_chain_high_count (H := H) hChain
    have hAll : EnlargementChain A I (m + 1) := .step hJSize hJLost hChain
    have hWholeLost := (enlargement_chain_bounds hAll).2.1
    obtain ⟨huI, hFull⟩ := retained_center_contact hBare hI hAll (by omega)
    have hOccupied := mem_sdiff.mpr ⟨mem_univ u, huI⟩
    have hExcess := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) hOccupied
    have hRows : I.card = 8 ∨ I.card = 9 ∨ I.card = 10 := by omega
    rcases hRows with hRow | hRow | hRow
    · have hBudget := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree
        hI hLocal (empty_subset _) (by simp) (fun v _ => c.degree v)
      omega
    · have hFloor : 52 ≤ effective G I :=
        effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hRow
      have hRaw := bareDegree_sum_eq_effective_add_excess hI
      change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
      have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I)
        (r := 8) (fun v hv => hGrade v (mem_inter.mp hv).2)
      have hPart := card_sdiff_add_card_inter I H
      omega
    · have hSubset : C \ I ⊆ A \ I := fun v hv =>
        mem_sdiff.mpr ⟨hCA (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
      have hLost := (card_le_card hSubset).trans hWholeLost
      have hCut := card_sdiff_add_card_inter C I
      have hContacts : (C ∩ I).card ≤ bareContacts G (I \ H) u := by
        apply card_le_card
        intro v hv
        obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp (hCL hvC)).2⟩,
          (mem_filter.mp hvC).2⟩
      have hCap := c.ten_maximum_retained_low_le_two_of_grade_eight_no_six_spokes
        hAlpha hSpokes hGrade hNoEightSix hI hRow (mem_sdiff.mpr ⟨hu, huI⟩)
      omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hA hAK hNo
  have hInc := induced_incidence_bound hA hAK hDom
  rw [hK57, hA7] at hInc
  have hPrivate : (oneContact G A (K \ A)).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hA7] using
      (sum_le_sum (s := A) fun v hv => fiber_card_le_two c.fourFree (hFib v hv))
  have hEach (v : Fin 67) (hv : v ∈ A) : ordinaryContacts G K v ≤ 12 := by
    have hHit : 0 < ordinaryContacts G (univ \ K) v :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, huK⟩,
        (hBare v hv).1.symm⟩⟩
    have hPart := ordinary_degree_high_low_partition G K v
    change ordinaryContacts G (univ \ K) v + ordinaryContacts G K v = G.degree v at hPart
    have hDegree := c.degree v
    omega
  have hDegrees : (∑ v ∈ A, ordinaryContacts G K v) ≤ 84 := by
    simpa [hA7] using (sum_le_sum (s := A) hEach)
  omega

open Classical in
/-- With grade at most eight and no grade-eight six-spoke high, a six-spoke high has grade six. -/
theorem Context.ten_six_spoke_grade_eq_six_of_grade_eight_no_six_spokes (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hNoEightSix : ∀ v ∈ H, bareDegree G v = 8 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) : bareDegree G u = 6 := by
  have hEmpty : H.filter (Bare G u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨haH, hua⟩ := mem_filter.mp ha
    exact c.ten_six_spoke_has_no_bare_high_neighbor_of_grade_eight_no_six_spokes
      hAlpha hSpokes hGrade hNoEightSix hu hu6 haH hua
  have hZero : bareContacts G H u = 0 := by simp [bareContacts, hEmpty]
  have hPart := bare_grade_spoke_split (G := G) (H := H) u
  omega

#print axioms Context.ten_maximum_retained_low_le_two_of_grade_eight_no_six_spokes
#print axioms Context.ten_six_spoke_grade_eq_six_of_grade_eight_no_six_spokes

end Erdos151.Order67.ElevenHighThirteen
