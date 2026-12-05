import Order67AtMostFiveHighCommon
import Order67ElevenHighElevenIsolation

/-! A seven-spoke neighborhood must enlarge inside the low graph. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.no_nine_with_seven_low_contacts_and_two_highs (c : Context G H)
    (hAlpha : G.indepNum ≤ 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    {u : Fin 67} (hu : u ∈ H) {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hJ9 : J.card = 9) (hJWidth : (J ∩ H).card ≤ 2)
    (hJRetain : 7 ≤ bareContacts G (J \ H) u) : False := by
  let C := (J \ H).filter (Bare G u)
  have hCJ : C ⊆ J := (filter_subset _ _).trans sdiff_subset
  have hC7 : 7 ≤ C.card := hJRetain
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hJ
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hRetain := enlargement_chain_retains_lows hChain (empty_subset J) hCJ (by simp)
  simp at hRetain
  have hLowRetain : 7 - m ≤ bareContacts G (I \ H) u := by
    have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
      intro v hv
      obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
      obtain ⟨hvJ, hvBare⟩ := mem_filter.mp hvC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp hvJ).2⟩, hvBare⟩
    have h := card_le_card hSub
    change (C ∩ I).card ≤ bareContacts G (I \ H) u at h
    omega
  have huI : u ∉ I := by
    intro huI
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
    obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
    have huv := (mem_filter.mp hvC).2.1
    exact hI huI hvI huv.ne huv
  have hFullRetain : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have huOut := mem_sdiff.mpr ⟨hu, huI⟩
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hExcess := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hCut := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h | h
  · simp [rankFloor, h] at hFloor
    have hRawCap := independent_bare_sum_high_low_cap c.lowGrade (I := I)
      (r := 10) (fun v hv => hGrade v (mem_inter.mp hv).2)
    omega
  · simp [rankFloor, h] at hFloor
    have hCap := c.raw_add_spoke_budget (s := 15) hI huOut
      (fun v hv => hGradeSum v (mem_inter.mp hv).2)
    omega
  · simp [rankFloor, h] at hFloor
    have hMark := c.marked_spoke_budget hI huOut
    have hSum : (∑ v ∈ I ∩ H, spokes G H v) ≤ 7 * (I ∩ H).card := by
      simpa [Nat.mul_comm] using
        (sum_le_sum (s := I ∩ H) fun v hv => hSpokes v (mem_inter.mp hv).2)
    omega

open Classical in
theorem Context.low_seven_enlarges_of_indep_le_eleven (c : Context G H) (hAlpha : G.indepNum ≤ 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) :
    enlargesIn G ((lows H).filter (Bare G u)) (lows H) := by
  let C := (lows H).filter (Bare G u)
  have hC7 : C.card = 7 := hu7
  have hCL : C ⊆ lows H := filter_subset _ _
  have hInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  by_contra hNo
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hInd hCL hNo
  have hInc := induced_incidence_bound hInd hCL hDom
  rw [c.low_size, hC7] at hInc
  have hPrivate : (oneContact G C (lows H \ C)).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hC7] using (sum_le_sum (s := C) fun v hv => fiber_card_le_two c.fourFree (hFib v hv))
  have hContact (v : Fin 67) (hv : v ∈ C) : 0 < ordinaryContacts G H v :=
    card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, (mem_filter.mp hv).2.1.symm⟩⟩
  have hTerm (v : Fin 67) (hv : v ∈ C) : ordinaryContacts G (lows H) v ≤ 12 := by
    have hPos := hContact v hv
    have hSplit := ordinary_degree_high_low_partition G H v
    change ordinaryContacts G (lows H) v + ordinaryContacts G H v = G.degree v at hSplit
    have hDegree := c.degree v
    omega
  have hOne (v : Fin 67) (hv : v ∈ C) : ordinaryContacts G H v ≤ 1 := by
    have hSum := sum_le_sum (s := C.erase v) fun w hw => hTerm w (mem_of_mem_erase hw)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hC7] at hSum
    have hErase := sum_erase_add C (fun w => ordinaryContacts G (lows H) w) hv
    have hSplit := ordinary_degree_high_low_partition G H v
    change ordinaryContacts G (lows H) v + ordinaryContacts G H v = G.degree v at hSplit
    have hDegree := c.degree v
    omega
  have hMiss (v : Fin 67) (hv : v ∈ C) (x : Fin 67) (hx : x ∈ H.erase u) :
      ¬ G.Adj x v := by
    intro hxv
    obtain ⟨hxNe, hxH⟩ := mem_erase.mp hx
    have hUnique := card_le_one.mp (show (H.filter (G.Adj v)).card ≤ 1 from hOne v hv)
    exact hxNe (hUnique x (mem_filter.mpr ⟨hxH, hxv.symm⟩)
      u (mem_filter.mpr ⟨hu, (mem_filter.mp hv).2.1.symm⟩))
  have hPair : ∃ x ∈ H.erase u, ∃ y ∈ H.erase u, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! hNoPair
    have hSize : (H.erase u).card = 10 := by simp [card_erase_of_mem hu, c.eleven]
    obtain ⟨T, hT, hT4⟩ := exists_subset_card_eq (show 4 ≤ (H.erase u).card by omega)
    exact c.fourFree T ⟨fun x hx y hy hne => hNoPair x (hT hx) y (hT hy) hne, hT4⟩
  obtain ⟨x, hx, y, hy, hNe, hxy⟩ := hPair
  have hxH := mem_of_mem_erase hx
  have hyH := mem_of_mem_erase hy
  have hxC : x ∉ C := fun hxC => (mem_sdiff.mp (hCL hxC)).2 hxH
  have hyC : y ∉ C := fun hyC => (mem_sdiff.mp (hCL hyC)).2 hyH
  let J := insert x (insert y C)
  have hJ : G.IsIndepSet J := indep_insert_of_misses
    (indep_insert_of_misses hInd (fun v hv => hMiss v hv y hy)) (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hvC
      · exact hxy
      · exact hMiss v hvC x hx)
  have hJ9 : J.card = 9 := by
    change (insert x (insert y C)).card = 9
    rw [card_insert_of_notMem (by simp [hNe, hxC]), card_insert_of_notMem hyC, hC7]
  have hJWidth : (J ∩ H).card ≤ 2 := by
    have hEmpty := low_inter_empty hCL
    simp [J, hxH, hyH, hEmpty, hNe]
  have hRetain : 7 ≤ bareContacts G (J \ H) u := by
    have hSub : C ⊆ (J \ H).filter (Bare G u) := fun v hv =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hv),
        (mem_sdiff.mp (hCL hv)).2⟩, (mem_filter.mp hv).2⟩
    exact hC7.ge.trans (card_le_card hSub)
  exact c.no_nine_with_seven_low_contacts_and_two_highs hAlpha hSpokes hGrade
    hGradeSum hu hJ hJ9 hJWidth hRetain

open Classical in
theorem Context.eleven_no_nine_with_seven_low_contacts_and_two_highs (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    {u : Fin 67} (hu : u ∈ H) {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hJ9 : J.card = 9) (hJWidth : (J ∩ H).card ≤ 2)
    (hJRetain : 7 ≤ bareContacts G (J \ H) u) : False :=
  c.no_nine_with_seven_low_contacts_and_two_highs hAlpha.le hSpokes hGrade hGradeSum
    hu hJ hJ9 hJWidth hJRetain

open Classical in
theorem Context.eleven_low_seven_enlarges (c : Context G H) (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) :
    enlargesIn G ((lows H).filter (Bare G u)) (lows H) :=
  c.low_seven_enlarges_of_indep_le_eleven hAlpha.le hSpokes hGrade hGradeSum hu hu7

#print axioms Context.low_seven_enlarges_of_indep_le_eleven
#print axioms Context.eleven_low_seven_enlarges

end Erdos151.Order67.ElevenHighThirteen
