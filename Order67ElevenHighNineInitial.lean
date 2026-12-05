import Order67ElevenHighThirteenInitial
import Order67AtMostFiveHighCommon

/-! Initial spoke restrictions for eleven highs at ordinary independence nine. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.nine_floor (c : Context G H) (hAlpha : G.indepNum = 9)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) : 52 ≤ effective G I :=
  effective_floor_at_local_nine c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9

open Classical in
private theorem Context.nine_bare_contacts_le_three_of_width_le_two
    (c : Context G H) (hAlpha : G.indepNum = 9)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 2) (huI : u ∉ I) : bareContacts G I u ≤ 3 := by
  have hFloor := c.nine_floor hAlpha hI hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hPart := card_sdiff_add_card_inter I H
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  omega

open Classical in
/-- An independent low eight-set retains at most four bare spokes of any high. -/
theorem Context.nine_low_eight_bare_contacts_le_four (c : Context G H)
    (hAlpha : G.indepNum = 9) {J : Finset (Fin 67)} {u : Fin 67}
    (hu : u ∈ H) (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H) :
    bareContacts G J u ≤ 4 := by
  by_contra! hRetain
  have huJ : u ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hu
  have hNotLocal : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hCharge := single_le_sum (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huJ⟩)
    have hBudget := ordinary_local_deficit_private_excess_bound c.fourFree hJ hLocal
      (empty_subset _) (by simp) (fun v _ => c.degree v)
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNotLocal
  have hI9 : I.card = 9 := by rw [hStep.size, hJ8]
  have hWidth := step_high_bound (H := H) hStep
  rw [low_inter_empty hJL, card_empty, zero_add] at hWidth
  let C := J.filter (Bare G u)
  have hLost := (card_le_card (sdiff_subset_sdiff_left I (filter_subset (Bare G u) J) :
    C \ I ⊆ J \ I)).trans hStep.lost
  have hPart := card_sdiff_add_card_inter C I
  have hC5 : 5 ≤ C.card := hRetain
  have hKeep : 4 ≤ (C ∩ I).card := by omega
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := fun h =>
    let huv := (mem_filter.mp (mem_inter.mp hv).1).2.1
    hI h (mem_inter.mp hv).2 huv.ne huv
  have hSub : C ∩ I ⊆ I.filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hCap := c.nine_bare_contacts_le_three_of_width_le_two hAlpha hI hI9 hWidth huI
  exact (by omega : ¬ 4 ≤ bareContacts G I u) (hKeep.trans (card_le_card hSub))

open Classical in
/-- Eleven highs at ordinary independence nine each have at most six bare low neighbors. -/
theorem Context.nine_spokes_le_six (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 6 := by
  by_contra! hMany
  let L := lows H
  let B := L.filter (Bare G u)
  obtain ⟨C, hCB, hC7⟩ := exists_subset_card_eq (show 7 ≤ B.card from hMany)
  have hCL : C ⊆ L := hCB.trans (filter_subset _ _)
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp (hCB hv)).2
  have hC : G.IsIndepSet C := (bareNeighbors_independent G L u).mono (coe_subset.mpr hCB)
  have hNo : ¬ enlargesIn G C L := by
    rintro ⟨J, hJL, hJ, hSize, hLost⟩
    have hChain : EnlargementChain C J 1 := .step hSize hLost (.refl J)
    have hJ8 : J.card = 8 := by omega
    obtain ⟨_, hKeep⟩ := retained_center_contact hOld hJ hChain (by omega)
    have hCap := c.nine_low_eight_bare_contacts_le_four hAlpha hu hJ hJ8 hJL
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hC hCL hNo
  have hInc := induced_incidence_bound hC hCL hDom
  have hL56 : L.card = 56 := c.low_size
  rw [hL56, hC7] at hInc
  have hPrivate : (oneContact G C (L \ C)).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hC7] using
      (sum_le_sum (s := C) fun v hv => fiber_card_le_two c.fourFree (hFib v hv))
  have hSplit (v : Fin 67) : ordinaryContacts G L v + ordinaryContacts G H v = G.degree v :=
    ordinary_degree_high_low_partition G H v
  have hDegreeCap (v : Fin 67) (hv : v ∈ C) : ordinaryContacts G L v ≤ 12 := by
    have hHit : 0 < ordinaryContacts G H v :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, (hOld v hv).1.symm⟩⟩
    have hDegree := c.degree v
    have hParts := hSplit v
    omega
  let W := H.erase u
  have hMiss (v : Fin 67) (hv : v ∈ W) (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj v x := by
    intro hvx
    have hvu : v ≠ u := ne_of_mem_erase hv
    have hSub : insert v ({u} : Finset (Fin 67)) ⊆ H.filter (G.Adj x) := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_filter.mpr ⟨mem_of_mem_erase hv, hvx.symm⟩
      · rw [mem_singleton.mp hw]
        exact mem_filter.mpr ⟨hu, (hOld x hx).1.symm⟩
    have hTwo : 2 ≤ ordinaryContacts G H x := by
      have hCard := card_le_card hSub
      simpa [hvu] using hCard
    have hDegree := c.degree x
    have hParts := hSplit x
    have hStrict : ordinaryContacts G L x < 12 := by omega
    have hSum := sum_lt_sum (s := C) hDegreeCap ⟨x, hx, hStrict⟩
    have hBelow : (∑ x ∈ C, ordinaryContacts G L x) < 84 := by simpa [hC7] using hSum
    omega
  have hW10 : W.card = 10 := by rw [card_erase_of_mem hu, c.eleven]
  obtain ⟨x, hx, y, hy, hxy, hNotAdj⟩ :
      ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! hAll
    obtain ⟨Q, hQW, hQ4⟩ := exists_subset_card_eq (show 4 ≤ W.card by omega)
    exact c.fourFree Q ⟨fun a ha b hb hne => hAll a (hQW ha) b (hQW hb) hne, hQ4⟩
  have hOutside (v : Fin 67) (hv : v ∈ H) : v ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hv
  let I := insert x (insert y C)
  have hI : G.IsIndepSet I := indep_insert_of_misses
    (indep_insert_of_misses hC (hMiss y hy)) (fun v hv => by
      rcases mem_insert.mp hv with rfl | hv
      · exact hNotAdj
      · exact hMiss x hx v hv)
  have hI9 : I.card = 9 := by
    have hxOut : x ∉ insert y C := fun h => (mem_insert.mp h).elim hxy
      (hOutside x (mem_of_mem_erase hx))
    rw [show I = insert x (insert y C) from rfl, card_insert_of_notMem hxOut,
      card_insert_of_notMem (hOutside y (mem_of_mem_erase hy)), hC7]
  have huI : u ∉ I := by
    intro h
    rcases mem_insert.mp h with hux | h
    · exact (ne_of_mem_erase hx) hux.symm
    · rcases mem_insert.mp h with huy | h
      · exact (ne_of_mem_erase hy) huy.symm
      · exact hOutside u hu h
  have hWidth : (I ∩ H).card ≤ 2 := by
    have hSub : I ∩ H ⊆ {x, y} := by
      intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvI with rfl | hvI
      · exact mem_insert_self _ _
      · rcases mem_insert.mp hvI with rfl | hvC
        · exact mem_insert_of_mem (mem_singleton_self _)
        · exact (hOutside v hvH hvC).elim
    simpa [hxy] using card_le_card hSub
  have hKeep : 7 ≤ bareContacts G I u := by
    rw [← hC7]
    exact card_le_card (show C ⊆ I.filter (Bare G u) from fun v hv =>
      mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hv), hOld v hv⟩)
  have hCap := c.nine_bare_contacts_le_three_of_width_le_two hAlpha hI hI9 hWidth huI
  omega

#print axioms Context.nine_floor
#print axioms Context.nine_low_eight_bare_contacts_le_four
#print axioms Context.nine_spokes_le_six

end Erdos151.Order67.ElevenHighThirteen
