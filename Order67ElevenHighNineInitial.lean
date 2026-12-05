import Order67ElevenHighThirteenInitial
import Order67AtMostFiveHighCommon
import Order67TenHighNineLedger

/-! Initial spoke restrictions at ordinary independence nine. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.nine_floor (c : Context G H) (hAlpha : G.indepNum = 9)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) : 52 ≤ effective G I :=
  effective_floor_at_local_nine c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9

open Classical in
private theorem nine_bare_contacts_le_three_of_width_le_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hAlpha : G.indepNum = 9)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 2) (huI : u ∉ I) : bareContacts G I u ≤ 3 := by
  have hFloor := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  change 52 ≤ effective G I at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap hLowGrade (I := I)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter I H
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  omega

open Classical in
private theorem nine_low_eight_bare_contacts_le_four_of_low_grade
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hDegree : ∀ v, G.degree v ≤ 13) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hAlpha : G.indepNum = 9) {J : Finset (Fin 67)} {u : Fin 67}
    (hu : u ∈ H) (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H) :
    bareContacts G J u ≤ 4 := by
  by_contra! hRetain
  have huJ : u ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hu
  have hNotLocal : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hCharge := single_le_sum (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huJ⟩)
    have hBudget := ordinary_local_deficit_private_excess_bound hG hJ hLocal
      (empty_subset _) (by simp) (fun v _ => hDegree v)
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
  have hCap := nine_bare_contacts_le_three_of_width_le_two hG hNo14 hLowGrade hAlpha
    hI hI9 hWidth huI
  exact (by omega : ¬ 4 ≤ bareContacts G I u) (hKeep.trans (card_le_card hSub))

open Classical in
/-- An independent low eight-set retains at most four bare spokes of any high. -/
theorem Context.nine_low_eight_bare_contacts_le_four (c : Context G H)
    (hAlpha : G.indepNum = 9) {J : Finset (Fin 67)} {u : Fin 67}
    (hu : u ∈ H) (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H) :
    bareContacts G J u ≤ 4 :=
  nine_low_eight_bare_contacts_le_four_of_low_grade c.fourFree c.no14 c.degree c.lowGrade
    hAlpha hu hJ hJ8 hJL

open Classical in
/-- With eleven through fourteen highs, each high has at most six bare low neighbors
at ordinary independence nine. -/
theorem nine_spokes_le_six_of_eleven_to_fourteen_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hHMin : 11 ≤ H.card) (hHMax : H.card ≤ 14) (hAlpha : G.indepNum = 9)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) {u : Fin 67} (hu : u ∈ H) :
    spokes G H u ≤ 6 := by
  by_contra! hMany
  let L := lows H
  let B := L.filter (Bare G u)
  obtain ⟨C, hCB, hC7⟩ := exists_subset_card_eq (show 7 ≤ B.card from hMany)
  have hCL : C ⊆ L := hCB.trans (filter_subset _ _)
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp (hCB hv)).2
  have hC : G.IsIndepSet C := (bareNeighbors_independent G L u).mono (coe_subset.mpr hCB)
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hNo : ¬ enlargesIn G C L := by
    rintro ⟨J, hJL, hJ, hSize, hLost⟩
    have hChain : EnlargementChain C J 1 := .step hSize hLost (.refl J)
    have hJ8 : J.card = 8 := by omega
    obtain ⟨_, hKeep⟩ := retained_center_contact hOld hJ hChain (by omega)
    have hCap := nine_low_eight_bare_contacts_le_four_of_low_grade hG hNo14 hDegree hLowGrade
      hAlpha hu hJ hJ8 hJL
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hC hCL hNo
  have hInc := induced_incidence_bound hC hCL hDom
  have hLSize : L.card + H.card = 67 := by
    simpa [L, lows] using card_sdiff_add_card_inter (univ : Finset (Fin 67)) H
  have hPrivate : (oneContact G C (L \ C)).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hC7] using
      (sum_le_sum (s := C) fun v hv => fiber_card_le_two hG (hFib v hv))
  have hSplit : (∑ v ∈ C, ordinaryContacts G L v) + (∑ v ∈ C, ordinaryContacts G H v) =
      ∑ v ∈ C, G.degree v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => ordinary_degree_high_low_partition G H v)
  have hSumDegree : (∑ v ∈ C, G.degree v) ≤ 91 := by
    simpa [hC7] using sum_le_sum (s := C) (fun v _ => hDegree v)
  let R := H.erase u
  let M := R.filter fun v => 0 < ordinaryContacts G C v
  let W := R \ M
  have hRoot : ordinaryContacts G C u = 7 := by
    change (C.filter (G.Adj u)).card = 7
    rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hC7]
  have hCross : (∑ v ∈ R, ordinaryContacts G C v) + 7 =
      ∑ v ∈ C, ordinaryContacts G H v := by
    rw [sum_ordinary_contacts_comm C H, ← hRoot]
    exact sum_erase_add H (ordinaryContacts G C) hu
  have hHitCount : M.card ≤ ∑ v ∈ R, ordinaryContacts G C v := by
    have hEach (v : Fin 67) (hv : v ∈ M) : 1 ≤ ordinaryContacts G C v :=
      (mem_filter.mp hv).2
    have hCount : M.card ≤ ∑ v ∈ M, ordinaryContacts G C v := by
      simpa using sum_le_sum (s := M) hEach
    exact hCount.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have hCut : W.card + M.card = R.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hRSize : R.card + 1 = H.card := by
    have hErase : R.card = H.card - 1 := card_erase_of_mem hu
    omega
  have hW7 : 7 ≤ W.card := by omega
  have hWR : W ⊆ R := sdiff_subset
  have hMiss (v : Fin 67) (hv : v ∈ W) (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj v x := by
    intro hvx
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hWR hv, card_pos.mpr ⟨x,
      mem_filter.mpr ⟨hx, hvx⟩⟩⟩)
  obtain ⟨x, hx, y, hy, hxy, hNotAdj⟩ :
      ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! hAll
    obtain ⟨Q, hQW, hQ4⟩ := exists_subset_card_eq (show 4 ≤ W.card by omega)
    exact hG Q ⟨fun a ha b hb hne => hAll a (hQW ha) b (hQW hb) hne, hQ4⟩
  have hOutside (v : Fin 67) (hv : v ∈ H) : v ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hv
  let I := insert x (insert y C)
  have hI : G.IsIndepSet I := indep_insert_of_misses
    (indep_insert_of_misses hC (hMiss y hy)) (fun v hv => by
      rcases mem_insert.mp hv with rfl | hv
      · exact hNotAdj
      · exact hMiss x hx v hv)
  have hI9 : I.card = 9 := by
    have hxOut : x ∉ insert y C := fun h => (mem_insert.mp h).elim hxy
      (hOutside x (mem_of_mem_erase (hWR hx)))
    rw [show I = insert x (insert y C) from rfl, card_insert_of_notMem hxOut,
      card_insert_of_notMem (hOutside y (mem_of_mem_erase (hWR hy))), hC7]
  have huI : u ∉ I := by
    intro h
    rcases mem_insert.mp h with hux | h
    · exact (ne_of_mem_erase (hWR hx)) hux.symm
    · rcases mem_insert.mp h with huy | h
      · exact (ne_of_mem_erase (hWR hy)) huy.symm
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
  have hCap := nine_bare_contacts_le_three_of_width_le_two hG hNo14 hLowGrade hAlpha
    hI hI9 hWidth huI
  omega

open Classical in
theorem Context.nine_spokes_le_six (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 6 :=
  nine_spokes_le_six_of_eleven_to_fourteen_highs c.fourFree c.no14 c.eleven.ge
    (c.eleven.le.trans (by decide)) hAlpha c.lowGrade hu

#print axioms Context.nine_floor
#print axioms Context.nine_low_eight_bare_contacts_le_four
#print axioms nine_spokes_le_six_of_eleven_to_fourteen_highs
#print axioms Context.nine_spokes_le_six

end Erdos151.Order67.ElevenHighThirteen
