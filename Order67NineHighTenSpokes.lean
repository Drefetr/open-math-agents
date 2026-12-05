import Order67NineHighTenSupport

/-! Six-low-spoke reduction and the first grade bounds for nine highs at independence ten. -/
namespace Erdos151.Order67.NineHighTen

open Finset SimpleGraph
open AtMostFiveHigh (lows spokes low_inter_empty step_high_bound)

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.seven_spoke_high_has_at_most_one_bare_peer (c : Context G H)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareContacts G H u ≤ 1 := by
  by_contra! hMany
  let C := (lows H).filter (Bare G u)
  let B := H.filter (Bare G u)
  obtain ⟨P, hPB, hP2⟩ := exists_subset_card_eq (show 2 ≤ B.card from hMany)
  let I := C ∪ P
  have hC7 : C.card = 7 := hu7
  have hCL : C ⊆ lows H := filter_subset _ _
  have hPH : P ⊆ H := hPB.trans (filter_subset _ _)
  have hDis : Disjoint C P := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hCL hx)).2 (hPH hy)
  have hI : G.IsIndepSet I := (bareNeighbors_independent G univ u).mono
    (coe_subset.mpr (fun x hx => mem_filter.mpr ⟨mem_univ x,
      (mem_union.mp hx).elim (fun hc => (mem_filter.mp hc).2) (fun hp => (mem_filter.mp (hPB hp)).2)⟩))
  have hI9 : I.card = 9 := by rw [show I = C ∪ P by rfl, card_union_of_disjoint hDis, hC7, hP2]
  have hWidth : (I ∩ H).card = 2 := by
    have hEq : I ∩ H = P := by
      ext x
      constructor
      · intro hx
        rcases mem_union.mp (mem_inter.mp hx).1 with hxC | hxP
        · exact ((mem_sdiff.mp (hCL hxC)).2 (mem_inter.mp hx).2).elim
        · exact hxP
      · exact fun hx => mem_inter.mpr ⟨mem_union_right C hx, hPH hx⟩
    rw [hEq, hP2]
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hKeep : 7 ≤ (C ∩ I).card := by
    rw [inter_eq_left.mpr subset_union_left, hC7]
  obtain ⟨huI, hContactI⟩ := retained_low_contacts hCL hOld hI (by omega)
  have hRaw := independent_bare_sum_high_low_cap c.lowGrade (I := I)
    (fun w _ => (bare_degree_le_independence_number G w).trans_eq c.alpha)
  have hPart := card_sdiff_add_card_inter I H
  have hChargeI := low_contacts_excess (G := G) (H := H) huI
  obtain ⟨J, hJ, hStep⟩ := c.nine_grows hI hI9 (by omega)
  have hJ10 : J.card = 10 := by have := hStep.size; omega
  have hRetain := kept_through_step (C := C) hStep
  obtain ⟨huJ, hContactJ⟩ := retained_low_contacts hCL hOld hJ (by omega)
  have hMark := c.maximum_ten_budget (s := 7) hJ hJ10 c.seven_spoke_cap
  have hOne := single_le_sum (s := H \ J) (f := fun x => bareContacts G (J \ H) x)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hu, huJ⟩)
  have hHighPart := c.high_partition J
  have hPartJ := card_sdiff_add_card_inter J H
  omega

open Classical in
private theorem Context.grade_ten_has_many_bare_highs (c : Context G H) {u : Fin 67}
    (hu10 : bareDegree G u = 10) : 6 ≤ bareContacts G H u := by
  have hFive (v : Fin 67) (hv10 : bareDegree G v = 10) : 5 ≤ bareContacts G H v := by
    let I := univ.filter (Bare G v)
    have hI : G.IsIndepSet I := bareNeighbors_independent G univ v
    have hI10 : I.card = 10 := hv10
    have hvOut : v ∉ I := fun h => G.irrefl (mem_filter.mp h).2.1
    have hWidth : (I ∩ H).card = bareContacts G H v := by
      unfold bareContacts
      congr 1
      ext x
      simp [I, and_comm]
    have hContact : bareContacts G I v = 10 := by
      change (I.filter (Bare G v)).card = 10
      rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hI10]
    have hCharge := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvOut⟩)
    have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI
      (ordinary_local_of_maximum_independent hI (hI10.trans c.alpha.symm)) hI10
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I)
      (fun x _ => (bare_degree_le_independence_number G x).trans_eq c.alpha)
    have hPart := card_sdiff_add_card_inter I H
    omega
  let I := univ.filter (Bare G u)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI10 : I.card = 10 := hu10
  have huOut : u ∉ I := fun h => G.irrefl (mem_filter.mp h).2.1
  have hWidth : (I ∩ H).card = bareContacts G H u := by
    unfold bareContacts
    congr 1
    ext x
    simp [I, and_comm]
  have hContact : bareContacts G I u = 10 := by
    change (I.filter (Bare G u)).card = 10
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hI10]
  have hCharge := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huOut⟩)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans c.alpha.symm)) hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hPart := card_sdiff_add_card_inter I H
  have hHPart := c.high_partition I
  have huFive := hFive u hu10
  have hGrade (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 9 := by
    have hGrade := (bare_degree_le_independence_number G v).trans_eq c.alpha
    by_contra! hBig
    have hvFive := hFive v (by omega)
    have hOutside : H.filter (Bare G v) ⊆ H \ I := by
      intro x hx
      refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun hxI => ?_⟩
      have hAdj := (mem_filter.mp hx).2.1
      exact hI (mem_inter.mp hv).1 hxI hAdj.ne hAdj
    have hContacts := card_le_card hOutside
    change bareContacts G H v ≤ (H \ I).card at hContacts
    omega
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) hGrade
  omega

open Classical in
private theorem Context.nine_near_seven_low_spokes_is_nonlocal (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 2) (hKeep : 5 ≤ bareContacts G (I \ H) u) :
    ¬ OrdinaryLocal G I := by
  intro hLocal
  let X := I ∩ H
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hPart := card_sdiff_add_card_inter I H
  have hContact := bareContacts_partition (G := G) (I := I) (H := H) u
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq c.alpha)
  have hX2 : X.card = 2 := by change (I ∩ H).card = 2; omega
  have hZero : bareContacts G X u = 0 := by change bareContacts G (I ∩ H) u = 0; omega
  have hGradeTen (v : Fin 67) (hv : v ∈ X) : bareDegree G v = 10 := by
    have hGrade := (bare_degree_le_independence_number G v).trans_eq c.alpha
    by_contra! hNot
    have hRest := sum_le_sum (s := X.erase v) (f := bareDegree G) (g := fun _ => 10)
      (fun x _ => (bare_degree_le_independence_number G x).trans_eq c.alpha)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hX2] at hRest
    have hBound := sum_erase_add X (bareDegree G) hv
    have hLow := sum_le_sum (s := I \ H) (f := bareDegree G) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hSplit := sum_sdiff (f := bareDegree G) (show X ⊆ I from inter_subset_left)
    rw [show I \ X = I \ H from sdiff_inter_self_left I H] at hSplit
    omega
  have hNoBare (v : Fin 67) (hv : v ∈ X) : ¬ Bare G v u := by
    intro hEdge
    have hReverse : Bare G u v := ⟨hEdge.1.symm, fun ⟨z, hz1, hz2⟩ => hEdge.2 ⟨z, hz2, hz1⟩⟩
    have hPos : 0 < bareContacts G X u := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hReverse⟩⟩
    omega
  let Y := H \ insert u X
  have hux : u ∉ X := fun h => huI (mem_inter.mp h).1
  have hSub : insert u X ⊆ H := insert_subset hu inter_subset_right
  have hY6 : Y.card = 6 := by
    rw [show Y = H \ insert u X by rfl, card_sdiff_of_subset hSub, c.nine,
      card_insert_of_notMem hux, hX2]
  have hPeers (v : Fin 67) (hv : v ∈ X) : H.filter (Bare G v) = Y := by
    have hMany := c.grade_ten_has_many_bare_highs (hGradeTen v hv)
    have hSubset : H.filter (Bare G v) ⊆ Y := by
      intro w hw
      obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
      refine mem_sdiff.mpr ⟨hwH, ?_⟩
      rintro hBad
      rcases mem_insert.mp hBad with rfl | hwX
      · exact hNoBare v hv hvw
      · exact hI (mem_inter.mp hv).1 (mem_inter.mp hwX).1 hvw.1.ne hvw.1
    exact eq_of_subset_of_card_le hSubset (by rw [hY6]; exact hMany)
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < X.card by omega)
  let J := univ.filter (Bare G x)
  have hJ : G.IsIndepSet J := bareNeighbors_independent G univ x
  have hJ10 : J.card = 10 := hGradeTen x hx
  have hxOut : x ∉ J := fun h => G.irrefl (mem_filter.mp h).2.1
  have hJH : J ∩ H = Y := by
    rw [← hPeers x hx]
    ext w
    simp [J, and_comm]
  have hJLow : (J \ H).card = 4 := by
    have hJPart := card_sdiff_add_card_inter J H
    rw [hJH, hY6, hJ10] at hJPart
    omega
  have hKeep4 : bareContacts G (J \ H) x = 4 := by
    change ((J \ H).filter (Bare G x)).card = 4
    rw [filter_eq_self.mpr (fun w hw => (mem_filter.mp (mem_sdiff.mp hw).1).2), hJLow]
  have hBudget := c.maximum_ten_spoke_budget hJ hJ10
  have hChargeX := single_le_sum (s := H \ J) (f := fun v => bareContacts G (J \ H) v)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxOut⟩)
  have hHighJ := c.high_partition J
  have hPartJ := card_sdiff_add_card_inter J H
  have hSeven : ∃ v ∈ Y, spokes G H v = 7 := by
    by_contra! hNone
    have hSum := sum_le_sum (s := Y) (f := spokes G H) (g := fun _ => 6) fun v hv => by
      have hSix := c.seven_spoke_cap v (mem_sdiff.mp hv).1
      have hne := hNone v hv
      omega
    rw [sum_const, smul_eq_mul, hY6] at hSum
    rw [hJH] at hBudget hHighJ hPartJ
    omega
  obtain ⟨v, hv, hv7⟩ := hSeven
  have hEdge (w : Fin 67) (hw : w ∈ X) : Bare G v w := by
    have h := (mem_filter.mp (show v ∈ H.filter (Bare G w) by rwa [hPeers w hw])).2
    exact ⟨h.1.symm, fun ⟨z, hz1, hz2⟩ => h.2 ⟨z, hz2, hz1⟩⟩
  have hTwo : 2 ≤ bareContacts G H v := by
    have hPair : ({x, y} : Finset (Fin 67)) ⊆ H.filter (Bare G v) := by
      intro w hw
      rcases mem_insert.mp hw with hEq | hw
      · subst w
        exact mem_filter.mpr ⟨(mem_inter.mp hx).2, hEdge x hx⟩
      · have he := mem_singleton.mp hw
        subst w
        exact mem_filter.mpr ⟨(mem_inter.mp hy).2, hEdge y hy⟩
    change 2 ≤ (H.filter (Bare G v)).card
    simpa [card_pair hxy] using card_le_card hPair
  have hOne := c.seven_spoke_high_has_at_most_one_bare_peer (mem_sdiff.mp hv).1 hv7
  omega

open Classical in
private theorem Context.six_spoke_cap (c : Context G H) : ∀ u ∈ H, spokes G H u ≤ 6 := by
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC7 : C.card = 7 := by
    have hBound := c.seven_spoke_cap u hu
    change C.card ≤ 7 at hBound
    change 6 < C.card at hLarge
    omega
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hHTen : H.card ≤ 10 := by rw [c.nine]; decide
  obtain ⟨J, hJL, hJ, hJSize, hJLost⟩ :=
    bare_low_seven_enlarges_of_at_most_ten_highs c.fourFree hHTen c.degree hu hCL hC7 hOld
  have hJ8 : J.card = 8 := by omega
  have hJPart := card_sdiff_add_card_inter C J
  have hKeepJ : 6 ≤ (C ∩ J).card := by omega
  obtain ⟨huJ, hJBare⟩ := retained_low_contacts hCL hOld hJ (by omega)
  have hNot : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hBudget := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree hJ hLocal
      (empty_subset _) (by simp) (fun v _ => c.degree v)
    have hCharge := low_contacts_excess (G := G) (H := H) huJ
    rw [card_empty, add_zero, hJ8] at hBudget
    omega
  obtain ⟨I, hI, hStepI⟩ := exists_ordinary_enlargement_step hJ hNot
  have hI9 : I.card = 9 := by have := hStepI.size; omega
  have hIWidth : (I ∩ H).card ≤ 2 := by
    have hGain := step_high_bound (H := H) hStepI
    rw [low_inter_empty hJL, card_empty, zero_add] at hGain
    exact hGain
  have hKeepI := kept_through_step (C := C) hStepI
  obtain ⟨huI, hIContact⟩ := retained_low_contacts hCL hOld hI (by omega)
  have hINot := c.nine_near_seven_low_spokes_is_nonlocal hu huI hI hI9 hIWidth (by omega)
  obtain ⟨K, hK, hStepK⟩ := exists_ordinary_enlargement_step hI hINot
  have hK10 : K.card = 10 := by have := hStepK.size; omega
  have hKeepK := kept_through_step (C := C) hStepK
  obtain ⟨huK, hKContact⟩ := retained_low_contacts hCL hOld hK (by omega)
  have hWidth := step_high_bound (H := H) hStepK
  have hBudget := c.maximum_ten_spoke_budget hK hK10
  have hMarked := single_le_sum (s := H \ K) (f := fun x => bareContacts G (K \ H) x)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hu, huK⟩)
  have hCharge := low_contacts_excess (G := G) (H := H) huK
  have hHigh := c.high_partition K
  have hPart := card_sdiff_add_card_inter K H
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hK
    (ordinary_local_of_maximum_independent hK (hK10.trans c.alpha.symm)) hK10
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  have hEach (v : Fin 67) (hv : v ∈ K ∩ H) : bareDegree G v + 2 * spokes G H v ≤ 22 := by
    have hSpoke := c.seven_spoke_cap v (mem_inter.mp hv).2
    have hGrade := (bare_degree_le_independence_number G v).trans_eq c.alpha
    by_cases hSeven : spokes G H v = 7
    · have hPeer := c.seven_spoke_high_has_at_most_one_bare_peer (mem_inter.mp hv).2 hSeven
      rw [bare_grade_partition (H := H) (G := G)]
      omega
    · omega
  have hSum := sum_le_sum (s := K ∩ H) hEach
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hSum
  have hLow := sum_le_sum (s := K \ H) (f := bareDegree G) (g := fun _ => 5)
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  omega

open Classical in
theorem nine_high_spokes_le_six_at_independence_ten {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 9) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) :
    ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 6 :=
  (⟨hG, hNo14, hH, hAlpha, hLow⟩ : Context G H).six_spoke_cap

#print axioms nine_high_spokes_le_six_at_independence_ten

open Classical in
theorem Context.grade_le_nine_of_six_spokes (c : Context G H)
    (hSpokes : ∀ u ∈ H, spokes G H u ≤ 6) (u : Fin 67) : bareDegree G u ≤ 9 := by
  by_contra! hLarge
  have hGrade := (bare_degree_le_independence_number G u).trans_eq c.alpha
  have hu10 : bareDegree G u = 10 := by omega
  have hu : u ∈ H := by
    by_contra hOut
    have hLow := c.lowGrade u hOut
    omega
  let I := univ.filter (Bare G u)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI10 : I.card = 10 := hu10
  have huI : u ∉ I := fun h => G.irrefl (mem_filter.mp h).2.1
  have hContact : bareContacts G (I \ H) u = (I \ H).card := by
    unfold bareContacts
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)]
  have hCharge := single_le_sum (s := H \ I) (f := fun x => bareContacts G (I \ H) x)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hu, huI⟩)
  have hFloor := c.maximum_ten_budget (s := 6) hI hI10 hSpokes
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
theorem Context.grade_nine_bare_neighborhood_is_local (c : Context G H)
    (hSpokes : ∀ u ∈ H, spokes G H u ≤ 6) {u : Fin 67} (hu9 : bareDegree G u = 9) :
    OrdinaryLocal G (univ.filter (Bare G u)) := by
  let C := univ.filter (Bare G u)
  have hC : G.IsIndepSet C := bareNeighbors_independent G univ u
  have hC9 : C.card = 9 := hu9
  have hu : u ∈ H := by
    by_contra hOut
    have hLow := c.lowGrade u hOut
    omega
  by_contra hNonlocal
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hC hNonlocal
  have hI10 : I.card = 10 := by have := hStep.size; omega
  have hKeep := hStep.lost
  have hPartC := card_sdiff_add_card_inter C I
  have hRetain : 8 ≤ (C ∩ I).card := by omega
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := by
    intro huI
    have huv := (mem_filter.mp (mem_inter.mp hv).1).2.1
    exact hI huI (mem_inter.mp hv).2 huv.ne huv
  have hContacts : (C ∩ I).card ≤ bareContacts G I u := card_le_card (by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩)
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) u
  have hHighCap : bareContacts G (I ∩ H) u ≤ (I ∩ H).card := card_filter_le _ _
  have hCharge := single_le_sum (s := H \ I) (f := fun x => bareContacts G (I \ H) x)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hu, huI⟩)
  have hFloor := c.maximum_ten_budget (s := 6) hI hI10 hSpokes
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
theorem Context.grade_nine_is_pure_of_six_spokes (c : Context G H)
    (hSpokes : ∀ u ∈ H, spokes G H u ≤ 6) {u : Fin 67} (hu9 : bareDegree G u = 9) :
    ∀ v, G.Adj u v → Bare G u v := by
  let C := univ.filter (Bare G u)
  have hLocal : OrdinaryLocal G C := c.grade_nine_bare_neighborhood_is_local hSpokes hu9
  intro v huv
  by_contra hNot
  have hvC : v ∉ C := fun h => hNot (mem_filter.mp h).2
  obtain ⟨x, hxC, hvx⟩ := hLocal.1 v hvC
  exact (mem_filter.mp hxC).2.2 ⟨v, huv.symm, hvx⟩

#print axioms Context.grade_le_nine_of_six_spokes
#print axioms Context.grade_nine_is_pure_of_six_spokes

end
end Erdos151.Order67.NineHighTen
