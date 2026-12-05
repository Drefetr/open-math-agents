import Order67TenHighTenGeometryPure
import Order67TenHighTwelveSpokes

/-! The last rank-ten contradiction from six five-vertex private fibers. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.ten_five_fiber_pair_contacts (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 6)
    {C : Finset (Fin 67)} {u a v w : Fin 67} (hu : u ∈ H)
    (hC : G.IsIndepSet C) (hC6 : C.card = 6) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (ha : a ∈ C)
    (hv : v ∈ H) (hw : w ∈ H) (hvw : v ≠ w) (hNo : ¬ G.Adj v w)
    (hMissV : ∀ x ∈ C, ¬ G.Adj v x) (hMissW : ∀ x ∈ C, ¬ G.Adj w x)
    (hF5 : (fiber G C (lows H \ C) a).card = 5) :
    3 ≤ ordinaryContacts G (fiber G C (lows H \ C) a) v +
      ordinaryContacts G (fiber G C (lows H \ C) a) w := by
  let F := fiber G C (lows H \ C) a
  let M := F.filter fun x => ¬ G.Adj v x ∧ ¬ G.Adj w x
  have hMCl : G.IsClique (M : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hxyNot
    obtain ⟨hxF, hxMiss⟩ := mem_filter.mp hx
    obtain ⟨hyF, hyMiss⟩ := mem_filter.mp hy
    obtain ⟨hxL, hxC⟩ := mem_sdiff.mp (mem_filter.mp hxF).1
    obtain ⟨hyL, hyC⟩ := mem_sdiff.mp (mem_filter.mp hyF).1
    let J := insert x (insert y (C.erase a))
    obtain ⟨hJ, hJSize⟩ := swap_two hC ha (fiber_private hxF hxC) (fiber_private hyF hyC) hxy hxyNot
    have hJL : J ⊆ lows H := insert_subset hxL
      (insert_subset hyL ((erase_subset _ _).trans hCL))
    have hJV (z : Fin 67) (hz : z ∈ J) : ¬ G.Adj v z := by
      rcases mem_insert.mp hz with rfl | hz
      · exact hxMiss.1
      · rcases mem_insert.mp hz with rfl | hz
        · exact hyMiss.1
        · exact hMissV z (mem_of_mem_erase hz)
    have hJW (z : Fin 67) (hz : z ∈ J) : ¬ G.Adj w z := by
      rcases mem_insert.mp hz with rfl | hz
      · exact hxMiss.2
      · rcases mem_insert.mp hz with rfl | hz
        · exact hyMiss.2
        · exact hMissW z (mem_of_mem_erase hz)
    let I := insert v (insert w J)
    have hI : G.IsIndepSet I := indep_insert_of_misses (indep_insert_of_misses hJ hJW)
      (fun z hz => (mem_insert.mp hz).elim (fun h => by simpa only [h] using hNo) (hJV z))
    have hwJ : w ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hw
    have hvJ : v ∉ insert w J := fun h =>
      (mem_insert.mp h).elim hvw (fun h => (mem_sdiff.mp (hJL h)).2 hv)
    have hI9 : I.card = 9 := by
      change J.card = C.card + 1 at hJSize
      rw [show I = insert v (insert w J) from rfl,
        card_insert_of_notMem hvJ, card_insert_of_notMem hwJ, hJSize, hC6]
    have hWidth : (I ∩ H).card ≤ 2 := by
      have hSub : I ∩ H ⊆ {v, w} := by
        intro z hz
        obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzI with rfl | hzI
        · exact mem_insert_self _ _
        · rcases mem_insert.mp hzI with rfl | hzJ
          · exact mem_insert_of_mem (mem_singleton_self _)
          · exact ((mem_sdiff.mp (hJL hzJ)).2 hzH).elim
      exact (card_le_card hSub).trans card_le_two
    have hOld5 : (C.erase a).card = 5 := by rw [card_erase_of_mem ha, hC6]
    have hOldI : C.erase a ⊆ I := by
      intro z hz
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hz)))
    have hKeep : 5 ≤ bareContacts G I u := by
      exact (hOld5.symm.le).trans (card_le_card (show C.erase a ⊆ I.filter (Bare G u) from
        fun z hz => mem_filter.mpr ⟨hOldI hz, hOld z (mem_of_mem_erase hz)⟩))
    have huI : u ∉ I := by
      intro huI
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (I.filter (Bare G u)).card by
        change 0 < bareContacts G I u
        omega)
      obtain ⟨hzI, huz⟩ := mem_filter.mp hz
      exact hI huI hzI huz.1.ne huz.1
    have hLocal : OrdinaryLocal G I := by
      by_contra hNot
      obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hNot
      have hK10 : K.card = 10 := by have := hStep.size; omega
      have hChain : EnlargementChain I K 1 := .step hStep.size hStep.lost (.refl K)
      obtain ⟨_, hRetain⟩ := retained_low_spokes_of_chain
        ((erase_subset _ _).trans hCL) hOldI (fun z hz => hOld z (mem_of_mem_erase hz))
        hK hChain (by omega)
      have hCap := c.ten_maximum_retained_low_le_two hAlpha hSpoke hK hK10 hu
      omega
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I)
      (fun x _ => c.ten_bare_grade_le_nine hAlpha hSpoke x)
    have hPart := card_sdiff_add_card_inter I H
    have hCharge := single_le_sum (s := univ \ I) (f := fun z => bareContacts G I z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hM2 : M.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨T, hTM, hT3⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
    have hT : G.IsNClique 3 T :=
      ⟨fun x hx y hy hxy => hMCl (hTM hx) (hTM hy) hxy, hT3⟩
    exact c.fourFree _ (hT.insert (a := a)
      fun x hx => (fiber_contact (mem_filter.mp (hTM hx)).1).2.symm)
  have hSub : F ⊆ (F.filter (G.Adj v) ∪ F.filter (G.Adj w)) ∪ M := by
    intro x hx
    by_cases hvx : G.Adj v x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, hvx⟩))
    by_cases hwx : G.Adj w x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, hwx⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, hvx, hwx⟩)
  have hCard := (card_le_card hSub).trans (card_union_le _ _)
  have hTop := card_union_le (F.filter (G.Adj v)) (F.filter (G.Adj w))
  change F.card = 5 at hF5
  change 3 ≤ ordinaryContacts G F v + ordinaryContacts G F w
  change _ ≤ ordinaryContacts G F v + ordinaryContacts G F w at hTop
  omega

open Classical in
theorem Context.ten_five_cycle_fibers_impossible (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 6)
    {u : Fin 67} (hu : u ∈ H) {C : Finset (Fin 67)}
    (hEqC : C = (lows H).filter (Bare G u)) (hC6 : C.card = 6)
    (hFib5 : ∀ a ∈ C, (fiber G C (lows H \ C) a).card = 5)
    (hMiss : ∀ a ∈ C, ∀ v ∈ H.erase u, ¬ G.Adj a v) : False := by
  let F (a : Fin 67) := fiber G C (lows H \ C) a
  have hC : G.IsIndepSet C := by
    rw [hEqC]
    exact bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := by
    rw [hEqC]
    exact filter_subset _ _
  have hOld (a : Fin 67) (ha : a ∈ C) : Bare G u a :=
    (mem_filter.mp (hEqC ▸ ha)).2
  have hu6 : spokes G H u = 6 := by
    change ((lows H).filter (Bare G u)).card = 6
    rw [← hEqC, hC6]
  have huGrade := c.ten_six_spokes_grade_le_eight hAlpha hSpoke hu hu6
  have hWInd (A : Finset (Fin 67)) (hAW : A ⊆ H.erase u) (hA : G.IsIndepSet A) :
      A.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨T, hTA, hT4⟩ := exists_subset_card_eq (show 4 ≤ A.card by omega)
    have hTH := hTA.trans hAW
    have hT := hA.mono (coe_subset.mpr hTA)
    have hDisj : Disjoint C T := disjoint_left.mpr fun x hxC hxT =>
      (mem_sdiff.mp (hCL hxC)).2 (mem_of_mem_erase (hTH hxT))
    let B := C ∪ T
    have hB : G.IsIndepSet B := by
      intro x hx y hy hxy hAdj
      rcases mem_union.mp hx with hxC | hxT <;> rcases mem_union.mp hy with hyC | hyT
      · exact hC hxC hyC hxy hAdj
      · exact hMiss x hxC y (hTH hyT) hAdj
      · exact hMiss y hyC x (hTH hxT) hAdj.symm
      · exact hT hxT hyT hxy hAdj
    have hB10 : B.card = 10 := by rw [show B = C ∪ T from rfl,
      card_union_of_disjoint hDisj, hC6, hT4]
    have hKeep : C.card ≤ bareContacts G (B \ H) u := by
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ ha, (mem_sdiff.mp (hCL ha)).2⟩,
        hOld a ha⟩
    have hCap := c.ten_maximum_retained_low_le_two hAlpha hSpoke hB hB10 hu
    omega
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI : G.IsIndepSet I := hMax.1
  have hI10 : I.card = 10 := hMax.2.trans hAlpha
  let R := I ∩ H
  let S := R.erase u
  have hRWidth := c.ten_maximum_high_width hAlpha hSpoke hI hI10
  change 4 ≤ R.card ∧ R.card ≤ 7 at hRWidth
  have hSW : S ⊆ H.erase u := fun v hv =>
    mem_erase.mpr ⟨ne_of_mem_erase hv, (mem_inter.mp (mem_of_mem_erase hv)).2⟩
  have hSI : S ⊆ I := (erase_subset _ _).trans inter_subset_left
  have hS := hI.mono (coe_subset.mpr hSI)
  have hSBound := hWInd S hSW hS
  have huR : u ∈ R := by
    by_contra hNot
    have hEq : S = R := erase_eq_of_notMem hNot
    rw [hEq] at hSBound
    omega
  have hSCard : S.card = R.card - 1 := card_erase_of_mem huR
  have hS3 : S.card = 3 := by omega
  have hR4 : R.card = 4 := by omega
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + R.card = I.card at hPart
  have hI6 : (I \ H).card = 6 := by omega
  have hDemand (a : Fin 67) (ha : a ∈ C) :
      5 ≤ ∑ v ∈ S, ordinaryContacts G (F a) v := by
    obtain ⟨v, w, z, hvw, hvz, hwz, hSet⟩ := card_eq_three.mp hS3
    have hv : v ∈ S := by rw [hSet]; exact mem_insert_self _ _
    have hw : w ∈ S := by rw [hSet]; exact mem_insert_of_mem (mem_insert_self _ _)
    have hz : z ∈ S := by rw [hSet]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hPair (x y : Fin 67) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
        3 ≤ ordinaryContacts G (F a) x + ordinaryContacts G (F a) y :=
      c.ten_five_fiber_pair_contacts hAlpha hSpoke hu hC hC6 hCL hOld ha
        (mem_of_mem_erase (hSW hx)) (mem_of_mem_erase (hSW hy)) hne (hS hx hy hne)
        (fun v hv => fun hvx => hMiss v hv x (hSW hx) hvx.symm)
        (fun v hv => fun hvy => hMiss v hv y (hSW hy) hvy.symm) (hFib5 a ha)
    have hVW := hPair v w hv hw hvw
    have hVZ := hPair v z hv hz hvz
    have hWZ := hPair w z hw hz hwz
    rw [hSet]
    simp [hvw, hvz, hwz]
    omega
  have hFiberDisj (a b : Fin 67) (hab : a ≠ b) : Disjoint (F a) (F b) := by
    refine disjoint_left.mpr fun x hxA hxB => hab ?_
    have hA := (mem_filter.mp hxA).2
    have hB := (mem_filter.mp hxB).2
    exact mem_singleton.mp (hB ▸ (hA.symm ▸ mem_singleton_self a))
  have hLowCap (v : Fin 67) (_ : v ∈ S) :
      (∑ a ∈ C, ordinaryContacts G (F a) v) ≤ ordinaryContacts G (lows H) v := by
    have hSub : C.biUnion (fun a => (F a).filter (G.Adj v)) ⊆ (lows H).filter (G.Adj v) := by
      intro x hx
      obtain ⟨a, _, hx⟩ := mem_biUnion.mp hx
      obtain ⟨hxF, hvx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hxF).1).1, hvx⟩
    have hBound := card_le_card hSub
    rw [card_biUnion (fun a _ b _ hab =>
      (hFiberDisj a b hab).mono (filter_subset _ _) (filter_subset _ _))] at hBound
    exact hBound
  have hLowDemand := sum_le_sum (s := C) hDemand
  rw [sum_const, smul_eq_mul, hC6, sum_comm] at hLowDemand
  have hSupply := sum_le_sum (s := S) hLowCap
  have hLow30 : 30 ≤ ∑ v ∈ S, ordinaryContacts G (lows H) v :=
    hLowDemand.trans hSupply
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hBound : 63 ≤ ∑ v ∈ I, bareDegree G v := by omega
  have hSplit := sum_sdiff (f := bareDegree G) (show R ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ R, bareDegree G v) = _ at hSplit
  rw [sdiff_inter_self_left, ← sum_erase_add _ _ huR] at hSplit
  change (∑ v ∈ I \ H, bareDegree G v) + ((∑ v ∈ S, bareDegree G v) + bareDegree G u) = _
    at hSplit
  have hRawLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  obtain ⟨p, hp, hp9⟩ : ∃ v ∈ S, bareDegree G v = 9 := by
    by_contra! hNo
    have hSmall := sum_le_sum (s := S) (f := bareDegree G) (g := fun _ => 8) fun v hv => by
      have := c.ten_bare_grade_le_nine hAlpha hSpoke v
      have := hNo v hv
      omega
    rw [sum_const, smul_eq_mul, hS3] at hSmall
    omega
  have hpH := mem_of_mem_erase (hSW hp)
  have hpDegree := (c.ten_grade_nine_pure hAlpha hSpoke hpH hp9).2
  have hDegreeRest := sum_le_sum (s := S.erase p) (g := fun _ => 13)
    (fun v _ => c.degree v)
  rw [sum_const, smul_eq_mul, card_erase_of_mem hp, hS3] at hDegreeRest
  have hDegreeDelete := sum_erase_add S (fun v => G.degree v) hp
  have hDegreeSplit (v : Fin 67) (_ : v ∈ S) :
      ordinaryContacts G (lows H) v + ordinaryContacts G H v = G.degree v :=
    ordinary_degree_high_low_partition G H v
  have hSplitSum := sum_congr rfl hDegreeSplit
  rw [sum_add_distrib] at hSplitSum
  have hHighCap := sum_le_sum (s := S) (f := fun v => bareContacts G H v)
    (g := fun v => ordinaryContacts G H v) fun v _ => by
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
  have hSpokeCap := sum_le_sum (s := S) (f := spokes G H) (g := fun _ => 6)
    (fun v hv => hSpoke v (mem_of_mem_erase (hSW hv)))
  rw [sum_const, smul_eq_mul, hS3] at hSpokeCap
  have hBareSum : (∑ v ∈ S, bareDegree G v) =
      ∑ v ∈ S, (spokes G H v + bareContacts G H v) :=
    sum_congr rfl (fun v _ => bare_grade_spoke_partition (G := G) (H := H) v)
  rw [sum_add_distrib] at hBareSum
  omega

end

#print axioms Context.ten_five_cycle_fibers_impossible

end Erdos151.Order67.TenHighThirteen
