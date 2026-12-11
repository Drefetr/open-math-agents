import Order67ThirteenHighElevenOneSmallWCap

/-! Near-eleven-set exclusion at a low-spoke degree-eleven star. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_one_eight_small_nearXI_center_or_W_impossible
    {G : SimpleGraph (Fin 67)} {H C J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hpSmall : spokes G H p ≤ 2)
    (hNoA : ∀ x ∈ H.filter (Bare G p), ¬
      (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hv : v ∈ H.filter (Bare G p)) (hv7 : spokes G H v = 7) (hv8 : bareDegree G v = 8)
    (hC : C = ManyHigh.bareRow G v \ H)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hRetain : 4 ≤ (J ∩ C).card) (hWidth : (J ∩ H).card ≤ 6)
    (hSelected : p ∈ J ∨
      ∃ w, w ∈ J ∩ ((H \ insert p (isolates G H)) \ H.filter (Bare G p))) :
    False := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let W := (H \ insert p U) \ S
  let Q := J ∩ H
  obtain ⟨_, hSSub, hScard, hWcard, hSInd, hAdj⟩ :=
    rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  have hScard' : S.card + spokes G H p = 11 := by
    change S.card + spokes G H p = 11 at hScard
    exact hScard
  have hWcard' : W.card = spokes G H p := by
    change W.card = spokes G H p at hWcard
    exact hWcard
  have hLeaf := rank_eleven_one_eight_grade_eight_leaf_row hp hv hv7 hv8
  have hCcard : C.card = 7 := by simpa [hC] using hLeaf.1
  have hCsub : C ⊆ bareRow G v := by rw [hC]; exact sdiff_subset
  have hClow : C ⊆ univ \ H := by
    intro y hy
    rw [hC] at hy
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy).2⟩
  have hVnot : v ∉ J := by
    intro hvJ
    have hEmpty : J ∩ C = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyJ := (mem_inter.mp hy).1
      have hyC := (mem_inter.mp hy).2
      have hyRow := hCsub hyC
      have hyBare : Bare G v y := (mem_filter.mp hyRow).2
      exact (hJ hyJ hvJ (Ne.symm hyBare.1.ne)) hyBare.1.symm
    have := congrArg Finset.card hEmpty
    rw [card_empty] at this
    omega
  have hVlowContacts : 4 ≤ bareContacts G (J \ H) v := by
    have hSub : J ∩ C ⊆ (J \ H).filter (Bare G v) := by
      intro y hy
      have hyC := (mem_inter.mp hy).2
      have hyJ := (mem_inter.mp hy).1
      have hyBare := (mem_filter.mp (hCsub hyC)).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyJ, (mem_sdiff.mp (hClow hyC)).2⟩, hyBare⟩
    have h := card_le_card hSub
    change (J ∩ C).card ≤ bareContacts G (J \ H) v at h
    exact hRetain.trans h
  have hLocal : OrdinaryLocal G J := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G J :=
    effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hVOut : v ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ v, hVnot⟩
  have hVEx : 2 ≤ bareContacts G J v - 2 := by
    have hRet := card_le_card
      (filter_subset_filter (Bare G v) (sdiff_subset : J \ H ⊆ J))
    have hContacts : 4 ≤ bareContacts G J v := hVlowContacts.trans hRet
    omega
  have hEx := single_le_sum (s := univ \ J)
    (f := fun y => bareContacts G J y - 2) (fun _ _ => Nat.zero_le _) hVOut
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ y ∈ J, bareDegree G y) =
    effective G J + ∑ y ∈ univ \ J, (bareContacts G J y - 2) at hRaw
  have hExLower : 2 ≤ ∑ y ∈ univ \ J, (bareContacts G J y - 2) := hVEx.trans hEx
  have hRawLower : 76 ≤ ∑ y ∈ J, bareDegree G y := by rw [hRaw]; omega
  have hLowCard : (J \ H).card + Q.card = 11 := by
    have hh := card_sdiff_add_card_inter J H
    change (J \ H).card + Q.card = J.card at hh
    rw [hJ11] at hh
    exact hh
  have hLowRaw : (∑ y ∈ J \ H, bareDegree G y) ≤ 5 * (J \ H).card := by
    have h := sum_le_sum (s := J \ H) fun y hy => c.lowGrade y (mem_sdiff.mp hy).2
    simpa [Nat.mul_comm] using h
  have hRawSplit := sum_sdiff (f := bareDegree G)
    (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ y ∈ J \ H, bareDegree G y) + (∑ y ∈ Q, bareDegree G y) = _ at hRawSplit
  by_cases hpJ : p ∈ J
  · have hQsub : Q ⊆ H \ S := by
      intro y hy
      have hyH := (mem_inter.mp hy).2
      have hyJ := (mem_inter.mp hy).1
      have hyNotS : y ∉ S := by
        intro hyS
        have hpy := (hAdj y hyH).mpr hyS
        exact (hJ hpJ hyJ hpy.ne) hpy
      exact mem_sdiff.mpr ⟨hyH, hyNotS⟩
    have hOtherCard : (H \ S).card ≤ 4 := by
      have hPart := card_sdiff_add_card_inter H S
      have hSsubH : S ⊆ H := filter_subset _ _
      have hInter : H ∩ S = S := inter_eq_right.mpr hSsubH
      rw [hInter, hH] at hPart
      omega
    have hQcard : Q.card ≤ 4 := (card_le_card hQsub).trans hOtherCard
    have hQp : p ∈ Q := mem_inter.mpr ⟨hpJ, hp⟩
    have hQRest : (Q.erase p).card + 1 = Q.card := by
      rw [card_erase_of_mem hQp]
      have hQpos : 0 < Q.card := card_pos.mpr ⟨p, hQp⟩
      omega
    have hRestGrade (y : Fin 67) (hy : y ∈ Q.erase p) : bareDegree G y ≤ 9 := by
      have hyQ : y ∈ Q := (mem_erase.mp hy).2
      have hyH := (mem_inter.mp hyQ).2
      have hyS : y ∉ S := (mem_sdiff.mp (hQsub hyQ)).2
      by_cases hyU : y ∈ U
      · have h8 := rank_eleven_isolated_high_grade_eight
          (rank_eleven_one_eight_high_isolation c hH hAlpha hOne) hyU
        omega
      · have hyP : y ≠ p := (mem_erase.mp hy).1
        have hyW : y ∈ W := mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨hyH, fun h => (mem_insert.mp h).elim hyP hyU⟩, hyS⟩
        exact rank_eleven_one_eight_small_W_grade_cap c hH hAlpha hOne hp hp11 hpSmall hNoA y hyW
    have hRestSum : (∑ y ∈ Q.erase p, bareDegree G y) ≤ 9 * (Q.erase p).card := by
      have h := sum_le_sum (s := Q.erase p) (fun y hy => hRestGrade y hy)
      simpa [Nat.mul_comm] using h
    have hQsplit := sum_erase_add Q (fun y => bareDegree G y) hQp
    have hQsum : (∑ y ∈ Q, bareDegree G y) ≤ 9 * Q.card + 2 := by
      have hTotal : (∑ y ∈ Q, bareDegree G y) =
          bareDegree G p + ∑ y ∈ Q.erase p, bareDegree G y := by
        simpa [add_comm] using hQsplit.symm
      rw [hp11] at hTotal
      omega
    have hTotalUpper : (∑ y ∈ J, bareDegree G y) ≤ 73 := by
      calc
        _ = (∑ y ∈ J \ H, bareDegree G y) + (∑ y ∈ Q, bareDegree G y) := hRawSplit.symm
        _ ≤ 5 * (J \ H).card + (9 * Q.card + 2) := add_le_add hLowRaw hQsum
        _ ≤ 73 := by omega
    omega
  · obtain ⟨w, hwQ⟩ := hSelected.resolve_left hpJ
    have hwJ : w ∈ J := (mem_inter.mp hwQ).1
    have hwW : w ∈ W := (mem_inter.mp hwQ).2
    let hM : Finset (Fin 67) := Q ∩ W
    have hMcard : 1 ≤ hM.card := by
      have hwH : w ∈ H := (mem_sdiff.mp (mem_sdiff.mp hwW).1).1
      have hwQ' : w ∈ Q := mem_inter.mpr ⟨hwJ, hwH⟩
      have hwM : w ∈ hM := mem_inter.mpr ⟨hwQ', hwW⟩
      exact card_pos.mpr ⟨w, hwM⟩
    have hMupper : hM.card ≤ 2 := by
      calc hM.card ≤ W.card := card_le_card (inter_subset_right : Q ∩ W ⊆ W)
        _ = spokes G H p := hWcard'
        _ ≤ 2 := hpSmall
    let hZ : Finset (Fin 67) := Q \ hM
    have hZcard : hZ.card + hM.card = Q.card := by
      have hh := card_sdiff_add_card_inter Q hM
      have hInter : Q ∩ hM = hM := inter_eq_right.mpr inter_subset_left
      rw [hInter] at hh
      exact hh
    have hSelectedSGrade (y : Fin 67) (hy : y ∈ Q ∩ S) : bareDegree G y ≤ 8 := by
      have hyJ := (mem_inter.mp (mem_inter.mp hy).1).1
      have hyH := (mem_inter.mp (mem_inter.mp hy).1).2
      have hyS := (mem_inter.mp hy).2
      have hyCap := rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 hyS
      by_contra hLE
      have hy9 : bareDegree G y = 9 := by omega
      have hyBareH := rank_eleven_one_eight_star_bare_high_eq c hH hAlpha hOne hp hp11 hyS
      have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) y).1
      have hCutEq := (ManyHigh.bare_row_cut (G := G) (H := H) y).2
      rw [hCutEq] at hCut
      change bareContacts G H y + spokes G H y = bareDegree G y at hCut
      have hySpCap : spokes G H y ≤ 7 := by
        have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
        have hc := c.spokesCap y hyH
        by_contra! hgt
        have h8 : spokes G H y = 8 := by omega
        exact hIso y (mem_filter.mpr ⟨hyH, h8⟩) p hp (mem_filter.mp hyS).2.1.symm
      have hySp : spokes G H y ≤ 6 := by
        have hNotA := hNoA y hyS
        have hyNe : spokes G H y ≠ 7 := by
          intro hc
          exact hNotA ⟨hy9, hc⟩
        omega
      have hBareCount : bareContacts G W y = 8 - spokes G H y := by
        change bareContacts G H y = 1 + bareContacts G W y at hyBareH
        omega
      have hWcontacts : bareContacts G W y ≤ 2 := by
        change (W.filter (Bare G y)).card ≤ 2
        calc
          _ ≤ W.card := card_filter_le _ _
          _ = spokes G H p := hWcard'
          _ ≤ 2 := hpSmall
      have hSpEq : spokes G H y = 6 := by omega
      have hWfilterCard : (W.filter (Bare G y)).card = 2 := by
        change bareContacts G W y = 2
        rw [hBareCount]
        omega
      have hWfilterSub : W.filter (Bare G y) ⊆ W := filter_subset _ _
      have hWeq : W.card = 2 := by
        have hFilterLE := card_le_card hWfilterSub
        rw [hWfilterCard] at hFilterLE
        omega
      have hWall : W.filter (Bare G y) = W := by
        apply Finset.eq_of_subset_of_card_le hWfilterSub
        rw [hWfilterCard, hWeq]
      have hwBare : Bare G y w := by
        have hwmem : w ∈ W.filter (Bare G y) := by rw [hWall]; exact hwW
        exact (mem_filter.mp hwmem).2
      exact (hJ hyJ hwJ hwBare.1.ne) hwBare.1
    have hZgrade (y : Fin 67) (hy : y ∈ hZ) : bareDegree G y ≤ 8 := by
      have hyQ := (mem_sdiff.mp hy).1
      have hyNotM := (mem_sdiff.mp hy).2
      by_cases hyS : y ∈ S
      · exact hSelectedSGrade y (mem_inter.mpr ⟨hyQ, hyS⟩)
      · have hyH := (mem_inter.mp hyQ).2
        by_cases hyU : y ∈ U
        · exact le_of_eq (rank_eleven_isolated_high_grade_eight
            (rank_eleven_one_eight_high_isolation c hH hAlpha hOne) hyU)
        · have hyP : y ≠ p := by
            intro heq
            subst y
            exact hpJ (mem_inter.mp hyQ).1
          have hyX : y ∈ H \ insert p U := mem_sdiff.mpr ⟨hyH, fun h =>
            (mem_insert.mp h).elim hyP hyU⟩
          have hyW : y ∈ W := mem_sdiff.mpr ⟨hyX, hyS⟩
          have hyM : y ∈ hM := mem_inter.mpr ⟨hyQ, hyW⟩
          exact False.elim (hyNotM hyM)
    have hMsum : (∑ y ∈ hM, bareDegree G y) ≤ 9 * hM.card := by
      have h := sum_le_sum (s := hM) (fun y hy =>
        rank_eleven_one_eight_small_W_grade_cap c hH hAlpha hOne hp hp11 hpSmall hNoA
          y (mem_inter.mp hy).2)
      simpa [Nat.mul_comm] using h
    have hZsum : (∑ y ∈ hZ, bareDegree G y) ≤ 8 * hZ.card := by
      have h := sum_le_sum (s := hZ) (fun y hy => hZgrade y hy)
      simpa [Nat.mul_comm] using h
    have hSplitQ := sum_sdiff (f := bareDegree G)
      (show hM ⊆ Q from inter_subset_left)
    have hQsum : (∑ y ∈ Q, bareDegree G y) ≤ 8 * Q.card + hM.card := by
      calc
        _ = (∑ y ∈ hZ, bareDegree G y) + (∑ y ∈ hM, bareDegree G y) := by
          symm
          exact sum_sdiff (f := bareDegree G) (show hM ⊆ Q from inter_subset_left)
        _ ≤ 8 * hZ.card + 9 * hM.card := add_le_add hZsum hMsum
        _ = 8 * Q.card + hM.card := by rw [← hZcard]; omega
    have hTotalUpper : (∑ y ∈ J, bareDegree G y) ≤ 75 := by
      calc
        _ = (∑ y ∈ J \ H, bareDegree G y) + (∑ y ∈ Q, bareDegree G y) := hRawSplit.symm
        _ ≤ 5 * (J \ H).card + (8 * Q.card + hM.card) := add_le_add hLowRaw hQsum
        _ ≤ 75 := by
          have hQwidth : Q.card ≤ 6 := hWidth
          omega
    exact False.elim (by omega)

#print axioms rank_eleven_one_eight_small_nearXI_center_or_W_impossible
end Erdos151.Order67
