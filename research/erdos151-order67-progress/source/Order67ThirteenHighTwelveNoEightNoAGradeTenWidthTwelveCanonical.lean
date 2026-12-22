import Order67ThirteenHighTwelveNoEightNoAGradeTenWidthElevenCanonical

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)

private theorem terminal_bare_symm_width12 {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzx, hzy⟩
  exact h.2 ⟨z, hzy, hzx⟩
open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_retained_p_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hvZ : v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7))
    (hpv : Bare G p v)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hJHigh : (J ∩ H).card ≤ 9) (hpJ : p ∈ J) (hvNotJ : v ∉ J)
    (hRetained : 3 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Y := H \ X
  let S := J ∩ H
  let K := X.filter (fun x => spokes G H x < 7)
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let R := X.filter (Bare G p)
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade : ∀ x ∈ X, bareDegree G x ≤ 9 := by
    intro x hx
    exact hBudget.2.2 (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega)) x hx
  have hXHighContacts (x : Fin 67) (hx : x ∈ X) : bareContacts G H x ≤ 2 := by
    let N := H.filter (Bare G x)
    have hNsub : N ⊆ Y := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hyAdj := (mem_filter.mp hy).2
      have hyNotX : y ∉ X := by
        intro hyX
        exact hI (mem_inter.mp hx).1 (mem_inter.mp hyX).1 hyAdj.1.ne hyAdj.1
      exact mem_sdiff.mpr ⟨hyH, hyNotX⟩
    have hYcard : Y.card = 2 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hWidth] at h
      simpa [Y, hH] using h
    calc
      bareContacts G H x = N.card := rfl
      _ ≤ Y.card := card_le_card hNsub
      _ = 2 := hYcard
  have hXGrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 8 := by
    have hxH := (mem_inter.mp hx).2
    have hRow : bareDegree G x = bareContacts G H x + spokes G H x := by
      obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
      rw [hEq] at hCut
      omega
    have hsp := hSp x hxH
    have hc := hXHighContacts x hx
    by_contra! h
    have hcases : bareDegree G x = 9 ∨ bareDegree G x = 12 := by omega
    rcases hcases with h9 | h10
    · have hc7 : spokes G H x = 7 := by rw [hRow] at h9; omega
      exact hNoA x hxH h9 hc7
    · have hSelected := hSelectedGrade x hx
      omega
  have hProfile := rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4
  rcases hProfile with ⟨hRcard, hKcard, hZcard, hRsubset, hqNo⟩
  have hKZdisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hk := (mem_filter.mp hxK).2
    have hz' := (mem_filter.mp hxZ).2.2
    omega
  have hEcard : (K ∪ Z).card = 6 := by
    rw [card_union_of_disjoint hKZdisj, hKcard, hZcard]
  have hRsub : R ⊆ K ∪ Z := by
    intro x hx
    have hxX := (mem_filter.mp hx).1
    exact hRsubset x (by simpa [X] using hxX) (mem_filter.mp hx).2
  have hRE : R = K ∪ Z :=
    Finset.eq_of_subset_of_card_le hRsub (by rw [hEcard, hRcard])
  have hRegularGrade (x : Fin 67) (hx : x ∈ X) (hNotAdj : ¬ Bare G p x) :
      bareDegree G x ≤ 7 := by
    have hxH := (mem_inter.mp hx).2
    have hsp := hSp x hxH
    have h8 : bareDegree G x ≠ 8 := by
      intro hdeg
      by_cases hlt : spokes G H x < 7
      · have hxK : x ∈ K := mem_filter.mpr ⟨hx, hlt⟩
        have hxR : x ∈ R := by rw [hRE]; exact Finset.mem_union.mpr (Or.inl hxK)
        exact hNotAdj ((mem_filter.mp hxR).2)
      · have hxZ : x ∈ Z := mem_filter.mpr ⟨hx, hdeg, by omega⟩
        have hxR : x ∈ R := by rw [hRE]; exact Finset.mem_union.mpr (Or.inr hxZ)
        exact hNotAdj ((mem_filter.mp hxR).2)
    have h9 := hSelectedGrade x hx
    have h8upper := hXGrade x hx
    omega
  have hOmitted : ∃ q, Y.erase p = {q} := by
    have hpNotX : p ∉ X := by
      intro hpX
      have hb := hSelectedGrade p hpX
      omega
    have hYcard : Y.card = 2 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hWidth] at h
      simpa [Y, hH] using h
    have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
    have hErase : (Y.erase p).card = 1 := by simp [hpY, hYcard]
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hErase
    exact ⟨q, hq⟩
  obtain ⟨q, hqSet⟩ := hOmitted
  have hqErase : q ∈ Y.erase p := by rw [hqSet]; simp
  have hqY : q ∈ Y := (mem_erase.mp hqErase).2
  have hqGrade : bareDegree G q ≤ 8 := by
    exact rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_other_omitted_grade_le_eight
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 q hqErase
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hHighCard : S.card ≤ 9 := by simpa [S] using hJHigh
  have hLowCard : (J \ H).card + S.card = 12 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ12] using h
  have hSelectedInside : ∀ x ∈ S.erase p, x ∈ X → bareDegree G x ≤ 7 := by
    intro x hx hxX
    have hxS := (mem_erase.mp hx).2
    have hNotAdj : ¬ Bare G p x := by
      intro hpx
      exact hJInd hpJ (mem_inter.mp hxS).1 hpx.1.ne hpx.1
    exact hRegularGrade x hxX hNotAdj
  have hRestGrade (x : Fin 67) (hx : x ∈ S.erase p) :
      bareDegree G x ≤ 7 + if x = q then 1 else 0 := by
    have hxS := (mem_erase.mp hx).2
    have hxH := (mem_inter.mp hxS).2
    by_cases hxX : x ∈ X
    · exact Nat.le_add_right_of_le (hSelectedInside x hx hxX)
    · have hxY : x ∈ Y := mem_sdiff.mpr ⟨hxH, hxX⟩
      have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨(mem_erase.mp hx).1, hxY⟩
      have hxq : x = q := by
        have hxmem : x ∈ ({q} : Finset (Fin 67)) := by rw [← hqSet]; exact hxErase
        exact Finset.mem_singleton.mp hxmem
      simpa [hxq] using hqGrade
  have hIndicator : (∑ x ∈ S.erase p, if x = q then (1 : ℕ) else 0) ≤ 1 := by
    have heq : (∑ x ∈ S.erase p, if x = q then (1 : ℕ) else 0) =
        (if q ∈ S.erase p then 1 else 0) := by simp
    rw [heq]
    split_ifs <;> omega
  have hRestSum : (∑ x ∈ S.erase p, bareDegree G x) ≤ 7 * (S.erase p).card + 1 := by
    calc
      _ ≤ ∑ x ∈ S.erase p, (7 + if x = q then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        exact hRestGrade x hx
      _ = 7 * (S.erase p).card + (∑ x ∈ S.erase p, if x = q then 1 else 0) := by
        simp [Finset.sum_add_distrib, Nat.mul_comm]
      _ ≤ 7 * (S.erase p).card + 1 := Nat.add_le_add_left hIndicator _
  have hpS : p ∈ S := mem_inter.mpr ⟨hpJ, hpH⟩
  have hSum : (∑ x ∈ S.erase p, bareDegree G x) + bareDegree G p =
      ∑ x ∈ S, bareDegree G x := sum_erase_add S (bareDegree G) hpS
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 10 + 7 * (S.card - 1) + 1 := by
    calc
      _ = (∑ x ∈ S.erase p, bareDegree G x) + bareDegree G p := hSum.symm
      _ ≤ (7 * (S.erase p).card + 1) + 10 := by have hp := hRestSum; rw [hp10]; omega
      _ = 10 + 7 * (S.card - 1) + 1 := by rw [card_erase_of_mem hpS]; omega
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 82 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ S, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    have hJS : J \ S = J \ H := by
      ext x
      simp [S, and_comm]
    rw [hJS] at hSplit
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
      _ ≤ 5 * (J \ H).card + (10 + 7 * (S.card - 1) + 1) := add_le_add hLowSum hHighSum
      _ ≤ 82 := by omega
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve
    ctx.fourFree ctx.no14 hJInd hLocal hJ12
  change 84 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hTotalContacts : 4 ≤ bareContacts G J v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
    have hpBareV : Bare G p v := hpv
    have hpInHigh : p ∈ S.filter (Bare G v) := mem_filter.mpr ⟨hpS, terminal_bare_symm_width12 hpBareV⟩
    have hPos : 0 < bareContacts G S v := by
      change 0 < (S.filter (Bare G v)).card
      exact card_pos.mpr ⟨p, hpInHigh⟩
    have hHigh : 1 ≤ bareContacts G S v := by omega
    calc
      4 = 3 + 1 := by omega
      _ ≤ bareContacts G (J \ H) v + bareContacts G S v := Nat.add_le_add hRetained hHigh
      _ = bareContacts G J v := hPart
  have hExcess : 2 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hTerm : 2 ≤ bareContacts G J v - 2 := by omega
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    exact hTerm.trans hOne
  have hRawLower : 86 ≤ ∑ x ∈ J, bareDegree G x := by rw [hRaw]; omega
  omega






open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_dropped_p_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hJHigh : (J ∩ H).card ≤ 9) (hpNotJ : p ∉ J) (hv : v ∉ J)
    (hRetained : 4 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Y := H \ X
  let S := J ∩ H
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade : ∀ x ∈ X, bareDegree G x ≤ 9 := by
    intro x hx
    exact hBudget.2.2 (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega)) x hx
  have hXHighContacts (x : Fin 67) (hx : x ∈ X) : bareContacts G H x ≤ 2 := by
    let N := H.filter (Bare G x)
    have hNsub : N ⊆ Y := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hyAdj := (mem_filter.mp hy).2
      have hyNotX : y ∉ X := by
        intro hyX
        exact hI (mem_inter.mp hx).1 (mem_inter.mp hyX).1 hyAdj.1.ne hyAdj.1
      exact mem_sdiff.mpr ⟨hyH, hyNotX⟩
    have hYcard : Y.card = 2 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hWidth] at h
      simpa [Y, hH] using h
    calc
      bareContacts G H x = N.card := rfl
      _ ≤ Y.card := card_le_card hNsub
      _ = 2 := hYcard
  have hXGrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 8 := by
    have hxH := (mem_inter.mp hx).2
    have hRow : bareDegree G x = bareContacts G H x + spokes G H x := by
      obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
      rw [hEq] at hCut
      omega
    have hsp := hSp x hxH
    have hc := hXHighContacts x hx
    by_contra! h
    have hcases : bareDegree G x = 9 ∨ bareDegree G x = 12 := by omega
    rcases hcases with h9 | h10
    · have hc7 : spokes G H x = 7 := by rw [hRow] at h9; omega
      exact hNoA x hxH h9 hc7
    · have hSelected := hSelectedGrade x hx
      omega
  have hqExists : ∃ q, Y.erase p = {q} := by
    have hpNotX : p ∉ X := by
      intro hpX
      have hb := hSelectedGrade p hpX
      omega
    have hYcard : Y.card = 2 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hWidth] at h
      simpa [Y, hH] using h
    have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
    have hErase : (Y.erase p).card = 1 := by simp [hpY, hYcard]
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hErase
    exact ⟨q, hq⟩
  obtain ⟨q, hqSet⟩ := hqExists
  have hqErase : q ∈ Y.erase p := by rw [hqSet]; simp
  have hqGrade : bareDegree G q ≤ 8 :=
    rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_other_omitted_grade_le_eight
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 q hqErase
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hHighCard : S.card ≤ 9 := by simpa [S] using hJHigh
  have hCard : (J \ H).card + S.card = 12 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ12] using h
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card := by
    calc
      _ ≤ ∑ x ∈ S, (8 : ℕ) := by
        apply sum_le_sum
        intro x hx
        have hxJ : x ∈ J := (mem_inter.mp hx).1
        by_cases hxX : x ∈ X
        · exact hXGrade x hxX
        · have hxH : x ∈ H := (mem_inter.mp hx).2
          have hxY : x ∈ Y := mem_sdiff.mpr ⟨hxH, hxX⟩
          have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨by intro h; subst x; exact hpNotJ hxJ, hxY⟩
          have hxq : x = q := by
            have hxmem : x ∈ ({q} : Finset (Fin 67)) := by rw [← hqSet]; exact hxErase
            exact Finset.mem_singleton.mp hxmem
          simpa [hxq] using hqGrade
      _ = 8 * S.card := by simp [Nat.mul_comm]
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 87 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ S, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    have hJS : J \ S = J \ H := by
      ext x
      simp [S, and_comm]
    rw [hJS] at hSplit
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
      _ ≤ 5 * (J \ H).card + 8 * S.card := add_le_add hLowSum hHighSum
      _ ≤ 87 := by omega
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve
    ctx.fourFree ctx.no14 hJInd hLocal hJ12
  change 84 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hExcess : 2 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G S v = bareContacts G J v at hPart
    have hLow : 4 ≤ bareContacts G J v := by omega
    have hTerm : 2 ≤ bareContacts G J v - 2 := by omega
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
    exact hTerm.trans hOne
  have hRawLower : 86 ≤ ∑ x ∈ J, bareDegree G x := by rw [hRaw]; omega
  have hRawSplit : (∑ x ∈ J, bareDegree G x) =
      (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := by
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    have hJS : J \ S = J \ H := by
      ext x
      simp [S, and_comm]
    change (∑ x ∈ J \ S, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    rw [hJS] at hSplit
    exact hSplit.symm
  have hRawBound : (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + 8 * S.card := by
    rw [hRawSplit]
    exact add_le_add hLowSum hHighSum
  have hSCard : S.card = 9 := by omega
  have hHighLower : 71 ≤ ∑ x ∈ S, bareDegree G x := by
    rw [hRawSplit] at hRawLower
    have hLow := hLowSum
    rw [hSCard] at hCard
    omega
  let K := X.filter (fun x => spokes G H x < 7)
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let R := X.filter (Bare G p)
  have hProfile := rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4
  rcases hProfile with ⟨hRcard, hKcard, hZcard, hRsubset, hqNo⟩
  have hKZdisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hk := (mem_filter.mp hxK).2
    have hz' := (mem_filter.mp hxZ).2.2
    omega
  have hEcard : (K ∪ Z).card = 6 := by
    rw [card_union_of_disjoint hKZdisj, hKcard, hZcard]
  have hRsub : R ⊆ K ∪ Z := by
    intro x hx
    have hxX := (mem_filter.mp hx).1
    exact hRsubset x (by simpa [X] using hxX) (mem_filter.mp hx).2
  have hRE : R = K ∪ Z :=
    Finset.eq_of_subset_of_card_le hRsub (by rw [hEcard, hRcard])
  have hOmitted : ∃ q, Y.erase p = {q} := by
    have hpNotX : p ∉ X := by
      intro hpX
      have hb := hSelectedGrade p hpX
      omega
    have hYcard : Y.card = 2 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hWidth] at h
      simpa [Y, hH] using h
    have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
    have hErase : (Y.erase p).card = 1 := by simp [hpY, hYcard]
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hErase
    exact ⟨q, hq⟩
  obtain ⟨q, hqSet⟩ := hOmitted
  have hqErase : q ∈ Y.erase p := by rw [hqSet]; simp
  have hqGrade : bareDegree G q ≤ 8 :=
    rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_other_omitted_grade_le_eight
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 q hqErase
  have hGradeLe8 (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 := by
    have hxJ : x ∈ J := (mem_inter.mp hx).1
    by_cases hxX : x ∈ X
    · exact hXGrade x hxX
    · have hxH : x ∈ H := (mem_inter.mp hx).2
      have hxY : x ∈ Y := mem_sdiff.mpr ⟨hxH, hxX⟩
      have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨by intro h; subst x; exact hpNotJ hxJ, hxY⟩
      have hxq : x = q := by
        have hxmem : x ∈ ({q} : Finset (Fin 67)) := by rw [← hqSet]; exact hxErase
        exact Finset.mem_singleton.mp hxmem
      simpa [hxq] using hqGrade
  have hGradeEightSubset : S.filter (fun x => bareDegree G x = 8) ⊆ (K ∪ Z) ∪ {q} := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hx8 := (mem_filter.mp hx).2
    have hxJ : x ∈ J := (mem_inter.mp hxS).1
    by_cases hxX : x ∈ X
    · have hsp := hSp x (mem_inter.mp hxS).2
      by_cases hlt : spokes G H x < 7
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (mem_filter.mpr ⟨hxX, hlt⟩))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (mem_filter.mpr ⟨hxX, hx8, by omega⟩))))
    · have hxY : x ∈ Y := mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, hxX⟩
      have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨by intro h; subst x; exact hpNotJ hxJ, hxY⟩
      have hxq : x = q := by
        have hxmem : x ∈ ({q} : Finset (Fin 67)) := by rw [← hqSet]; exact hxErase
        exact Finset.mem_singleton.mp hxmem
      subst x
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
  have hEightCard : (S.filter (fun x => bareDegree G x = 8)).card ≤ 7 := by
    calc
      _ ≤ ((K ∪ Z) ∪ {q}).card := card_le_card hGradeEightSubset
      _ ≤ 6 + 1 := by
        calc
          _ ≤ (K ∪ Z).card + ({q} : Finset (Fin 67)).card := card_union_le _ _
          _ = 6 + 1 := by simp [hEcard]
      _ = 7 := by omega
  have hHighUpper : (∑ x ∈ S, bareDegree G x) ≤ 7 * S.card + 7 := by
    calc
      _ ≤ ∑ x ∈ S, (7 + if bareDegree G x = 8 then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have hg := hGradeLe8 x hx
        by_cases he : bareDegree G x = 8 <;> simp [he] <;> omega
      _ = 7 * S.card + (S.filter (fun x => bareDegree G x = 8)).card := by
        rw [sum_add_distrib]
        simp only [sum_const, nsmul_eq_mul, mul_one]
        rw [← sum_filter]
        simp [Nat.mul_comm]
      _ ≤ 7 * S.card + 7 := Nat.add_le_add_left hEightCard _
  have hContradiction : 71 ≤ 70 := by rw [hSCard] at hHighUpper; omega
  omega




open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_dropped_p_saturation_at_five
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hJHigh : (J ∩ H).card ≤ 9) (hpNotJ : p ∉ J) (hv : v ∉ J)
    (hRetained : 5 ≤ bareContacts G (J \ H) v) :
      (∑ x ∈ J, bareDegree G x) = 87 ∧ effective G J = 84 ∧
        (∑ x ∈ univ \ J, (bareContacts G J x - 2)) = 3 ∧
        (J ∩ H).card = 9 ∧ (∑ x ∈ J ∩ H, bareDegree G x) = 72 ∧
        (∑ x ∈ J \ H, bareDegree G x) = 15 ∧
        (∀ x ∈ J ∩ H, bareDegree G x = 8) ∧
        (∀ x ∈ J \ H, bareDegree G x = 5) := by
  let X := I ∩ H
  let Y := H \ X
  let S := J ∩ H
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade : ∀ x ∈ X, bareDegree G x ≤ 9 := by
    intro x hx
    exact hBudget.2.2 (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega)) x hx
  have hXHighContacts (x : Fin 67) (hx : x ∈ X) : bareContacts G H x ≤ 2 := by
    let N := H.filter (Bare G x)
    have hNsub : N ⊆ Y := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hyAdj := (mem_filter.mp hy).2
      have hyNotX : y ∉ X := by
        intro hyX
        exact hI (mem_inter.mp hx).1 (mem_inter.mp hyX).1 hyAdj.1.ne hyAdj.1
      exact mem_sdiff.mpr ⟨hyH, hyNotX⟩
    have hYcard : Y.card = 2 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hWidth] at h
      simpa [Y, hH] using h
    calc
      bareContacts G H x = N.card := rfl
      _ ≤ Y.card := card_le_card hNsub
      _ = 2 := hYcard
  have hXGrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 8 := by
    have hxH := (mem_inter.mp hx).2
    have hRow : bareDegree G x = bareContacts G H x + spokes G H x := by
      obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
      rw [hEq] at hCut
      omega
    have hsp := hSp x hxH
    have hc := hXHighContacts x hx
    by_contra! h
    have hcases : bareDegree G x = 9 ∨ bareDegree G x = 12 := by omega
    rcases hcases with h9 | h10
    · have hc7 : spokes G H x = 7 := by rw [hRow] at h9; omega
      exact hNoA x hxH h9 hc7
    · have hSelected := hSelectedGrade x hx
      omega
  have hqExists : ∃ q, Y.erase p = {q} := by
    have hpNotX : p ∉ X := by
      intro hpX
      have hb := hSelectedGrade p hpX
      omega
    have hYcard : Y.card = 2 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hWidth] at h
      simpa [Y, hH] using h
    have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
    have hErase : (Y.erase p).card = 1 := by simp [hpY, hYcard]
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hErase
    exact ⟨q, hq⟩
  obtain ⟨q, hqSet⟩ := hqExists
  have hqErase : q ∈ Y.erase p := by rw [hqSet]; simp
  have hqGrade : bareDegree G q ≤ 8 :=
    rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_other_omitted_grade_le_eight
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 q hqErase
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hHighCard : S.card ≤ 9 := by simpa [S] using hJHigh
  have hCard : (J \ H).card + S.card = 12 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ12] using h
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card := by
    calc
      _ ≤ ∑ x ∈ S, (8 : ℕ) := by
        apply sum_le_sum
        intro x hx
        have hxJ : x ∈ J := (mem_inter.mp hx).1
        by_cases hxX : x ∈ X
        · exact hXGrade x hxX
        · have hxH : x ∈ H := (mem_inter.mp hx).2
          have hxY : x ∈ Y := mem_sdiff.mpr ⟨hxH, hxX⟩
          have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨by intro h; subst x; exact hpNotJ hxJ, hxY⟩
          have hxq : x = q := by
            have hxmem : x ∈ ({q} : Finset (Fin 67)) := by rw [← hqSet]; exact hxErase
            exact Finset.mem_singleton.mp hxmem
          simpa [hxq] using hqGrade
      _ = 8 * S.card := by simp [Nat.mul_comm]
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 87 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ S, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    have hJS : J \ S = J \ H := by
      ext x
      simp [S, and_comm]
    rw [hJS] at hSplit
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
      _ ≤ 5 * (J \ H).card + 8 * S.card := add_le_add hLowSum hHighSum
      _ ≤ 87 := by omega
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve
    ctx.fourFree ctx.no14 hJInd hLocal hJ12
  have hEffFloor := hFloor
  change 84 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hExcess : 3 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G S v = bareContacts G J v at hPart
    have hLow : 4 ≤ bareContacts G J v := by omega
    have hTerm : 3 ≤ bareContacts G J v - 2 := by omega
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
    exact hTerm.trans hOne
  have hRawLower : 87 ≤ ∑ x ∈ J, bareDegree G x := by rw [hRaw]; omega
  have hRawEq : (∑ x ∈ J, bareDegree G x) = 87 := by omega
  have hExpanded :
      (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
          (∑ x ∈ univ \ J, (bareContacts G J x - 2)) = 87 := by
    calc
      _ = ∑ x ∈ J, bareDegree G x := hRaw.symm
      _ = 87 := hRawEq
  have hEffBound : 84 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 := by
    simpa only [effective] using hEffFloor
  have hEffEq : effective G J = 84 := by
    change (∑ x ∈ univ \ J, min (bareContacts G J x) 2) = 84
    omega
  have hEffEqSum : (∑ x ∈ univ \ J, min (bareContacts G J x) 2) = 84 := by
    simpa only [effective] using hEffEq
  have hExEq : (∑ x ∈ univ \ J, (bareContacts G J x - 2)) = 3 := by
    omega
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ S, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
  have hJS : J \ S = J \ H := by
    ext x
    simp [S, and_comm]
  rw [hJS] at hSplit
  have hSCard : S.card = 9 := by omega
  have hLowEq : (∑ x ∈ J \ H, bareDegree G x) = 15 := by omega
  have hHighEq : (∑ x ∈ S, bareDegree G x) = 72 := by omega
  have hHighGradeLe (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxX : x ∈ X
    · exact hXGrade x hxX
    · have hxY : x ∈ Y := mem_sdiff.mpr ⟨hxH, hxX⟩
      have hxp : x ≠ p := by
        intro heq
        subst x
        exact hpNotJ (mem_inter.mp hx).1
      have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨hxp, hxY⟩
      have hxq : x = q := by
        have hxmem : x ∈ ({q} : Finset (Fin 67)) := by rw [← hqSet]; exact hxErase
        exact Finset.mem_singleton.mp hxmem
      simpa [hxq] using hqGrade
  have hAllHigh : ∀ x ∈ S, bareDegree G x = 8 := by
    intro x hx
    have hle := hHighGradeLe x hx
    by_contra hne
    have hlt : bareDegree G x ≤ 7 := by omega
    have hRest : (∑ y ∈ S.erase x, bareDegree G y) ≤ 8 * (S.erase x).card := by
      calc
        _ ≤ ∑ y ∈ S.erase x, (8 : ℕ) := by
          apply sum_le_sum
          intro y hy
          exact hHighGradeLe y (mem_erase.mp hy).2
        _ = 8 * (S.erase x).card := by simp [Nat.mul_comm]
    have hEraseCard : (S.erase x).card = 8 := by rw [card_erase_of_mem hx, hSCard]
    have hSum := sum_erase_add S (bareDegree G) hx
    omega
  have hAllLow : ∀ x ∈ J \ H, bareDegree G x = 5 := by
    intro x hx
    have hle := ctx.lowGrade x (mem_sdiff.mp hx).2
    by_contra hne
    have hlt : bareDegree G x ≤ 4 := by omega
    have hRest : (∑ y ∈ (J \ H).erase x, bareDegree G y) ≤
        5 * ((J \ H).erase x).card := by
      calc
        _ ≤ ∑ y ∈ (J \ H).erase x, (5 : ℕ) := by
          apply sum_le_sum
          intro y hy
          exact ctx.lowGrade y (mem_sdiff.mp (mem_erase.mp hy).2).2
        _ = 5 * ((J \ H).erase x).card := by simp [Nat.mul_comm]
    have hEraseCard : ((J \ H).erase x).card = 2 := by
      have hc := card_erase_of_mem hx
      rw [hc]
      have hLcard : (J \ H).card = 3 := by omega
      omega
    have hSum := sum_erase_add (J \ H) (bareDegree G) hx
    omega
  exact ⟨hRawEq, hEffEq, hExEq, hSCard, hHighEq, hLowEq, hAllHigh, hAllLow⟩

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_dropped_p_saturation_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hJHigh : (J ∩ H).card ≤ 9) (hpNotJ : p ∉ J) (hv : v ∉ J)
    (hRetained : 5 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Y := H \ X
  let S := J ∩ H
  let K := X.filter (fun x => spokes G H x < 7)
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let E := K ∪ Z
  have hSat := rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_dropped_p_saturation_at_five
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 hJInd hLocal hJ12 hJHigh hpNotJ hv hRetained
  rcases hSat with ⟨_, _, _, hS9, _, _, hAllHigh, _⟩
  have hS9' : S.card = 9 := by simpa [S] using hS9
  have hProfile := rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4
  rcases hProfile with ⟨_, hK2, hZ4, _, _⟩
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hk := (mem_filter.mp hxK).2
    have hz' := (mem_filter.mp hxZ).2.2
    omega
  have hE6 : E.card = 6 := by
    rw [card_union_of_disjoint hKZDisj, hK2, hZ4]
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hpNotX : p ∉ X := by
    intro hpX
    have hpGrade := hBudget.2.2 (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega)) p hpX
    omega
  have hY2 : Y.card = 2 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hWidth] at h
    simpa [Y, hH] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hYerase : (Y.erase p).card = 1 := by simp [hpY, hY2]
  obtain ⟨q, hqSet⟩ := Finset.card_eq_one.mp hYerase
  have hSub : S ⊆ E ∪ {q} := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    by_cases hxX : x ∈ X
    · have hxDeg := hAllHigh x hx
      by_cases hlt : spokes G H x < 7
      · have hxK : x ∈ K := mem_filter.mpr ⟨hxX, hlt⟩
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hxK)))
      · have hxSp := hSp x hxH
        have hxZ : x ∈ Z := mem_filter.mpr ⟨hxX, hxDeg, by omega⟩
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hxZ)))
    · have hxY : x ∈ Y := mem_sdiff.mpr ⟨hxH, hxX⟩
      have hxp : x ≠ p := by
        intro heq
        subst x
        exact hpNotJ hxJ
      have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨hxp, hxY⟩
      have hxq : x = q := by
        have hxmem : x ∈ ({q} : Finset (Fin 67)) := by rw [← hqSet]; exact hxErase
        exact Finset.mem_singleton.mp hxmem
      exact mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hxq))
  have hSle : S.card ≤ 7 := by
    calc
      S.card ≤ (E ∪ {q}).card := card_le_card hSub
      _ ≤ E.card + ({q} : Finset (Fin 67)).card := card_union_le _ _
      _ = 7 := by rw [hE6]; simp
  omega


end Erdos151.Order67

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_retained_p_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_dropped_p_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_dropped_p_saturation_at_five
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_dropped_p_saturation_impossible
