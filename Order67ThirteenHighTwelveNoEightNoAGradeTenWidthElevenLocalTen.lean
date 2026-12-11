import Order67ThirteenHighTwelveNoEightNoAGradeTenLargeZ

/-! Local nine terminals at a width-eleven, four-spoke hub. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)

private theorem terminal_bare_symm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzx, hzy⟩
  exact h.2 ⟨z, hzy, hzx⟩

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_nine_impossible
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
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ9 : J.card = 9)
    (hJHigh : (J ∩ H).card ≤ 3) (hvNotJ : v ∉ J)
    (hRetained : 6 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Y := H \ X
  let S := J ∩ H
  have hYCard : Y.card = 2 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hWidth] at h
    simpa [Y, hH] using h
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega))
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := hSelectedGrade p hpX
    omega
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hYeraseCard : (Y.erase p).card = 1 := by simp [hpY, hYCard]
  obtain ⟨q, hqSet⟩ := Finset.card_eq_one.mp hYeraseCard
  have hqErase : q ∈ Y.erase p := by rw [hqSet]; simp
  have hqY : q ∈ Y := (mem_erase.mp hqErase).2
  have hqGrade : bareDegree G q ≤ 8 :=
    rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_other_omitted_grade_le_eight
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 q hqErase
  have hXContacts (x : Fin 67) (hxX : x ∈ X) : bareContacts G H x ≤ 2 := by
    let N := H.filter (Bare G x)
    have hNsub : N ⊆ Y := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hyAdj := (mem_filter.mp hy).2.1
      have hyNotX : y ∉ X := by
        intro hyX
        exact hI (mem_inter.mp hxX).1 (mem_inter.mp hyX).1 hyAdj.ne hyAdj
      exact mem_sdiff.mpr ⟨hyH, hyNotX⟩
    have hNcard : N.card ≤ 2 := by
      calc
        N.card ≤ Y.card := card_le_card hNsub
        _ = 2 := hYCard
    change (H.filter (Bare G x)).card ≤ 2
    simpa [N] using hNcard
  have hXGrade (x : Fin 67) (hxX : x ∈ X) : bareDegree G x ≤ 8 := by
    have hxH := (mem_inter.mp hxX).2
    have hRow : bareContacts G H x + spokes G H x = bareDegree G x := by
      have hCut := (bare_row_cut (G := G) (H := H) x).1
      have hEq := (bare_row_cut (G := G) (H := H) x).2
      rw [← hEq]
      exact hCut
    have hSpoke := hSp x hxH
    have hContacts := hXContacts x hxX
    have hGrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    by_contra! hb
    have hCases : bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
    rcases hCases with h9 | h10
    · have hc7 : spokes G H x = 7 := by omega
      exact hNoA x hxH h9 hc7
    · omega
  have hOtherHighGrade (x : Fin 67) (hxH : x ∈ H) (hxp : x ≠ p) :
      bareDegree G x ≤ 8 := by
    by_cases hxX : x ∈ X
    · exact hXGrade x hxX
    · have hxY : x ∈ Y := mem_sdiff.mpr ⟨hxH, hxX⟩
      have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨hxp, hxY⟩
      have hxq : x = q := by
        have hxmem : x ∈ ({q} : Finset (Fin 67)) := by rw [← hqSet]; exact hxErase
        exact Finset.mem_singleton.mp hxmem
      simpa [hxq] using hqGrade
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hCard : (J \ H).card + S.card = 9 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ9] using h
  have hSCard : S.card ≤ 3 := by simpa [S] using hJHigh
  have hRawNoP : p ∉ S → (∑ x ∈ J, bareDegree G x) ≤ 54 := by
    intro hpNotS
    have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card := by
      calc
        _ ≤ ∑ x ∈ S, (8 : ℕ) := by
          apply sum_le_sum
          intro x hxS
          exact hOtherHighGrade x (mem_inter.mp hxS).2 (by
            intro hxp
            subst x
            exact hpNotS hxS)
        _ = 8 * S.card := by simp [Nat.mul_comm]
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ S, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    have hJS : J \ S = J \ H := by
      ext x
      simp [S, and_left_comm, and_comm]
    rw [hJS] at hSplit
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
      _ ≤ 5 * (J \ H).card + 8 * S.card := add_le_add hLowSum hHighSum
      _ ≤ 54 := by omega
  have hRawYesP : p ∈ S → (∑ x ∈ J, bareDegree G x) ≤ 56 := by
    intro hpS
    have hRestGrade (x : Fin 67) (hx : x ∈ S.erase p) : bareDegree G x ≤ 8 := by
      have hxS := (mem_erase.mp hx).2
      have hxH := (mem_inter.mp hxS).2
      have hxp : x ≠ p := (mem_erase.mp hx).1
      exact hOtherHighGrade x hxH hxp
    have hRestSum : (∑ x ∈ S.erase p, bareDegree G x) ≤ 8 * (S.erase p).card := by
      calc
        _ ≤ ∑ x ∈ S.erase p, (8 : ℕ) := by
          apply sum_le_sum
          intro x hx
          exact hRestGrade x hx
        _ = 8 * (S.erase p).card := by simp [Nat.mul_comm]
    have hSum : (∑ x ∈ S.erase p, bareDegree G x) + bareDegree G p =
        ∑ x ∈ S, bareDegree G x := sum_erase_add S (bareDegree G) hpS
    have hEraseCard : (S.erase p).card = S.card - 1 := by
      exact card_erase_of_mem hpS
    have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 10 + 8 * (S.card - 1) := by
      calc
        _ = (∑ x ∈ S.erase p, bareDegree G x) + bareDegree G p := hSum.symm
        _ ≤ 8 * (S.erase p).card + 10 := add_le_add hRestSum (by rw [hp10])
        _ = 10 + 8 * (S.card - 1) := by rw [hEraseCard]; omega
    have hSplitJ := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ S, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplitJ
    have hJS : J \ S = J \ H := by
      ext x
      simp [S, and_left_comm, and_comm]
    rw [hJS] at hSplitJ
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplitJ.symm
      _ ≤ 5 * (J \ H).card + (10 + 8 * (S.card - 1)) := add_le_add hLowSum hHighSum
      _ ≤ 56 := by omega
  have hFloor : 52 ≤ effective G J :=
    effective_floor_at_local_nine ctx.fourFree ctx.no14 hJInd hLocal hJ9
  change 52 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hJContacts : 6 ≤ bareContacts G J v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
    omega
  have hJContactsP : p ∈ S → 7 ≤ bareContacts G J v := by
    intro hpS
    have hpBareV := terminal_bare_symm hpv
    have hpMem : p ∈ S.filter (Bare G v) := mem_filter.mpr ⟨hpS, hpBareV⟩
    have hHighPos : 0 < bareContacts G S v := by
      change 0 < (S.filter (Bare G v)).card
      exact card_pos.mpr ⟨p, hpMem⟩
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G S v = bareContacts G J v at hPart
    omega
  have hExNoP : 4 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hTerm : 4 ≤ bareContacts G J v - 2 := by omega
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    exact hTerm.trans hOne
  have hExYesP : p ∈ S → 5 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    intro hpS
    have hTotal := hJContactsP hpS
    have hTerm : 5 ≤ bareContacts G J v - 2 := by omega
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    exact hTerm.trans hOne
  by_cases hpS : p ∈ S
  · have hEx := hExYesP hpS
    have hRawLower : 57 ≤ ∑ x ∈ J, bareDegree G x := by omega
    have hUpper := hRawYesP hpS
    omega
  · have hRawLower : 56 ≤ ∑ x ∈ J, bareDegree G x := by omega
    have hUpper := hRawNoP hpS
    omega

end Erdos151.Order67

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_nine_impossible

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_ten_impossible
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
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ10 : J.card = 10)
    (hJHigh : (J ∩ H).card ≤ 5) (hpJ : p ∈ J) (hvNotJ : v ∉ J)
    (hRetained : 5 ≤ bareContacts G (J \ H) v) : False := by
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
    have hcases : bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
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
  have hHighCard : S.card ≤ 5 := by simpa [S] using hJHigh
  have hLowCard : (J \ H).card + S.card = 10 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ10] using h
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
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 64 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ S, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    have hJS : J \ S = J \ H := by
      ext x
      simp [S, and_comm]
    rw [hJS] at hSplit
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
      _ ≤ 5 * (J \ H).card + (10 + 7 * (S.card - 1) + 1) := add_le_add hLowSum hHighSum
      _ ≤ 64 := by omega
  have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten
    ctx.fourFree ctx.no14 hJInd hLocal hJ10
  change 63 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hTotalContacts : 6 ≤ bareContacts G J v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
    have hpBareV : Bare G p v := hpv
    have hpInHigh : p ∈ S.filter (Bare G v) := mem_filter.mpr ⟨hpS, terminal_bare_symm hpBareV⟩
    have hPos : 0 < bareContacts G S v := by
      change 0 < (S.filter (Bare G v)).card
      exact card_pos.mpr ⟨p, hpInHigh⟩
    have hHigh : 1 ≤ bareContacts G S v := by omega
    calc
      6 = 5 + 1 := by omega
      _ ≤ bareContacts G (J \ H) v + bareContacts G S v := Nat.add_le_add hRetained hHigh
      _ = bareContacts G J v := hPart
  have hExcess : 4 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hTerm : 4 ≤ bareContacts G J v - 2 := by omega
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    exact hTerm.trans hOne
  have hRawLower : 67 ≤ ∑ x ∈ J, bareDegree G x := by rw [hRaw]; omega
  omega

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_ten_dropped_p_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ10 : J.card = 10)
    (hJHigh : (J ∩ H).card ≤ 5) (hpNotJ : p ∉ J) (hv : v ∉ J)
    (hRetained : 5 ≤ bareContacts G (J \ H) v) : False := by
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
    have hcases : bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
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
  have hHighCard : S.card ≤ 5 := by simpa [S] using hJHigh
  have hCard : (J \ H).card + S.card = 10 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ10] using h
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
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 65 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ S, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    have hJS : J \ S = J \ H := by
      ext x
      simp [S, and_comm]
    rw [hJS] at hSplit
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
      _ ≤ 5 * (J \ H).card + 8 * S.card := add_le_add hLowSum hHighSum
      _ ≤ 65 := by omega
  have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten
    ctx.fourFree ctx.no14 hJInd hLocal hJ10
  change 63 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hExcess : 3 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G S v = bareContacts G J v at hPart
    have hLow : 5 ≤ bareContacts G J v := by omega
    have hTerm : 3 ≤ bareContacts G J v - 2 := by omega
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
    exact hTerm.trans hOne
  have hRawLower : 66 ≤ ∑ x ∈ J, bareDegree G x := by rw [hRaw]; omega
  omega

end Erdos151.Order67

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_ten_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_ten_dropped_p_impossible
