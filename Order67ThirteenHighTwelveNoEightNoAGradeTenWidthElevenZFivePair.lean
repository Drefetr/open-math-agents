import Order67ThirteenHighTwelveNoEightNoAGradeTenLargeZ

/-! At width eleven and z at most five, two adjacent omitted degree-ten highs overfill the available high neighborhood. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

private theorem width_eleven_pair_bare_symm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzx, hzy⟩
  exact h.2 ⟨z, hzy, hzx⟩

open Classical in
theorem rank_twelve_no_eight_noA_width_eleven_z_five_adjacent_grade_tens_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hq10 : bareDegree G q = 10) (hpq : Bare G p q) : False := by
  let X := I ∩ H
  let Y := H \ X
  let K := X.filter (fun v => spokes G H v < 7)
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let Np := H.filter (Bare G p)
  let Nq := H.filter (Bare G q)
  have hSelectedGrade := (rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12).2.2
    (by simpa [X, hWidth] using (show 9 ≤ 11 by omega))
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := hSelectedGrade p hpX
    omega
  have hqNotX : q ∉ X := by
    intro hqX
    have hb := hSelectedGrade q hqX
    omega
  have hYCard : Y.card = 2 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hWidth] at h
    simpa [Y, hH] using h
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 :=
    by simpa [X] using rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKCard : K.card ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hSum : (∑ v ∈ K, (1 : ℕ)) ≤ ∑ v ∈ X, (7 - spokes G H v) := by
      have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hSub
      have hPart : (∑ v ∈ X, (7 - spokes G H v)) =
          (∑ v ∈ K, (7 - spokes G H v)) + (∑ v ∈ X \ K, (7 - spokes G H v)) := by
        have hs := hSplit
        simpa [add_comm] using hs.symm
      calc
        _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
          apply sum_le_sum
          intro v hv
          have hlt := (mem_filter.mp hv).2
          have hs := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
          omega
        _ ≤ ∑ v ∈ X, (7 - spokes G H v) := by rw [hPart]; omega
    calc
      K.card = ∑ v ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ X, (7 - spokes G H v) := hSum
      _ ≤ 2 := hDef
  have hZCard : Z.card ≤ 5 := by simpa [X, Z] using hz
  have hRegular (x : Fin 67) (hxX : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hxX).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hs := hSp x hxH
      omega
    have hb : bareDegree G x ≤ 10 := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hb7 : bareDegree G x ≤ 7 := by
      by_contra! hgt
      have hcases : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hcases with h8 | h9 | h10
      · exact hxZ (mem_filter.mpr ⟨hxX, h8, hsp7⟩)
      · exact hNoA x hxH h9 hsp7
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hxH h10
        omega
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hNeighborUnion : Np ∪ Nq ⊆ Y ∪ (K ∪ Z) := by
    intro x hx
    rcases mem_union.mp hx with hpx | hqx
    · have hxH := (mem_filter.mp hpx).1
      by_cases hxX : x ∈ X
      · by_cases hxK : x ∈ K
        · exact mem_union_right _ (mem_union_left _ hxK)
        · by_cases hxZ : x ∈ Z
          · exact mem_union_right _ (mem_union_right _ hxZ)
          · have hzero := hRegular x hxX hxK hxZ
            have hxRow : p ∈ H.filter (Bare G x) :=
              mem_filter.mpr ⟨hpH, width_eleven_pair_bare_symm (mem_filter.mp hpx).2⟩
            have hpos : 0 < bareContacts G H x := by
              change 0 < (H.filter (Bare G x)).card
              exact card_pos.mpr ⟨p, hxRow⟩
            omega
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hxH, hxX⟩)
    · have hxH := (mem_filter.mp hqx).1
      by_cases hxX : x ∈ X
      · by_cases hxK : x ∈ K
        · exact mem_union_right _ (mem_union_left _ hxK)
        · by_cases hxZ : x ∈ Z
          · exact mem_union_right _ (mem_union_right _ hxZ)
          · have hzero := hRegular x hxX hxK hxZ
            have hxRow : q ∈ H.filter (Bare G x) :=
              mem_filter.mpr ⟨hqH, width_eleven_pair_bare_symm (mem_filter.mp hqx).2⟩
            have hpos : 0 < bareContacts G H x := by
              change 0 < (H.filter (Bare G x)).card
              exact card_pos.mpr ⟨q, hxRow⟩
            omega
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hxH, hxX⟩)
  have hNDisj : Disjoint Np Nq := by
    apply Finset.disjoint_left.mpr
    intro w hwp hwq
    exact hpq.2 ⟨w,
      (width_eleven_pair_bare_symm (mem_filter.mp hwp).2).1,
      (width_eleven_pair_bare_symm (mem_filter.mp hwq).2).1⟩
  have hCap : (Np ∪ Nq).card ≤ 9 := by
    calc
      _ ≤ (Y ∪ (K ∪ Z)).card := card_le_card hNeighborUnion
      _ ≤ Y.card + K.card + Z.card := by
        calc
          _ ≤ Y.card + (K ∪ Z).card := card_union_le _ _
          _ ≤ Y.card + K.card + Z.card := by
            have h := card_union_le K Z
            omega
      _ ≤ 9 := by omega
  have hPcontacts : 5 ≤ bareContacts G H p := by
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hpH hp10
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hQcontacts : 5 ≤ bareContacts G H q := by
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hqH hq10
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) q
    rw [hEq] at hCut
    omega
  have hRows : Np.card + Nq.card = (Np ∪ Nq).card := (card_union_of_disjoint hNDisj).symm
  have hCounts : Np.card = bareContacts G H p ∧ Nq.card = bareContacts G H q := ⟨rfl, rfl⟩
  omega

end Erdos151.Order67

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_width_eleven_z_five_adjacent_grade_tens_impossible
