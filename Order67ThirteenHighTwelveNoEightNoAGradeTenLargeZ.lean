import Order67ThirteenHighTwelveNoEightNoAGradeTenMaximumSupport
import Order67ThirteenHighTwelveNoEightNoAGradeTenWidthNineProbe

/-! A first large-`z` crossing exclusion for a ten-high pair. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

private theorem rank_twelve_no_eight_noA_large_z_bare_symm
    {G : SimpleGraph (Fin 67)} {x y : Fin 67} (h : Bare G x y) : Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzx, hzy⟩
  exact h.2 ⟨z, hzy, hzx⟩

open Classical in
theorem rank_twelve_no_eight_noA_large_z_adjacent_grade_tens_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : 10 ≤ (I ∩ H).card)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hq10 : bareDegree G q = 10) (hpq : Bare G p q) : False := by
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let Y := H \ X
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hz4 : Z.card ≤ 4 := by simpa [X, Z] using hz
  have ht10 : 10 ≤ X.card := by simpa [X] using hWidth
  have hSelectedGrade := hBudget.2.2 (by omega : 9 ≤ X.card)
  have hpNotX : p ∉ X := by
    intro hpX
    have h := hSelectedGrade p hpX
    omega
  have hqNotX : q ∉ X := by
    intro hqX
    have h := hSelectedGrade q hqX
    omega
  have hYCard : Y.card = 13 - X.card := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    simpa [Y, hH] using h
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKCard : K.card ≤ 2 := by
    have hKSub : K ⊆ X := filter_subset _ _
    have hKSum : (∑ v ∈ K, (7 - spokes G H v)) ≤
        ∑ v ∈ X, (7 - spokes G H v) := by
      have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hKSub
      omega
    calc
      K.card = ∑ v ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        have hlt := (mem_filter.mp hv).2
        have hle := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
        omega
      _ ≤ ∑ v ∈ X, (7 - spokes G H v) := hKSum
      _ ≤ 2 := hDef
  have hRegularNoEdge (x : Fin 67) (hx : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hx).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hx, hlt⟩)
      have hs := hSp x hxH
      omega
    have hgrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hb7 : bareDegree G x ≤ 7 := by
      by_contra! hb
      have hcases : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hcases with hb8 | hb9 | hb10
      · exact hxZ (mem_filter.mpr ⟨hx, hb8, hsp7⟩)
      · exact hNoA x hxH hb9 hsp7
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five
          ctx hH hAlpha hSp hxH hb10
        omega
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  let Np := H.filter (Bare G p)
  let Nq := H.filter (Bare G q)
  have hNDisj : Disjoint Np Nq := by
    apply Finset.disjoint_left.mpr
    intro w hwp hwq
    exact hpq.2 ⟨w,
      (rank_twelve_no_eight_noA_large_z_bare_symm (mem_filter.mp hwp).2).1,
      (rank_twelve_no_eight_noA_large_z_bare_symm (mem_filter.mp hwq).2).1⟩
  have hNSub : Np ∪ Nq ⊆ Y ∪ (K ∪ Z) := by
    intro w hw
    rcases mem_union.mp hw with hwp | hwq
    · have hwH := (mem_filter.mp hwp).1
      by_cases hwX : w ∈ X
      · by_cases hwK : w ∈ K
        · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl hwK)))
        · by_cases hwZ : w ∈ Z
          · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr hwZ)))
          · have hzero := hRegularNoEdge w hwX hwK hwZ
            have hwRow : p ∈ H.filter (Bare G w) :=
              mem_filter.mpr ⟨hpH, rank_twelve_no_eight_noA_large_z_bare_symm
                (mem_filter.mp hwp).2⟩
            have hpos : 0 < bareContacts G H w := by
              change 0 < (H.filter (Bare G w)).card
              exact card_pos.mpr ⟨p, hwRow⟩
            omega
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hwH, hwX⟩))
    · have hwH := (mem_filter.mp hwq).1
      by_cases hwX : w ∈ X
      · by_cases hwK : w ∈ K
        · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl hwK)))
        · by_cases hwZ : w ∈ Z
          · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr hwZ)))
          · have hzero := hRegularNoEdge w hwX hwK hwZ
            have hwRow : q ∈ H.filter (Bare G w) :=
              mem_filter.mpr ⟨hqH, rank_twelve_no_eight_noA_large_z_bare_symm
                (mem_filter.mp hwq).2⟩
            have hpos : 0 < bareContacts G H w := by
              change 0 < (H.filter (Bare G w)).card
              exact card_pos.mpr ⟨q, hwRow⟩
            omega
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hwH, hwX⟩))
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hlt := (mem_filter.mp hxK).2
    have heq := (mem_filter.mp hxZ).2.2
    omega
  have hCardCap : (Np ∪ Nq).card ≤ 13 - X.card + K.card + Z.card := by
    calc
      _ ≤ (Y ∪ (K ∪ Z)).card := card_le_card hNSub
      _ ≤ Y.card + (K ∪ Z).card := card_union_le _ _
      _ ≤ Y.card + K.card + Z.card := by
        have h := card_union_le K Z
        omega
      _ = 13 - X.card + K.card + Z.card := by rw [hYCard]
  have hRows : Np.card + Nq.card = (Np ∪ Nq).card := (card_union_of_disjoint hNDisj).symm
  have hPdegree : 5 ≤ bareContacts G H p := by
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hpH hp10
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hQdegree : 5 ≤ bareContacts G H q := by
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hqH hq10
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) q
    rw [hEq] at hCut
    omega
  have hRowsEq : Np.card + Nq.card = bareContacts G H p + bareContacts G H q := by
    rfl
  have hBound : bareContacts G H p + bareContacts G H q ≤ 13 - X.card + K.card + Z.card := by
    calc
      _ = Np.card + Nq.card := hRowsEq.symm
      _ = (Np ∪ Nq).card := hRows
      _ ≤ 13 - X.card + K.card + Z.card := hCardCap
  omega

open Classical in
theorem rank_twelve_no_eight_noA_large_z_excludes_grade_ten_P
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : 10 ≤ (I ∩ H).card)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4) :
    ∀ p ∈ H, bareDegree G p = 10 → spokes G H p ≠ 5 := by
  intro p hpH hp10 hp5
  obtain ⟨q, hqH, hq10, hpq⟩ := rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
    ctx hH hAlpha hSp hNoA hpH hp10 hp5
  exact rank_twelve_no_eight_noA_large_z_adjacent_grade_tens_impossible
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hqH hq10 hpq

open Classical in
theorem rank_twelve_no_eight_noA_large_z_grade_ten_crossing_lower_bound
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : 10 ≤ (I ∩ H).card)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    (I ∩ H).card - 6 ≤ bareContacts G (I ∩ H) p := by
  let X := I ∩ H
  let Y := H \ X
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have ht9 : 9 ≤ X.card := by simpa [X] using le_trans (by omega) hWidth
  have hpNotX : p ∉ X := by
    intro hpX
    have hs := hBudget.2.2 ht9 p hpX
    omega
  have hSpokes : spokes G H p ≤ 4 := by
    have h5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hpH hp10
    have hP : spokes G H p ≠ 5 :=
      rank_twelve_no_eight_noA_large_z_excludes_grade_ten_P
        ctx hH hAlpha hSp hNoA hI hI12 hWidth hz p hpH hp10
    omega
  have hHigh : 6 ≤ bareContacts G H p := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  let N := Y.filter (Bare G p)
  have hpNotN : p ∉ N := by
    intro hpN
    have hself := (mem_filter.mp hpN).2.1
    exact G.irrefl hself
  have hNlt : N.card < Y.card := card_lt_card (ssubset_iff_subset_not_subset.mpr
    ⟨filter_subset _ _, by
      intro hNY
      have := hNY hpY
      exact hpNotN this⟩)
  have hYcard : Y.card = 13 - X.card := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    simpa [Y, hH] using h
  have hIX : H ∩ X = X := inter_eq_right.mpr (inter_subset_right : X ⊆ H)
  have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
  have hPartInter : H ∩ X = X := inter_eq_right.mpr (show X ⊆ H from inter_subset_right)
  rw [hPartInter] at hPart
  have hPart' : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
    simpa [bareContacts, Y, hIX] using hPart
  have hN : N.card = bareContacts G Y p := rfl
  change X.card - 6 ≤ bareContacts G X p
  omega

open Classical in
theorem rank_twelve_no_eight_noA_large_z_grade_ten_selected_crossing_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : 10 ≤ (I ∩ H).card)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    (I ∩ H).card - 6 ≤ bareContacts G (I ∩ H) p ∧
      bareContacts G (I ∩ H) p ≤ 6 := by
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  have hLower := rank_twelve_no_eight_noA_large_z_grade_ten_crossing_lower_bound
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have ht9 : 9 ≤ X.card := by simpa [X] using le_trans (by omega) hWidth
  have hSelectedGrade := hBudget.2.2 ht9
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKCard : K.card ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hKSum : (∑ v ∈ K, (7 - spokes G H v)) ≤
        ∑ v ∈ X, (7 - spokes G H v) := by
      have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hSub
      omega
    calc
      K.card = ∑ v ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        have hlt := (mem_filter.mp hv).2
        have hle := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
        omega
      _ ≤ ∑ v ∈ X, (7 - spokes G H v) := hKSum
      _ ≤ 2 := hDef
  have hZCard : Z.card ≤ 4 := by simpa [X, Z] using hz
  have hRegularNoEdge (x : Fin 67) (hx : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hx).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hx, hlt⟩)
      have hs := hSp x hxH
      omega
    have hgrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hb7 : bareDegree G x ≤ 7 := by
      by_contra! hb
      have hc : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hc with hb8 | hb9 | hb10
      · exact hxZ (mem_filter.mpr ⟨hx, hb8, hsp7⟩)
      · exact hNoA x hxH hb9 hsp7
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five
          ctx hH hAlpha hSp hxH hb10
        omega
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  let R := X.filter (Bare G p)
  have hRsub : R ⊆ K ∪ Z := by
    intro x hx
    have hxX := (mem_filter.mp hx).1
    by_cases hxK : x ∈ K
    · exact mem_union.mpr (Or.inl hxK)
    · by_cases hxZ : x ∈ Z
      · exact mem_union.mpr (Or.inr hxZ)
      · have hzero := hRegularNoEdge x hxX hxK hxZ
        have hpInRow : p ∈ H.filter (Bare G x) := by
          have hpx := (mem_filter.mp hx).2
          have hxp := rank_twelve_no_eight_noA_large_z_bare_symm hpx
          exact mem_filter.mpr ⟨hpH, hxp⟩
        have hpos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨p, hpInRow⟩
        omega
  have hRcard : R.card = bareContacts G X p := rfl
  have hUpper : bareContacts G X p ≤ 6 := by
    calc
      _ = R.card := hRcard.symm
      _ ≤ (K ∪ Z).card := card_le_card hRsub
      _ ≤ K.card + Z.card := card_union_le _ _
      _ ≤ 6 := by omega
  constructor
  · change X.card - 6 ≤ bareContacts G X p
    exact hLower
  · exact hUpper

open Classical in
theorem rank_twelve_no_eight_noA_large_z_grade_ten_width_ten_eleven_spokes_bounds
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : 10 ≤ (I ∩ H).card)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10):
    ((I ∩ H).card = 10 → 2 ≤ spokes G H p ∧ spokes G H p ≤ 4) ∧
      ((I ∩ H).card = 11 → 3 ≤ spokes G H p ∧ spokes G H p ≤ 4) := by
  let X := I ∩ H
  let Y := H \ X
  have hCross := rank_twelve_no_eight_noA_large_z_grade_ten_selected_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hLowerSpokes : spokes G H p ≤ 4 := by
    have h5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hpH hp10
    have hNot5 : spokes G H p ≠ 5 :=
      rank_twelve_no_eight_noA_large_z_excludes_grade_ten_P
        ctx hH hAlpha hSp hNoA hI hI12 hWidth hz p hpH hp10
    omega
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 (by simpa [X] using le_trans (by omega) hWidth)
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := hSelectedGrade p hpX
    omega
  have hYCard : Y.card = 13 - X.card := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    simpa [Y, hH] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  let N := Y.filter (Bare G p)
  have hNsub : N ⊆ Y \ {p} := by
    intro y hy
    have hyY := (mem_filter.mp hy).1
    have hyNe : y ≠ p := by
      intro h
      subst y
      exact G.irrefl (mem_filter.mp hy).2.1
    exact mem_sdiff.mpr ⟨hyY, by simpa using hyNe⟩
  have hNbound : N.card + 1 ≤ Y.card := by
    have h := card_le_card hNsub
    have hCard : (Y \ {p}).card + 1 = Y.card := by
      have h' := card_sdiff_add_card_eq_card
        (show ({p} : Finset (Fin 67)) ⊆ Y from singleton_subset_iff.mpr hpY)
      simpa [hpY] using h'
    omega
  have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
  rw [inter_eq_right.mpr (show X ⊆ H from inter_subset_right)] at hPart
  have hContacts : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
    simpa [Y, X] using hPart
  have hN : N.card = bareContacts G Y p := rfl
  obtain ⟨hRowCut, hRow⟩ := bare_row_cut (G := G) (H := H) p
  rw [hRow] at hRowCut
  have hDegree : bareContacts G H p + spokes G H p = 10 := by
    rw [← hRow]
    omega
  have hCrossEq : bareContacts G Y p + bareContacts G X p + spokes G H p = 10 := by
    calc
      _ = bareContacts G H p + spokes G H p := by rw [hContacts]
      _ = 10 := hDegree
  constructor
  · intro h10
    have h10X : X.card = 10 := by simpa [X] using h10
    have hXLower : 4 ≤ bareContacts G X p := by simpa [X, h10] using hCross.1
    have hXUpper : bareContacts G X p ≤ 6 := by simpa [X] using hCross.2
    have hY : bareContacts G Y p + 1 ≤ 13 - X.card := by simpa [hN, hYCard] using hNbound
    constructor
    · have hSum : bareContacts G Y p + bareContacts G X p ≤ 8 := by omega
      omega
    · exact hLowerSpokes
  · intro h11
    have h11X : X.card = 11 := by simpa [X] using h11
    have hXLower : 5 ≤ bareContacts G X p := by simpa [X, h11] using hCross.1
    have hXUpper : bareContacts G X p ≤ 6 := by simpa [X] using hCross.2
    have hY : bareContacts G Y p + 1 ≤ 13 - X.card := by simpa [hN, hYCard] using hNbound
    constructor
    · have hSum : bareContacts G Y p + bareContacts G X p ≤ 7 := by omega
      omega
    · exact hLowerSpokes

theorem rank_twelve_no_eight_noA_z_four_ten_eleven_crossing_shortage_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hpH : p ∈ H) (hpNotI : p ∉ I)
    (hWidth : (I ∩ H).card = 10 ∨ (I ∩ H).card = 11)
    (hDef10 : 12 ≤ ManyHigh.spokeDeficit G H I)
    (hShort10 : 4 ≤ ManyHigh.markedShortage G H I p)
    (hDef11 : 13 ≤ ManyHigh.spokeDeficit G H I)
    (hShort11 : 2 ≤ ManyHigh.markedShortage G H I p) : False := by
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
      (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hMark := ctx.marked_budget hI (mem_sdiff.mpr ⟨hpH, hpNotI⟩)
  rcases hWidth with h10 | h11
  · rw [h10, hH, hI12] at hMark
    unfold ManyHigh.spokeDeficit at hDef10
    unfold ManyHigh.markedShortage at hShort10
    omega
  · rw [h11, hH, hI12] at hMark
    unfold ManyHigh.spokeDeficit at hDef11
    unfold ManyHigh.markedShortage at hShort11
    omega

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_ten_eleven_saturated_hub_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 10 ∨ (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hSpokeCase : ((I ∩ H).card = 10 ∧ spokes G H p = 2) ∨
      ((I ∩ H).card = 11 ∧ spokes G H p = 3)) : False := by
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let E := K ∪ Z
  let Y := H \ X
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 := by
    simpa [X] using rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hZCard : Z.card ≤ 4 := by simpa [X, Z] using hz
  have hKCard : K.card ≤ 2 := by
    have hKSum : (∑ v ∈ K, (7 - spokes G H v)) ≤ ∑ v ∈ X, (7 - spokes G H v) := by
      have hSub : K ⊆ X := filter_subset _ _
      have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hSub
      omega
    calc
      K.card = ∑ v ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        have hlt := (mem_filter.mp hv).2
        have hle := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
        omega
      _ ≤ ∑ v ∈ X, (7 - spokes G H v) := hKSum
      _ ≤ 2 := hDef
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hlt := (mem_filter.mp hxK).2
    have heq := (mem_filter.mp hxZ).2.2
    omega
  have hECard : E.card ≤ 6 := by
    calc
      E.card = K.card + Z.card := by simp [E, card_union_of_disjoint hKZDisj]
      _ ≤ 6 := by omega
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 (by
    simpa [X] using (show 9 ≤ (I ∩ H).card by omega))
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := hSelectedGrade p hpX
    omega
  have hpNotI : p ∉ I := by
    intro hpI
    exact hpNotX (mem_inter.mpr ⟨hpI, hpH⟩)
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hYCard : Y.card = 13 - X.card := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    simpa [Y, hH] using h
  have hCross := rank_twelve_no_eight_noA_large_z_grade_ten_selected_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 (by omega) (by simpa [X] using hz) hpH hp10
  have hRegular (x : Fin 67) (hxX : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hxX).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hs := hSp x hxH
      omega
    have hGrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hb7 : bareDegree G x ≤ 7 := by
      by_contra! hb
      have hcases : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hcases with hb8 | hb9 | hb10
      · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hsp7⟩)
      · exact hNoA x hxH hb9 hsp7
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five
          ctx hH hAlpha hSp hxH hb10
        omega
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  let R := X.filter (Bare G p)
  have hRsub : R ⊆ E := by
    intro x hx
    have hxX := (mem_filter.mp hx).1
    by_cases hxK : x ∈ K
    · exact mem_union.mpr (Or.inl hxK)
    · by_cases hxZ : x ∈ Z
      · exact mem_union.mpr (Or.inr hxZ)
      · have hzero := hRegular x hxX hxK hxZ
        have hpx := (mem_filter.mp hx).2
        have hxp := rank_twelve_no_eight_noA_large_z_bare_symm hpx
        have hpRow : p ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hpH, hxp⟩
        have hpos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨p, hpRow⟩
        omega
  have hRUpper : bareContacts G X p ≤ 6 := by
    simpa [X] using hCross.2
  have hNsub : (Y.filter (Bare G p)) ⊆ Y \ {p} := by
    intro y hy
    have hyY := (mem_filter.mp hy).1
    have hyp : y ≠ p := by
      intro h
      subst y
      exact G.irrefl (mem_filter.mp hy).2.1
    exact mem_sdiff.mpr ⟨hyY, by simpa using hyp⟩
  have hNbound : bareContacts G Y p + 1 ≤ Y.card := by
    have hcard := card_le_card hNsub
    have hErase : (Y \ {p}).card + 1 = Y.card := by
      have h := card_sdiff_add_card_eq_card
        (show ({p} : Finset (Fin 67)) ⊆ Y from singleton_subset_iff.mpr hpY)
      simpa [hpY] using h
    change bareContacts G Y p + 1 ≤ Y.card
    have hN : (Y.filter (Bare G p)).card = bareContacts G Y p := rfl
    rw [← hN, ← hErase]
    exact Nat.add_le_add_right hcard 1
  have hContacts : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    rw [inter_eq_right.mpr (show X ⊆ H from inter_subset_right)] at hPart
    simpa [Y, X] using hPart
  obtain ⟨hCutP, hEqP⟩ := bare_row_cut (G := G) (H := H) p
  rw [hEqP] at hCutP
  have hHighDegree : bareContacts G H p + spokes G H p = 10 := by omega
  have hXLower : 6 ≤ bareContacts G X p := by
    rcases hSpokeCase with ⟨h10, hc2⟩ | ⟨h11, hc3⟩
    · have hd := hHighDegree
      have h10X : X.card = 10 := by simpa [X] using h10
      rw [← hContacts, hc2] at hd
      rw [h10X] at hYCard
      omega
    · have hd := hHighDegree
      have h11X : X.card = 11 := by simpa [X] using h11
      rw [← hContacts, hc3] at hd
      rw [h11X] at hYCard
      omega
  have hRCard : R.card = 6 := by
    change bareContacts G X p = 6
    omega
  have hEeqR : E = R := by
    apply (Finset.eq_of_subset_of_card_le hRsub ?_).symm
    rw [hRCard]
    exact hECard
  have hKExact : K.card = 2 := by
    have hZ := hZCard
    have hDisjCard : E.card = K.card + Z.card := by
      simp [E, card_union_of_disjoint hKZDisj]
    have hRsubCard := congrArg Finset.card hEeqR
    omega
  have hZExact : Z.card = 4 := by
    have hDisjCard : E.card = K.card + Z.card := by
      simp [E, card_union_of_disjoint hKZDisj]
    have hRsubCard := congrArg Finset.card hEeqR
    omega
  have hSpokeDef : X.card + 2 ≤ ManyHigh.spokeDeficit G H I := by
    have hKdelta : K.card ≤ ∑ x ∈ K, (7 - spokes G H x) := by
      calc
        K.card = ∑ x ∈ K, (1 : ℕ) := by simp
        _ ≤ ∑ x ∈ K, (7 - spokes G H x) := by
          apply sum_le_sum
          intro x hx
          have hlt := (mem_filter.mp hx).2
          omega
    have hSubDelta : (∑ x ∈ K, (7 - spokes G H x)) ≤ ∑ x ∈ X, (7 - spokes G H x) := by
      have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x)
        (show K ⊆ X from filter_subset _ _)
      omega
    have hDelta : 2 ≤ ∑ x ∈ X, (7 - spokes G H x) := by omega
    unfold ManyHigh.spokeDeficit
    have hEach (x : Fin 67) (hx : x ∈ X) :
        8 - spokes G H x = (7 - spokes G H x) + 1 := by
      have hs := hSp x (mem_inter.mp hx).2
      omega
    calc
      _ = (∑ x ∈ X, (7 - spokes G H x)) + X.card := by
        calc
          (∑ x ∈ X, (8 - spokes G H x)) = ∑ x ∈ X, ((7 - spokes G H x) + 1) := by
            apply sum_congr rfl hEach
          _ = (∑ x ∈ X, (7 - spokes G H x)) + X.card := by simp [sum_add_distrib]
      _ ≥ X.card + 2 := by omega
  have hOtherYZero (q : Fin 67) (hq : q ∈ Y.erase p) : bareContacts G X q = 0 := by
    let Nq := X.filter (Bare G q)
    have hNqEmpty : Nq = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hxNq
      have hxX := (mem_filter.mp hxNq).1
      have hqx := (mem_filter.mp hxNq).2
      by_cases hxE : x ∈ E
      · have hxR : x ∈ R := by rw [← hEeqR]; exact hxE
        have hpx := (mem_filter.mp hxR).2
        have hpq : Bare G p q := by
          have hYContacts : bareContacts G Y p + 1 = Y.card := by
            rcases hSpokeCase with ⟨h10, hc2⟩ | ⟨h11, hc3⟩
            · have hd := hHighDegree
              have h10X : X.card = 10 := by simpa [X] using h10
              rw [← hContacts] at hd
              rw [hc2] at hd
              rw [h10X] at hYCard
              omega
            · have hd := hHighDegree
              have h11X : X.card = 11 := by simpa [X] using h11
              rw [← hContacts] at hd
              rw [hc3] at hd
              rw [h11X] at hYCard
              omega
          have hNcard : (Y.filter (Bare G p)).card = Y.card - 1 := by
            have hCounts : (Y.filter (Bare G p)).card = bareContacts G Y p := rfl
            rw [hCounts]
            omega
          have hErase : (Y.erase p).card = Y.card - 1 := by simp [hpY]
          have hSub : (Y.filter (Bare G p)) ⊆ Y.erase p := by
            intro y hy
            have hyY := (mem_filter.mp hy).1
            have hyn : y ≠ p := by
              intro h
              subst y
              exact G.irrefl (mem_filter.mp hy).2.1
            exact mem_erase.mpr ⟨hyn, hyY⟩
          have hEq : Y.filter (Bare G p) = Y.erase p :=
            Finset.eq_of_subset_of_card_le hSub (by rw [hErase, hNcard])
          have hqN : q ∈ Y.filter (Bare G p) := by rw [hEq]; exact hq
          exact (mem_filter.mp hqN).2
        have hxp := rank_twelve_no_eight_noA_large_z_bare_symm hpx
        have hxq := rank_twelve_no_eight_noA_large_z_bare_symm hqx
        exact hpq.2 ⟨x, hxp.1, hxq.1⟩
      · have hxNotK : x ∉ K := by
          intro hxK
          exact hxE (mem_union.mpr (Or.inl hxK))
        have hxNotZ : x ∉ Z := by
          intro hxZ
          exact hxE (mem_union.mpr (Or.inr hxZ))
        have hZero := hRegular x hxX hxNotK hxNotZ
        have hqH : q ∈ H := (mem_sdiff.mp (mem_erase.mp hq).2).1
        have hqRow : q ∈ H.filter (Bare G x) := by
          exact mem_filter.mpr ⟨hqH, rank_twelve_no_eight_noA_large_z_bare_symm hqx⟩
        have hpos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨q, hqRow⟩
        omega
    change (X.filter (Bare G q)).card = 0
    simpa [Nq] using congrArg Finset.card hNqEmpty
  have hShort : 2 * (Y.erase p).card ≤ ManyHigh.markedShortage G H I p := by
    have hEraseEq : H \ I = Y := by
      ext x
      simp [X, Y, and_left_comm, and_comm]
    unfold ManyHigh.markedShortage
    rw [hEraseEq]
    calc
      2 * (Y.erase p).card = ∑ q ∈ Y.erase p, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ q ∈ Y.erase p, (2 - bareContacts G X q) := by
        apply sum_le_sum
        intro q hq
        rw [hOtherYZero q hq]
      _ = ∑ q ∈ Y.erase p, (2 - bareContacts G (I ∩ H) q) := by simp [X]
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
      (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hMark := ctx.marked_budget hI (mem_sdiff.mpr ⟨hpH, hpNotI⟩)
  rcases hSpokeCase with ⟨h10, hc2⟩ | ⟨h11, hc3⟩
  · have hDef10 : 12 ≤ ManyHigh.spokeDeficit G H I := by simpa [X, h10] using hSpokeDef
    have hY : Y.card = 3 := by rw [h10] at hYCard; omega
    have hEr : (Y.erase p).card = 2 := by simp [hpY, hY]
    have hShort10 : 4 ≤ ManyHigh.markedShortage G H I p := by
      have h := hShort
      rw [hEr] at h
      omega
    rw [h10, hH, hI12] at hMark
    unfold ManyHigh.spokeDeficit at hDef10
    unfold ManyHigh.markedShortage at hShort10
    omega
  · have hDef11 : 13 ≤ ManyHigh.spokeDeficit G H I := by simpa [X, h11] using hSpokeDef
    have hY : Y.card = 2 := by rw [h11] at hYCard; omega
    have hEr : (Y.erase p).card = 1 := by simp [hpY, hY]
    have hShort11 : 2 ≤ ManyHigh.markedShortage G H I p := by
      have h := hShort
      rw [hEr] at h
      omega
    rw [h11, hH, hI12] at hMark
    unfold ManyHigh.spokeDeficit at hDef11
    unfold ManyHigh.markedShortage at hShort11
    omega
open Classical in
/-- If a ten-high hub has five selected high neighbors and also a bare neighbor
among the omitted highs, triangle-freeness puts that omitted vertex's selected
crossings in the at-most-one eligible high outside the five.  The remaining
selected deficit makes the marked budget strict. -/
theorem rank_twelve_no_eight_noA_z_four_five_crossing_neighbor_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 10 ∨ (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 5)
    (hq : q ∈ (H \ (I ∩ H)).erase p) (hpq : Bare G p q) : False := by
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let E := K ∪ Z
  let Y := H \ X
  let R := X.filter (Bare G p)
  have hXWidth : X.card = 10 ∨ X.card = 11 := by simpa [X] using hWidth
  have hZ : Z.card ≤ 4 := by simpa [X, Z] using hz
  have hDef : (∑ x ∈ X, (7 - spokes G H x)) ≤ 2 := by
    exact rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKSub : K ⊆ X := filter_subset _ _
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hlt := (mem_filter.mp hxK).2
    have heq := (mem_filter.mp hxZ).2.2
    omega
  have hKCard : K.card ≤ 2 := by
    have hSum : (∑ x ∈ K, (7 - spokes G H x)) ≤ ∑ x ∈ X, (7 - spokes G H x) := by
      have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hKSub
      omega
    calc
      K.card = ∑ x ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ K, (7 - spokes G H x) := by
        apply sum_le_sum
        intro x hx
        have hxX := (mem_filter.mp hx).1
        have hlt := (mem_filter.mp hx).2
        have hs := hSp x (mem_inter.mp hxX).2
        omega
      _ ≤ ∑ x ∈ X, (7 - spokes G H x) := hSum
      _ ≤ 2 := hDef
  have hECard : E.card ≤ 6 := by
    calc
      E.card = K.card + Z.card := by simp [E, card_union_of_disjoint hKZDisj]
      _ ≤ 6 := by omega
  have hRegular (x : Fin 67) (hxX : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hxX).2
    have hsp : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hs := hSp x hxH
      omega
    have hgrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hlow : bareDegree G x ≤ 7 := by
      by_contra! hgt
      have hc : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hc with h8 | h9 | h10
      · exact hxZ (mem_filter.mpr ⟨hxX, h8, hsp⟩)
      · exact hNoA x hxH h9 hsp
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five
          ctx hH hAlpha hSp hxH h10
        omega
    obtain ⟨hCut, hRow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hRow] at hCut
    omega
  have hRsub : R ⊆ E := by
    intro x hxR
    have hxX := (mem_filter.mp hxR).1
    by_cases hxK : x ∈ K
    · exact mem_union.mpr (Or.inl hxK)
    · by_cases hxZ : x ∈ Z
      · exact mem_union.mpr (Or.inr hxZ)
      · have hzero := hRegular x hxX hxK hxZ
        have hpx := (mem_filter.mp hxR).2
        have hxp := rank_twelve_no_eight_noA_large_z_bare_symm hpx
        have hpRow : p ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hpH, hxp⟩
        have hpos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨p, hpRow⟩
        omega
  have hRCard : R.card = 5 := by simpa [R, X] using hRcard
  have hElo : 5 ≤ E.card := by
    calc
      5 = R.card := hRCard.symm
      _ ≤ E.card := card_le_card hRsub
  have hEcases : E.card = 5 ∨ E.card = 6 := by omega
  have hNoRContact (x : Fin 67) (hxR : x ∈ R) : ¬ Bare G q x := by
    intro hqx
    have hpx := (mem_filter.mp hxR).2
    exact hpq.2 ⟨x, hpx.1.symm, hqx.1.symm⟩
  have hQContacts : bareContacts G X q ≤ E.card - 5 := by
    have hQsub : X.filter (Bare G q) ⊆ E \ R := by
      intro x hx
      have hxX := (mem_filter.mp hx).1
      have hqx := (mem_filter.mp hx).2
      have hxNotR : x ∉ R := by
        intro hxR
        exact hNoRContact x hxR hqx
      have hxE : x ∈ E := by
        by_cases hxK : x ∈ K
        · exact mem_union.mpr (Or.inl hxK)
        · by_cases hxZ : x ∈ Z
          · exact mem_union.mpr (Or.inr hxZ)
          · have hzero := hRegular x hxX hxK hxZ
            have hqx' := rank_twelve_no_eight_noA_large_z_bare_symm hqx
            have hqH := (mem_sdiff.mp (mem_erase.mp hq).2).1
            have hqRow : q ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hqH, hqx'⟩
            have hpos : 0 < bareContacts G H x := by
              change 0 < (H.filter (Bare G x)).card
              exact card_pos.mpr ⟨q, hqRow⟩
            omega
      exact mem_sdiff.mpr ⟨hxE, hxNotR⟩
    have hCard : (X.filter (Bare G q)).card ≤ (E \ R).card := card_le_card hQsub
    have hER : (E \ R).card = E.card - R.card := card_sdiff_of_subset hRsub
    have hQ : (X.filter (Bare G q)).card = bareContacts G X q := rfl
    rw [hQ, hER, hRCard] at hCard
    exact hCard
  have hQShortTerm : 2 - bareContacts G X q ≤ ManyHigh.markedShortage G H I p := by
    unfold ManyHigh.markedShortage
    have hqH := (mem_sdiff.mp (mem_erase.mp hq).2).1
    have hqNotI : q ∉ I := by
      intro hqI
      have hqX : q ∈ X := mem_inter.mpr ⟨hqI, hqH⟩
      exact (mem_sdiff.mp (mem_erase.mp hq).2).2 hqX
    have hqErase : q ∈ (H \ I).erase p := by
      apply mem_erase.mpr
      exact ⟨(mem_erase.mp hq).1, mem_sdiff.mpr ⟨hqH, hqNotI⟩⟩
    exact single_le_sum (s := (H \ I).erase p)
      (f := fun v => 2 - bareContacts G X v) (fun _ _ => Nat.zero_le _) hqErase
  have hExtra : K.card + (2 - bareContacts G X q) ≥ 3 := by
    rcases hEcases with h5 | h6
    · have hKge : 1 ≤ K.card := by
        have hEdecomp : E.card = K.card + Z.card := by
          simp [E, card_union_of_disjoint hKZDisj]
        rw [h5] at hEdecomp
        omega
      have hQzero : bareContacts G X q = 0 := by omega
      omega
    · have hKge : 2 ≤ K.card := by
        have hEdecomp : E.card = K.card + Z.card := by
          simp [E, card_union_of_disjoint hKZDisj]
        rw [h6] at hEdecomp
        omega
      have hQle : bareContacts G X q ≤ 1 := by omega
      omega
  have hSpokeDef : X.card + K.card ≤ ManyHigh.spokeDeficit G H I := by
    unfold ManyHigh.spokeDeficit
    have hKDelta : K.card ≤ ∑ x ∈ X, (7 - spokes G H x) := by
      calc
        K.card = ∑ x ∈ K, (1 : ℕ) := by simp
        _ ≤ ∑ x ∈ K, (7 - spokes G H x) := by
          apply sum_le_sum
          intro x hx
          have hlt := (mem_filter.mp hx).2
          omega
        _ ≤ ∑ x ∈ X, (7 - spokes G H x) := by
          have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hKSub
          omega
    have hEach (x : Fin 67) (hx : x ∈ X) :
        8 - spokes G H x = (7 - spokes G H x) + 1 := by
      have hs := hSp x (mem_inter.mp hx).2
      omega
    calc
      _ = (∑ x ∈ X, (7 - spokes G H x)) + X.card := by
        calc
          (∑ x ∈ X, (8 - spokes G H x)) = ∑ x ∈ X, ((7 - spokes G H x) + 1) := by
            apply sum_congr rfl hEach
          _ = (∑ x ∈ X, (7 - spokes G H x)) + X.card := by simp [sum_add_distrib]
      _ ≥ K.card + X.card := by omega
      _ = X.card + K.card := by omega
  have hpNotX : p ∉ X := by
    intro hpX
    have hB := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hSelected := hB.2.2 (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega)) p hpX
    omega
  have hpNotI : p ∉ I := by
    intro hpI
    exact hpNotX (mem_inter.mpr ⟨hpI, hpH⟩)
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
      (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hMark := ctx.marked_budget hI (mem_sdiff.mpr ⟨hpH, hpNotI⟩)
  have hMark' : effective G I + bareContacts G (I \ H) p +
      ManyHigh.spokeDeficit G H I + ManyHigh.markedShortage G H I p ≤ 86 + X.card := by
    simpa [X, hH, hI12, Nat.mul_comm, Nat.add_assoc] using hMark
  have hExtraBudget : 3 ≤ K.card + ManyHigh.markedShortage G H I p := by
    exact hExtra.trans (Nat.add_le_add_left hQShortTerm K.card)
  omega

open Classical in
/-- At width eleven, a grade-ten high vertex with four spokes has exactly six
selected bare crossings.  Those crossings exhaust the two deficit vertices
and all four selected exceptional `(8,7)` vertices. -/
theorem rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_crossing_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4) :
    let X := I ∩ H
    let Y := H \ X
    let K := X.filter (fun v => spokes G H v < 7)
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    let R := X.filter (Bare G p)
    R.card = 6 ∧ K.card = 2 ∧ Z.card = 4 ∧
      (∀ x ∈ X, Bare G p x → x ∈ K ∪ Z) ∧
      (∀ q ∈ Y, q ≠ p → ¬ Bare G p q) := by
  dsimp
  let X := I ∩ H
  let Y := H \ X
  let K := X.filter (fun v => spokes G H v < 7)
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let R := X.filter (Bare G p)
  have hCross := rank_twelve_no_eight_noA_large_z_grade_ten_selected_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 (by omega) (by simpa [X] using hz) hpH hp10
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 := by
    simpa [X] using rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hZCard : Z.card ≤ 4 := by simpa [X, Z] using hz
  have hKCard : K.card ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hKSum : (∑ v ∈ K, (7 - spokes G H v)) ≤ ∑ v ∈ X, (7 - spokes G H v) := by
      have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hSub
      omega
    calc
      K.card = ∑ v ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        have hlt := (mem_filter.mp hv).2
        have hle := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
        omega
      _ ≤ ∑ v ∈ X, (7 - spokes G H v) := hKSum
      _ ≤ 2 := hDef
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hk := (mem_filter.mp hxK).2
    have hz' := (mem_filter.mp hxZ).2.2
    omega
  have hYCard : Y.card = 2 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hWidth] at h
    simpa [Y, hH] using h
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := (rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12).2.2
      (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega)) p hpX
    omega
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hRowP : bareContacts G H p + spokes G H p = 10 := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hHContacts : bareContacts G H p = 6 := by omega
  have hPartition : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    rw [inter_eq_right.mpr (show X ⊆ H from inter_subset_right)] at hPart
    simpa [Y, X] using hPart
  have hRLower : 5 ≤ R.card := by
    have h := hCross.1
    rw [hWidth] at h
    norm_num at h
    change 5 ≤ bareContacts G X p
    simpa [X] using h
  have hRUpper : R.card ≤ 6 := by
    change bareContacts G X p ≤ 6
    simpa [X] using hCross.2
  have hRCard : R.card = 6 := by
    by_contra hneq
    have hR5 : R.card = 5 := by omega
    have hYContacts : bareContacts G Y p = 1 := by
      have hCounts : R.card = bareContacts G X p := rfl
      have hPartition' : bareContacts G Y p + R.card = 6 := by
        rw [← hCounts, hHContacts] at hPartition
        exact hPartition
      omega
    have hNCard : (Y.filter (Bare G p)).card = 1 := by
      change bareContacts G Y p = 1
      exact hYContacts
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hNCard
    have hqN : q ∈ Y.filter (Bare G p) := by rw [hq]; simp
    have hqY : q ∈ Y := (mem_filter.mp hqN).1
    have hpq : Bare G p q := (mem_filter.mp hqN).2
    have hqNe : q ≠ p := by
      intro h
      subst q
      exact G.irrefl hpq.1
    have hqErase : q ∈ Y.erase p := mem_erase.mpr ⟨hqNe, hqY⟩
    exact rank_twelve_no_eight_noA_z_four_five_crossing_neighbor_impossible
      ctx hH hAlpha hSp hNoA hI hI12 (Or.inr hWidth) hz hpH hp10 hR5 hqErase hpq
  have hRegular (x : Fin 67) (hxX : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hxX).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hs := hSp x hxH
      omega
    have hGrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hb7 : bareDegree G x ≤ 7 := by
      by_contra! hb
      have hcases : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hcases with hb8 | hb9 | hb10
      · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hsp7⟩)
      · exact hNoA x hxH hb9 hsp7
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hxH hb10
        omega
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hRsub : R ⊆ K ∪ Z := by
    intro x hx
    have hxX := (mem_filter.mp hx).1
    by_cases hxK : x ∈ K
    · exact mem_union.mpr (Or.inl hxK)
    · by_cases hxZ : x ∈ Z
      · exact mem_union.mpr (Or.inr hxZ)
      · have hz0 := hRegular x hxX hxK hxZ
        have hpx := (mem_filter.mp hx).2
        have hxp := rank_twelve_no_eight_noA_large_z_bare_symm hpx
        have hpRow : p ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hpH, hxp⟩
        have hpos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨p, hpRow⟩
        omega
  have hECard : (K ∪ Z).card ≤ 6 := by
    rw [card_union_of_disjoint hKZDisj]
    omega
  have hEeqR : K ∪ Z = R := (Finset.eq_of_subset_of_card_le hRsub (by rw [hRCard]; exact hECard)).symm
  have hKZSum : K.card + Z.card = 6 := by
    have hEq := congrArg Finset.card hEeqR
    rw [card_union_of_disjoint hKZDisj] at hEq
    omega
  have hKExact : K.card = 2 := by omega
  have hZExact : Z.card = 4 := by omega
  have hYContactsZero : bareContacts G Y p = 0 := by
    have hCount : bareContacts G X p = R.card := rfl
    have hPartition' : bareContacts G Y p + R.card = 6 := by
      rw [hCount, hHContacts] at hPartition
      exact hPartition
    omega
  have hYNoBare : ∀ q ∈ Y, q ≠ p → ¬ Bare G p q := by
    intro q hqY hqNe hpq
    have hN : q ∈ Y.filter (Bare G p) := mem_filter.mpr ⟨hqY, hpq⟩
    have : 0 < bareContacts G Y p := by
      change 0 < (Y.filter (Bare G p)).card
      exact card_pos.mpr ⟨q, hN⟩
    omega
  have hRsub' : ∀ x ∈ X, Bare G p x → x ∈ K ∪ Z := by
    intro x hxX hpx
    exact hRsub (mem_filter.mpr ⟨hxX, hpx⟩)
  exact ⟨hRCard, hKExact, hZExact, hRsub', hYNoBare⟩

open Classical in
/-- The width-eleven, four-spoke crossing count is between five and six even
without a bound on the number of selected `(8,7)` vertices. -/
theorem rank_twelve_no_eight_noA_width_eleven_four_spoke_crossing_bounds_any_z
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11) (hpH : p ∈ H)
    (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4) :
    5 ≤ ((I ∩ H).filter (Bare G p)).card ∧
      ((I ∩ H).filter (Bare G p)).card ≤ 6 := by
  let X := I ∩ H
  let Y := H \ X
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega))
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := hSelectedGrade p hpX
    omega
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hYCard : Y.card = 2 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hWidth] at h
    simpa [Y, hH] using h
  have hHContacts : bareContacts G H p = 6 := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hPartition : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    rw [inter_eq_right.mpr (show X ⊆ H from inter_subset_right)] at hPart
    simpa [Y, X] using hPart
  have hYAtMostOne : bareContacts G Y p ≤ 1 := by
    let N := Y.filter (Bare G p)
    have hNsub : N ⊆ Y.erase p := by
      intro q hq
      have hqY := (mem_filter.mp hq).1
      have hqNe : q ≠ p := by
        intro h
        subst q
        exact G.irrefl (mem_filter.mp hq).2.1
      exact mem_erase.mpr ⟨hqNe, hqY⟩
    have hErase : (Y.erase p).card = 1 := by simp [hpY, hYCard]
    have hCard : N.card ≤ 1 := by
      calc
        N.card ≤ (Y.erase p).card := card_le_card hNsub
        _ = 1 := hErase
    change (Y.filter (Bare G p)).card ≤ 1
    simpa [N] using hCard
  have hCounts : ((I ∩ H).filter (Bare G p)).card = bareContacts G X p := rfl
  constructor
  · rw [hCounts]
    rw [hHContacts] at hPartition
    omega
  · rw [hCounts]
    rw [hHContacts] at hPartition
    omega

open Classical in
/-- Every selected `(8,7)` vertex has its sole high bare neighbor among the
two omitted highs.  Apart from the six crossings available at p, all such
selected V vertices therefore cross to the other omitted high. -/
theorem rank_twelve_no_eight_noA_width_eleven_four_spoke_V_crossing_transfer
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11) (hpH : p ∈ H)
    (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4) :
    ∃ q ∈ (H \ (I ∩ H)).erase p,
      ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤
        ((I ∩ H).filter (Bare G p)).card +
          bareContacts G ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)) q := by
  let X := I ∩ H
  let Y := H \ X
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let R := X.filter (Bare G p)
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := hBudget.2.2 (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega)) p hpX
    omega
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hYCard : Y.card = 2 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hWidth] at h
    simpa [Y, hH] using h
  have hErase : (Y.erase p).card = 1 := by simp [hpY, hYCard]
  obtain ⟨q, hqSet⟩ := Finset.card_eq_one.mp hErase
  have hqErase : q ∈ Y.erase p := by rw [hqSet]; simp
  have hCover : Z ⊆ R ∪ Z.filter (Bare G q) := by
    intro x hxZ
    have hxX := (mem_filter.mp hxZ).1
    have hxH := (mem_inter.mp hxX).2
    have hxV := (mem_filter.mp hxZ).2
    have hxRow : bareContacts G H x = 1 := by
      obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
      rw [hEq] at hCut
      omega
    by_cases hpx : Bare G p x
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hxX, hpx⟩))
    · have hRowCard : (H.filter (Bare G x)).card = 1 := by
        change bareContacts G H x = 1
        exact hxRow
      obtain ⟨y, hySet⟩ := Finset.card_eq_one.mp hRowCard
      have hyRow : y ∈ H.filter (Bare G x) := by rw [hySet]; simp
      have hyH := (mem_filter.mp hyRow).1
      have hxy := (mem_filter.mp hyRow).2
      have hyNotX : y ∉ X := by
        intro hyX
        have hxI := (mem_inter.mp hxX).1
        have hyI := (mem_inter.mp hyX).1
        have hAdj := hxy.1
        exact hI hxI hyI hAdj.ne hAdj
      have hyY : y ∈ Y := mem_sdiff.mpr ⟨hyH, hyNotX⟩
      have hyp : y ≠ p := by
        intro heq
        subst y
        exact hpx (rank_twelve_no_eight_noA_large_z_bare_symm hxy)
      have hyErase : y ∈ Y.erase p := mem_erase.mpr ⟨hyp, hyY⟩
      have hyq : y = q := by rw [hqSet] at hyErase; simpa using hyErase
      subst y
      have hqx := rank_twelve_no_eight_noA_large_z_bare_symm hxy
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hxZ, hqx⟩))
  have hCount : Z.card ≤ R.card + (Z.filter (Bare G q)).card := by
    calc
      Z.card ≤ (R ∪ Z.filter (Bare G q)).card := card_le_card hCover
      _ ≤ R.card + (Z.filter (Bare G q)).card := card_union_le _ _
  have hContact : (Z.filter (Bare G q)).card = bareContacts G Z q := rfl
  refine ⟨q, hqErase, ?_⟩
  simpa [X, Z, R, hContact] using hCount

open Classical in
/-- In the exact small-z width-eleven profile, the other omitted high has at
most two high bare neighbors, hence grade at most eight under no-A. -/
theorem rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_other_omitted_grade_le_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4) :
    ∀ q ∈ (H \ (I ∩ H)).erase p, bareDegree G q ≤ 8 := by
  let X := I ∩ H
  let Y := H \ X
  let K := X.filter (fun v => spokes G H v < 7)
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let R := X.filter (Bare G p)
  have hProfile := rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4
  rcases hProfile with ⟨hRCard, hKCard, hZCard, hRsub, hNoBareP⟩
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
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hk := (mem_filter.mp hxK).2
    have hz' := (mem_filter.mp hxZ).2.2
    omega
  have hUnionCard : (K ∪ Z).card = 6 := by
    rw [card_union_of_disjoint hKZDisj, hKCard, hZCard]
  have hRsubset : R ⊆ K ∪ Z := by
    intro x hxR
    have hxX := (mem_filter.mp hxR).1
    exact hRsub x hxX (mem_filter.mp hxR).2
  have hEeqR : K ∪ Z = R :=
    (Finset.eq_of_subset_of_card_le hRsubset (by rw [hRCard, hUnionCard])).symm
  have hZsubsetR : Z ⊆ R := by
    intro x hxZ
    rw [← hEeqR]
    exact mem_union.mpr (Or.inr hxZ)
  have hRegular (x : Fin 67) (hxX : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hxX).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hs := hSp x hxH
      omega
    have hgrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hlow : bareDegree G x ≤ 7 := by
      by_contra! hb
      have hc : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hc with h8 | h9 | h10
      · exact hxZ (mem_filter.mpr ⟨hxX, h8, hsp7⟩)
      · exact hNoA x hxH h9 hsp7
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hxH h10
        omega
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  intro q hq
  let hqErase := hq
  have hqY : q ∈ Y := (mem_erase.mp hqErase).2
  have hqH : q ∈ H := (mem_sdiff.mp hqY).1
  have hNoBare : ¬ Bare G p q := hNoBareP q hqY (mem_erase.mp hqErase).1
  have hQeraseCard : (Y.erase p).card = 1 := by simp [hpY, hYCard]
  obtain ⟨q0, hq0Set⟩ := Finset.card_eq_one.mp hQeraseCard
  have hq0Mem : q0 ∈ Y.erase p := by rw [hq0Set]; simp
  have hqEq : q = q0 := by
    have hmem : q ∈ ({q0} : Finset (Fin 67)) := by
      rw [← hq0Set]
      exact hqErase
    exact Finset.mem_singleton.mp hmem
  have hQContacts : bareContacts G H q ≤ 2 := by
    let N := H.filter (Bare G q)
    have hNsub : N ⊆ K := by
      intro x hxN
      have hxH := (mem_filter.mp hxN).1
      have hqx := (mem_filter.mp hxN).2
      have hxNotX : x ∈ X := by
        by_contra hxOut
        have hxY : x ∈ Y := mem_sdiff.mpr ⟨hxH, hxOut⟩
        by_cases hxp : x = p
        · subst x
          exact hNoBare (rank_twelve_no_eight_noA_large_z_bare_symm hqx)
        · have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨hxp, hxY⟩
          have hxq : x = q := by
            have hxmem : x ∈ ({q0} : Finset (Fin 67)) := by simpa [← hq0Set] using hxErase
            exact (Finset.mem_singleton.mp hxmem).trans hqEq.symm
          subst x
          exact G.irrefl hqx.1
      by_cases hxK : x ∈ K
      · exact hxK
      · by_cases hxZ : x ∈ Z
        · have hxR := hZsubsetR hxZ
          have hpx := (mem_filter.mp hxR).2
          have hRowCard : (H.filter (Bare G x)).card = 1 := by
            have hxV := (mem_filter.mp hxZ).2
            have hx8 := hxV.1
            have hx7 := hxV.2
            have hRowEq : bareContacts G H x + spokes G H x = bareDegree G x := by
              have hCut := (bare_row_cut (G := G) (H := H) x).1
              have hEq := (bare_row_cut (G := G) (H := H) x).2
              rw [← hEq]
              exact hCut
            change bareContacts G H x = 1
            omega
          have hpRow : p ∈ H.filter (Bare G x) := mem_filter.mpr
            ⟨hpH, rank_twelve_no_eight_noA_large_z_bare_symm hpx⟩
          have hqRow : q ∈ H.filter (Bare G x) := mem_filter.mpr
            ⟨hqH,
              rank_twelve_no_eight_noA_large_z_bare_symm hqx⟩
          have hpNeq : p ≠ q := (mem_erase.mp hqErase).1.symm
          have hTwo : ({p, q} : Finset (Fin 67)) ⊆ H.filter (Bare G x) := by
            intro y hy
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hpRow
            · exact hqRow
          have hTwoCard := card_le_card hTwo
          simp [hpNeq] at hTwoCard
          omega
        · have hzero := hRegular x hxNotX hxK hxZ
          have hqx' := rank_twelve_no_eight_noA_large_z_bare_symm hqx
          have hpos : 0 < bareContacts G H x := by
            change 0 < (H.filter (Bare G x)).card
            exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hqH, hqx'⟩⟩
          omega
    have hNcard : N.card ≤ K.card := card_le_card hNsub
    have hKtwo : K.card = 2 := by simpa [X, K] using hKCard
    calc
      (H.filter (Bare G q)).card = N.card := rfl
      _ ≤ K.card := hNcard
      _ = 2 := hKtwo
  have hRow : bareContacts G H q + spokes G H q = bareDegree G q := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) q
    rw [hEq] at hCut
    omega
  have hQSp : spokes G H q ≤ 7 := hSp q hqH
  have hGrade10 : bareDegree G q ≤ 10 := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp
    hqH
  by_contra! hgt
  have hcases : bareDegree G q = 9 ∨ bareDegree G q = 10 := by omega
  rcases hcases with h9 | h10
  · have hc7 : spokes G H q = 7 := by omega
    exact hNoA q (mem_sdiff.mp (mem_erase.mp hqErase).2 |>.1) h9 hc7
  · omega


open Classical in
/-- Crossing conservation for a width-ten hub with four high spokes.  The two
omitted highs are both adjacent to the hub; the marked budget forces the two
selected supports outside its neighborhood to supply both crossings to each. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4) :
    let X := I ∩ H
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    let K := X.filter (fun v => spokes G H v < 7)
    let E := K ∪ Z
    let Y := H \ X
    K.card = 2 ∧ Z.card = 4 ∧ (E \ (X.filter (Bare G p))).card = 2 ∧
      (∀ q ∈ Y.erase p, bareContacts G X q = 2) ∧
      (X.filter (Bare G p)) ⊆ E ∧
      (∀ q ∈ Y.erase p, X.filter (Bare G q) ⊆ E \ (X.filter (Bare G p))) := by
  classical
  dsimp
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let E := K ∪ Z
  let Y := H \ X
  let R := X.filter (Bare G p)
  have hXcard : X.card = 10 := by simpa [X] using hWidth
  have hZ : Z.card ≤ 4 := by simpa [X, Z] using hz
  have hDef : (∑ x ∈ X, (7 - spokes G H x)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKSub : K ⊆ X := filter_subset _ _
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hs := (mem_filter.mp hxK).2
    have heq := (mem_filter.mp hxZ).2.2
    omega
  have hKle : K.card ≤ 2 := by
    have hSum : (∑ x ∈ K, (7 - spokes G H x)) ≤ ∑ x ∈ X, (7 - spokes G H x) := by
      have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hKSub
      omega
    calc
      K.card = ∑ x ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ K, (7 - spokes G H x) := by
        apply sum_le_sum
        intro x hx
        have hs := hSp x (mem_inter.mp (mem_filter.mp hx).1).2
        have hlt := (mem_filter.mp hx).2
        omega
      _ ≤ ∑ x ∈ X, (7 - spokes G H x) := hSum
      _ ≤ 2 := hDef
  have hEcard : E.card ≤ 6 := by
    calc
      E.card = K.card + Z.card := by simp [E, card_union_of_disjoint hKZDisj]
      _ ≤ 6 := by omega
  have hRegular (x : Fin 67) (hxX : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hxX).2
    have hsp : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hs := hSp x hxH
      omega
    have hgrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hlow : bareDegree G x ≤ 7 := by
      by_contra! hgt
      have hc : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hc with h8 | h9 | h10
      · exact hxZ (mem_filter.mpr ⟨hxX, h8, hsp⟩)
      · exact hNoA x hxH h9 hsp
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five
          ctx hH hAlpha hSp hxH h10
        omega
    obtain ⟨hCut, hRow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hRow] at hCut
    omega
  have hRsub : R ⊆ E := by
    intro x hxR
    have hxX := (mem_filter.mp hxR).1
    by_cases hxK : x ∈ K
    · exact mem_union.mpr (Or.inl hxK)
    · by_cases hxZ : x ∈ Z
      · exact mem_union.mpr (Or.inr hxZ)
      · have hz0 := hRegular x hxX hxK hxZ
        have hpx := (mem_filter.mp hxR).2
        have hxp := rank_twelve_no_eight_noA_large_z_bare_symm hpx
        have hpRow : p ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hpH, hxp⟩
        have hpos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨p, hpRow⟩
        omega
  have hRcard' : R.card = 4 := by simpa [R, X] using hRcard
  have hEge : 4 ≤ E.card := by
    calc 4 = R.card := hRcard'.symm
    _ ≤ E.card := card_le_card hRsub
  have hPnotX : p ∉ X := by
    intro hpX
    have hB := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hNine : 9 ≤ X.card := by rw [hXcard]; omega
    have hSelected := hB.2.2 hNine p hpX
    omega
  have hPnotI : p ∉ I := by
    intro hpI
    exact hPnotX (mem_inter.mpr ⟨hpI, hpH⟩)
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hPnotX⟩
  have hYcard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    simpa [Y, hH, hXcard] using h
  have hYerase : (Y.erase p).card = 2 := by simp [hpY, hYcard]
  have hProw : bareContacts G H p = 6 := by
    obtain ⟨hCut, hRow⟩ := bare_row_cut (G := G) (H := H) p
    rw [hRow] at hCut
    omega
  have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
  have hPart' : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
    simpa [bareContacts, Y, X, inter_eq_right.mpr (show X ⊆ H from inter_subset_right)] using hPart
  have hXcontacts : bareContacts G X p = 4 := by change R.card = 4; exact hRcard'
  have hYcontacts : bareContacts G Y p = 2 := by omega
  have hYall : Y.filter (Bare G p) = Y.erase p := by
    apply Finset.eq_of_subset_of_card_le
      (show Y.filter (Bare G p) ⊆ Y.erase p from ?_) ?_
    · intro q hq
      have hqY := (mem_filter.mp hq).1
      have hqne : q ≠ p := by
        intro h
        subst q
        exact G.irrefl (mem_filter.mp hq).2.1
      exact mem_erase.mpr ⟨hqne, hqY⟩
    · rw [hYerase]
      change 2 ≤ (Y.filter (Bare G p)).card
      rw [show (Y.filter (Bare G p)).card = bareContacts G Y p by rfl, hYcontacts]
  have hQsub (q : Fin 67) (hq : q ∈ Y.erase p) : X.filter (Bare G q) ⊆ E \ R := by
    intro x hx
    have hxX := (mem_filter.mp hx).1
    have hqx := (mem_filter.mp hx).2
    have hqBare : Bare G p q := by
      have hqY : q ∈ Y.filter (Bare G p) := by rw [hYall]; exact hq
      exact (mem_filter.mp hqY).2
    have hxNotR : x ∉ R := by
      intro hxR
      have hpx := (mem_filter.mp hxR).2
      exact hqBare.2 ⟨x, hpx.1.symm, hqx.1.symm⟩
    have hxE : x ∈ E := by
      by_cases hxK : x ∈ K
      · exact mem_union.mpr (Or.inl hxK)
      · by_cases hxZ : x ∈ Z
        · exact mem_union.mpr (Or.inr hxZ)
        · have hz0 := hRegular x hxX hxK hxZ
          have hqx' := rank_twelve_no_eight_noA_large_z_bare_symm hqx
          have hqY := (mem_erase.mp hq).2
          have hqH := (mem_sdiff.mp hqY).1
          have hqRow : q ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hqH, hqx'⟩
          have hpos : 0 < bareContacts G H x := by
            change 0 < (H.filter (Bare G x)).card
            exact card_pos.mpr ⟨q, hqRow⟩
          omega
    exact mem_sdiff.mpr ⟨hxE, hxNotR⟩
  have hContactCap (q : Fin 67) (hq : q ∈ Y.erase p) :
      bareContacts G X q ≤ E.card - 4 := by
    have h := card_le_card (hQsub q hq)
    have hER : (E \ R).card = E.card - 4 := by
      have h' := card_sdiff_of_subset hRsub
      rw [hRcard'] at h'
      exact h'
    have hQ : (X.filter (Bare G q)).card = bareContacts G X q := rfl
    rw [hQ, hER] at h
    exact h
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
      (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hMark := ctx.marked_budget hI (mem_sdiff.mpr ⟨hpH, hPnotI⟩)
  have hMark' : effective G I + bareContacts G (I \ H) p + ManyHigh.spokeDeficit G H I +
      ManyHigh.markedShortage G H I p ≤ 96 := by simpa [hH, hI12, X, hXcard] using hMark
  have hSpDef : X.card + K.card ≤ ManyHigh.spokeDeficit G H I := by
    unfold ManyHigh.spokeDeficit
    have hKdelta : K.card ≤ ∑ x ∈ X, (7 - spokes G H x) := by
      calc
        K.card = ∑ x ∈ K, (1 : ℕ) := by simp
        _ ≤ ∑ x ∈ K, (7 - spokes G H x) := by
          apply sum_le_sum
          intro x hx
          have hlt := (mem_filter.mp hx).2
          omega
        _ ≤ ∑ x ∈ X, (7 - spokes G H x) := by
          have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hKSub
          omega
    have hEach (x : Fin 67) (hx : x ∈ X) :
        8 - spokes G H x = (7 - spokes G H x) + 1 := by
      have hs := hSp x (mem_inter.mp hx).2
      omega
    calc
      _ = (∑ x ∈ X, (7 - spokes G H x)) + X.card := by
        calc
          (∑ x ∈ X, (8 - spokes G H x)) = ∑ x ∈ X, ((7 - spokes G H x) + 1) := by
            apply sum_congr rfl hEach
          _ = (∑ x ∈ X, (7 - spokes G H x)) + X.card := by simp [sum_add_distrib]
      _ ≥ K.card + X.card := by omega
      _ = X.card + K.card := by omega
  have hBudget : K.card + ManyHigh.markedShortage G H I p ≤ 2 := by
    have hSpDef' : 10 + K.card ≤ ManyHigh.spokeDeficit G H I := by
      simpa [hXcard] using hSpDef
    omega
  have hShortLower : ∀ k : ℕ, K.card = k → k < 2 →
      2 * (2 - k) ≤ ManyHigh.markedShortage G H I p := by
    intro k hk hk2
    have hEupper : E.card ≤ k + 4 := by
      have hsum : E.card = K.card + Z.card := by
        simp [E, card_union_of_disjoint hKZDisj]
      rw [hsum, hk]
      omega
    have hERupper : (E \ R).card ≤ k := by
      have h' := card_sdiff_of_subset hRsub
      rw [hRcard'] at h'
      omega
    have hEachShort : ∀ q ∈ Y.erase p, 2 - bareContacts G X q ≥ 2 - k := by
      intro q hq
      have hc := hContactCap q hq
      omega
    unfold ManyHigh.markedShortage
    have hEraseMatch : (Y.erase p) = (H \ I).erase p := by
      ext q
      simp [Y, X, and_left_comm, and_comm]
    rw [← hEraseMatch]
    calc
      _ = ∑ q ∈ Y.erase p, (2 - k) := by simp [hYerase, Nat.mul_comm]
      _ ≤ ∑ q ∈ Y.erase p, (2 - bareContacts G X q) := by
        apply sum_le_sum
        intro q hq
        exact hEachShort q hq
  have hKge : 2 ≤ K.card := by
    by_contra! hk
    have hshort := hShortLower K.card rfl hk
    have hkcases : K.card = 0 ∨ K.card = 1 := by omega
    rcases hkcases with hk0 | hk1 <;> omega
  have hKexact : K.card = 2 := by omega
  have hShortZero : ManyHigh.markedShortage G H I p = 0 := by omega
  have hAllTwo : ∀ q ∈ Y.erase p, bareContacts G X q = 2 := by
    intro q hq
    have hqterm : 2 - bareContacts G X q ≤ ManyHigh.markedShortage G H I p := by
      unfold ManyHigh.markedShortage
      have hqY := (mem_erase.mp hq).2
      have hqH := (mem_sdiff.mp hqY).1
      have hqNotI : q ∉ I := by
        intro hqI
        exact (mem_sdiff.mp hqY).2 (mem_inter.mpr ⟨hqI, hqH⟩)
      have hqErase : q ∈ (H \ I).erase p :=
        mem_erase.mpr ⟨(mem_erase.mp hq).1, mem_sdiff.mpr ⟨hqH, hqNotI⟩⟩
      exact single_le_sum (s := (H \ I).erase p)
        (f := fun v => 2 - bareContacts G X v) (fun _ _ => Nat.zero_le _) hqErase
    have hle : 2 ≤ bareContacts G X q := by omega
    have hcap := hContactCap q hq
    have hEsmall : E.card ≤ 6 := hEcard
    have hRsubcard : 4 ≤ R.card := by rw [hRcard']
    have hERcard : (E \ R).card ≤ 2 := by
      have hh := card_sdiff_of_subset hRsub
      rw [hRcard'] at hh
      omega
    have hqcap : bareContacts G X q ≤ 2 := by omega
    omega
  have hEExact : E.card = 6 := by
    obtain ⟨q, hq⟩ := (Finset.card_pos.mp (by rw [hYerase]; omega) : (Y.erase p).Nonempty)
    have hq2 := hAllTwo q hq
    have hqcap := hContactCap q hq
    have hER := card_sdiff_of_subset hRsub
    rw [hRcard'] at hER
    have hcard : 2 ≤ (E \ R).card := by
      have hQcard : (X.filter (Bare G q)).card = 2 := by simpa [bareContacts] using hq2
      have hs := card_le_card (hQsub q hq)
      rw [hQcard] at hs
      omega
    omega
  have hZexact : Z.card = 4 := by
    have hsum : E.card = K.card + Z.card := by simp [E, card_union_of_disjoint hKZDisj]
    rw [hEExact, hKexact] at hsum
    omega
  have hERexact : (E \ R).card = 2 := by
    have hER := card_sdiff_of_subset hRsub
    rw [hEExact, hRcard'] at hER
    exact hER
  exact ⟨hKexact, hZexact, hERexact, hAllTwo, hRsub, hQsub⟩

open Classical in
/-- The width-ten four-spoke crossing profile guarantees that the hub sees a
selected V-high, providing the leaf needed for the side-swap probe. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_has_selected_V_leaf
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4) :
    ∃ v ∈ (I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7), Bare G p v := by
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let E := K ∪ Z
  let R := X.filter (Bare G p)
  have hProfile := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hKcard : K.card = 2 := hProfile.1
  have hRsub : R ⊆ E := hProfile.2.2.2.2.1
  have hRcard' : R.card = 4 := by simpa [R, X] using hRcard
  have hNonempty : (R ∩ Z).Nonempty := by
    by_contra hEmpty
    have hSub : R ⊆ K := by
      intro x hxR
      rcases mem_union.mp (hRsub hxR) with hxK | hxZ
      · exact hxK
      · exact False.elim (hEmpty ⟨x, mem_inter.mpr ⟨hxR, hxZ⟩⟩)
    have hCard := card_le_card hSub
    rw [hRcard', hKcard] at hCard
    omega
  obtain ⟨v, hv⟩ := hNonempty
  have hvZ : v ∈ Z := (mem_inter.mp hv).2
  have hpv : Bare G p v := (mem_filter.mp (mem_inter.mp hv).1).2
  refine ⟨v, ?_, hpv⟩
  simpa [X, Z] using hvZ

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_all_V_in_hub
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4) :
    (I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7) ⊆
      (I ∩ H).filter (Bare G p) := by
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let E := K ∪ Z
  let Y := H \ X
  let R := X.filter (Bare G p)
  have hProfile := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hAllTwo := hProfile.2.2.2.1
  have hRsub := hProfile.2.2.2.2.1
  have hQsub := hProfile.2.2.2.2.2
  have hERcard : (E \ R).card = 2 := by simpa [E, R, X] using hProfile.2.2.1
  have hKcard : K.card = 2 := hProfile.1
  have hZcard : Z.card = 4 := hProfile.2.1
  have hPnotX : p ∉ X := by
    intro hpX
    have hB := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hSelected := hB.2.2 (by simpa [X, hWidth]) p hpX
    omega
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hPnotX⟩
  have hYcard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    simpa [Y, X, hH, hWidth] using h
  have hYerase : (Y.erase p).card = 2 := by simp [hpY, hYcard]
  obtain ⟨q, r, hqr, hPair⟩ := card_eq_two.mp hYerase
  have hq : q ∈ Y.erase p := by rw [hPair]; simp
  have hr : r ∈ Y.erase p := by rw [hPair]; simp
  have hFilterEq (x : Fin 67) (hx : x ∈ Y.erase p) :
      X.filter (Bare G x) = E \ R := by
    apply Finset.eq_of_subset_of_card_le (hQsub x hx)
    rw [show (X.filter (Bare G x)).card = bareContacts G X x by rfl,
      hAllTwo x hx, hERcard]
  intro z hz
  let R := X.filter (Bare G p)
  have hzE : z ∈ E := mem_union.mpr (Or.inr hz)
  by_contra hzR
  have hzOut : z ∈ E \ R := mem_sdiff.mpr ⟨hzE, hzR⟩
  have hzq : z ∈ X.filter (Bare G q) := by rw [hFilterEq q hq]; exact hzOut
  have hzr : z ∈ X.filter (Bare G r) := by rw [hFilterEq r hr]; exact hzOut
  have hqH : q ∈ H := (mem_sdiff.mp (mem_erase.mp hq).2).1
  have hrH : r ∈ H := (mem_sdiff.mp (mem_erase.mp hr).2).1
  have hqz : Bare G q z := (mem_filter.mp hzq).2
  have hrz : Bare G r z := (mem_filter.mp hzr).2
  have hqRow : q ∈ H.filter (Bare G z) :=
    mem_filter.mpr ⟨hqH, rank_twelve_no_eight_noA_large_z_bare_symm hqz⟩
  have hrRow : r ∈ H.filter (Bare G z) :=
    mem_filter.mpr ⟨hrH, rank_twelve_no_eight_noA_large_z_bare_symm hrz⟩
  have hTwo : 2 ≤ bareContacts G H z := by
    change 2 ≤ (H.filter (Bare G z)).card
    have hsub : ({q, r} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hqRow
      · exact hrRow
    have hcard := card_le_card hsub
    have hpaircard : ({q, r} : Finset (Fin 67)).card = 2 := by simp [hqr]
    rw [hpaircard] at hcard
    exact hcard
  have hz8 := (mem_filter.mp hz).2.1
  have hz7 := (mem_filter.mp hz).2.2
  obtain ⟨hCut, hRow⟩ := bare_row_cut (G := G) (H := H) z
  rw [hRow] at hCut
  omega

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_K_crosses_each_omitted
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4) :
    let X := I ∩ H
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    let K := X.filter (fun v => spokes G H v < 7)
    let E := K ∪ Z
    let Y := H \ X
    ∀ q ∈ Y.erase p, K ⊆ X.filter (Bare G q) := by
  classical
  dsimp
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let E := K ∪ Z
  let Y := H \ X
  let R := X.filter (Bare G p)
  have hProfile := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hKcard : K.card = 2 := hProfile.1
  have hZcard : Z.card = 4 := hProfile.2.1
  have hERcard : (E \ R).card = 2 := by simpa [E, R, X] using hProfile.2.2.1
  have hAllTwo := hProfile.2.2.2.1
  have hQsub := hProfile.2.2.2.2.2
  have hRcard' : R.card = 4 := by simpa [R, X] using hRcard
  have hZsubR : Z ⊆ R := by
    simpa [Z, X, R] using rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_all_V_in_hub
      ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hZ_eq_R : Z = R :=
    Finset.eq_of_subset_of_card_le hZsubR (by rw [hRcard', hZcard])
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hlt := (mem_filter.mp hxK).2
    have hzgrade := (mem_filter.mp hxZ).2.2
    omega
  have hKsubOut : K ⊆ E \ R := by
    intro x hxK
    have hxE : x ∈ E := mem_union.mpr (Or.inl hxK)
    have hxNotR : x ∉ R := by
      intro hxR
      have hxZ : x ∈ Z := by simpa [hZ_eq_R] using hxR
      exact (Finset.disjoint_left.mp hKZDisj) hxK hxZ
    exact mem_sdiff.mpr ⟨hxE, hxNotR⟩
  have hK_eq_out : K = E \ R :=
    Finset.eq_of_subset_of_card_le hKsubOut (by rw [hKcard, hERcard])
  intro q hq
  have hQcard : (X.filter (Bare G q)).card = 2 := by
    change bareContacts G X q = 2
    exact hAllTwo q hq
  have hQeq : X.filter (Bare G q) = E \ R :=
    Finset.eq_of_subset_of_card_le (hQsub q hq) (by rw [hQcard, hERcard])
  have hEq : K = X.filter (Bare G q) := hK_eq_out.trans hQeq.symm
  intro x hxK
  rw [← hEq]
  exact hxK

open Classical in

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_V_leaf_successor
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4) :
    ∃ v ∈ (I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7),
      ∃ J : Finset (Fin 67), ∃ m : ℕ,
        Bare G p v ∧ G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        EnlargementChain (ManyHigh.bareRow G v) J m ∧ J.card = 8 + m ∧ m ≤ 4 ∧
        (J ∩ H).card ≤ 1 + 2 * m ∧ 1 ≤ m ∧
        7 - m ≤ bareContacts G (J \ H) v ∧ v ∉ J := by
  obtain ⟨v, hvZ, hpv⟩ :=
    rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_has_selected_V_leaf
      ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hvType := (mem_filter.mp hvZ).2
  obtain ⟨J, m, hJInd, hLocal, hChain, hJCard, hm4, hJHigh, hmPos, hRetained, hvNotJ⟩ :=
    rank_twelve_no_eight_noA_width_nine_V_leaf_local_successor_profile
      ctx hAlpha hvType.1 hvType.2 hpH hpv
  exact ⟨v, hvZ, J, m, hpv, hJInd, hLocal, hChain, hJCard, hm4, hJHigh,
    hmPos, hRetained, hvNotJ⟩

open Classical in
/-- A retained degree-ten hub makes the order-nine V-leaf terminal too dense:
the hub and at most two other highs contribute at most 26, while the marked
leaf forces five units of ordinary excess on top of the local-nine floor. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_nine_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hvZ : v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7))
    (hpv : Bare G p v)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ9 : J.card = 9)
    (hJHigh : (J ∩ H).card ≤ 3) (hpJ : p ∈ J) (hvNotJ : v ∉ J)
    (hRetained : 6 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hKcard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZcard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hRsubE : (X.filter (Bare G p)) ⊆ K ∪ Z := by simpa [X, K, Z] using hGeom.2.2.2.2.1
  have hRcard' : (X.filter (Bare G p)).card = 4 := by simpa [X] using hRcard
  have hZsubR : Z ⊆ X.filter (Bare G p) := by
    simpa [X, Z, K, Y] using
      rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_all_V_in_hub
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hZ_eq_R : Z = X.filter (Bare G p) :=
    Finset.eq_of_subset_of_card_le hZsubR (by rw [hZcard, hRcard'])
  have hR_eq_Z : X.filter (Bare G p) = Z := hZ_eq_R.symm
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hDef : (∑ x ∈ X, (7 - spokes G H x)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKDef : (∑ x ∈ K, (7 - spokes G H x)) ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hSub
    omega
  have hKSp (x : Fin 67) (hx : x ∈ K) : spokes G H x = 6 := by
    have hxlt := (mem_filter.mp hx).2
    have hSpokeCap := hSp x (mem_inter.mp (mem_filter.mp hx).1).2
    have hOne : 1 ≤ 7 - spokes G H x := by omega
    have hOther : ∑ y ∈ K.erase x, (7 - spokes G H y) ≥ 1 := by
      have hxK : x ∈ K := hx
      have hCardErase : (K.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxK, hKcard]
      have hsum1 : (∑ y ∈ K.erase x, (1 : ℕ)) = 1 := by simp [hCardErase]
      have hsumle : (∑ y ∈ K.erase x, (1 : ℕ)) ≤
          ∑ y ∈ K.erase x, (7 - spokes G H y) := by
        apply sum_le_sum
        intro y hy
        have hyK : y ∈ K := (Finset.mem_erase.mp hy).2
        have hlt' := (mem_filter.mp hyK).2
        have hc' := hSp y (mem_inter.mp (mem_filter.mp hyK).1).2
        omega
      have hOther' : 1 ≤ ∑ y ∈ K.erase x, (7 - spokes G H y) := by
        rw [← hsum1]
        exact hsumle
      exact hOther'
    have hSplit := sum_erase_add (s := K) (f := fun y => 7 - spokes G H y) hx
    omega
  have hXgrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 9 := by
    have h := hBudget.2.2 (by simp [X, hWidth] : 9 ≤ X.card) x hx
    exact h
  have hKgrade (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 8 := by
    have hxX := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxX).2
    have hxSp := hKSp x hx
    have hRow : bareContacts G H x ≤ 2 := by
      let N := H.filter (Bare G x)
      have hNsub : N ⊆ Y.erase p := by
        intro y hy
        have hyH := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        have hyX : y ∉ X := by
          intro hyX
          exact hI (mem_inter.mp hxX).1 (mem_inter.mp hyX).1 hyBare.1.ne hyBare.1
        have hyNeP : y ≠ p := by
          intro hyp
          subst y
          have hpR : x ∈ X.filter (Bare G p) :=
            mem_filter.mpr ⟨hxX, ⟨hyBare.1.symm, by
              intro ⟨w, hwx, hwp⟩
              exact hyBare.2 ⟨w, hwp, hwx⟩⟩⟩
          have hpZ : x ∈ Z := by simpa [hR_eq_Z] using hpR
          have hdisj : Disjoint K Z := by
            apply Finset.disjoint_left.mpr
            intro y hyK hyZ
            have hlt := (mem_filter.mp hyK).2
            have hseven := (mem_filter.mp hyZ).2.2
            omega
          exact (Finset.disjoint_left.mp hdisj) hx hpZ
        exact Finset.mem_erase.mpr ⟨hyNeP, Finset.mem_sdiff.mpr ⟨hyH, hyX⟩⟩
      have hNcard : N.card ≤ 2 := by
        calc
          N.card ≤ (Y.erase p).card := Finset.card_le_card hNsub
          _ = 2 := by
            have hYcard : Y.card = 3 := by
              have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
              rw [hH, hWidth] at h
              simpa [Y] using h
            have hpY : p ∈ Y := by
              apply Finset.mem_sdiff.mpr
              refine ⟨hpH, ?_⟩
              have hpX : p ∉ X := by
                intro hpX
                have hpGrade := hXgrade p hpX
                omega
              exact hpX
            rw [Finset.card_erase_of_mem hpY, hYcard]
      change N.card ≤ 2
      exact hNcard
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hpNotX : p ∉ X := by
    intro hpX
    have hpGrade := hXgrade p hpX
    omega
  have hYcard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := Finset.mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hPHigh : bareContacts G H p = 6 := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hPX : bareContacts G X p = 4 := by
    change (X.filter (Bare G p)).card = 4
    exact hRcard'
  have hPY : bareContacts G Y p = 2 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    have hSub : X ⊆ H := inter_subset_right
    have hPart' : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
      simpa [Y, inter_eq_right.mpr hSub] using hPart
    rw [hPHigh, hPX] at hPart'
    omega
  have hPAllY : ∀ q ∈ Y.erase p, Bare G p q := by
    intro q hq
    have hqY := (Finset.mem_erase.mp hq).2
    have hqNe := (Finset.mem_erase.mp hq).1
    have hFilterSub : Y.filter (Bare G p) ⊆ Y.erase p := by
      intro y hy
      have hyY := (mem_filter.mp hy).1
      have hyBare := (mem_filter.mp hy).2
      have hyNe : y ≠ p := by
        intro hEq
        subst y
        exact hyBare.1.ne rfl
      exact Finset.mem_erase.mpr ⟨hyNe, hyY⟩
    have hFilterCard : (Y.filter (Bare G p)).card = 2 := by
      change bareContacts G Y p = 2
      exact hPY
    have hEraseCard : (Y.erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hpY, hYcard]
    have hFilterEq : Y.filter (Bare G p) = Y.erase p :=
      Finset.eq_of_subset_of_card_le hFilterSub (by rw [hFilterCard, hEraseCard])
    have hqMem : q ∈ Y.filter (Bare G p) := by simpa [hFilterEq] using hq
    exact (mem_filter.mp hqMem).2
  have hpS : p ∈ S := mem_inter.mpr ⟨hpJ, hpH⟩
  have hOtherGrade (x : Fin 67) (hx : x ∈ S \ {p}) : bareDegree G x ≤ 8 := by
    have hxS := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxNeP : x ≠ p := by simpa using (mem_sdiff.mp hx).2
    by_cases hxY : x ∈ Y
    · have hxBare := hPAllY x (Finset.mem_erase.mpr ⟨hxNeP, hxY⟩)
      exact False.elim (hJInd hpJ hxJ hxBare.1.ne hxBare.1)
    · have hxX : x ∈ X := by
        by_contra hxX
        exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
      by_cases hxK : x ∈ K
      · exact hKgrade x hxK
      · by_cases hxZ : x ∈ Z
        · have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ
          have hpBare := (mem_filter.mp hxR).2
          exact False.elim (hJInd hpJ hxJ hpBare.1.ne hpBare.1)
        · have hxSp7 : spokes G H x = 7 := by
            have hxNotLt : ¬ spokes G H x < 7 := by
              intro hlt
              exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
            have hcap := hSp x hxH
            omega
          have hxNine := hXgrade x hxX
          by_contra! hb
          have hxGrade : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
          rcases hxGrade with hb8 | hb9
          · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hxSp7⟩)
          · exact hNoA x hxH hb9 hxSp7
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 10 + 8 * (S.card - 1) := by
    have hRest : (∑ x ∈ S \ {p}, bareDegree G x) ≤ 8 * (S \ {p}).card := by
      calc
        _ ≤ ∑ x ∈ S \ {p}, (8 : ℕ) := by
          apply sum_le_sum
          intro x hx
          exact hOtherGrade x hx
        _ = 8 * (S \ {p}).card := by simp [Nat.mul_comm]
    have hSplit := sum_sdiff (f := bareDegree G) (show ({p} : Finset (Fin 67)) ⊆ S from by simp [hpS])
    have hSum : (∑ x ∈ S \ {p}, bareDegree G x) + bareDegree G p =
        ∑ x ∈ S, bareDegree G x := by simpa using hSplit
    have hCard : (S \ {p}).card = S.card - 1 := by
      have h := card_sdiff_add_card_inter S ({p} : Finset (Fin 67))
      have hi : (S ∩ ({p} : Finset (Fin 67))).card = 1 := by simp [hpS]
      rw [hi] at h
      omega
    rw [← hSum, hp10]
    rw [hCard] at hRest
    omega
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
  have hSmin : 1 ≤ S.card := card_pos.mpr ⟨p, hpS⟩
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 56 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
      _ ≤ 5 * (J \ H).card + (10 + 8 * (S.card - 1)) := add_le_add hLowSum hHighSum
      _ = 5 * (9 - S.card) + (10 + 8 * (S.card - 1)) := by
        have hLowCard : (J \ H).card = 9 - S.card := by omega
        rw [hLowCard]
      _ ≤ 56 := by
        have hSle : S.card ≤ 3 := hJHigh
        have hScases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
        rcases hScases with hs | hs | hs
        · rw [hs]
          norm_num
        · rw [hs]
          norm_num
        · rw [hs]
  have hMarked : 7 ≤ bareContacts G J v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
    have hpBare : Bare G v p := by
      refine ⟨hpv.1.symm, ?_⟩
      rintro ⟨w, hwv, hwp⟩
      exact hpv.2 ⟨w, hwp, hwv⟩
    have hpContact : 1 ≤ bareContacts G (J ∩ H) v := by
      have hpMem : p ∈ (J ∩ H).filter (Bare G v) := mem_filter.mpr ⟨mem_inter.mpr ⟨hpJ, hpH⟩, hpBare⟩
      have hpPos : 0 < ((J ∩ H).filter (Bare G v)).card := card_pos.mpr ⟨p, hpMem⟩
      simpa [bareContacts] using hpPos
    omega
  have hFloor : 52 ≤ effective G J :=
    effective_floor_at_local_nine ctx.fourFree ctx.no14 hJInd hLocal hJ9
  change 52 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hEx : 5 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  omega

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_V_successor_cannot_retain_p_at_order_nine
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4) :
    ∀ v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7),
      ∀ J : Finset (Fin 67), ∀ m : ℕ, Bare G p v →
        G.IsIndepSet J → OrdinaryLocal G J →
        EnlargementChain (ManyHigh.bareRow G v) J m → J.card = 8 + m →
        m ≤ 4 → (J ∩ H).card ≤ 1 + 2 * m → 1 ≤ m →
        7 - m ≤ bareContacts G (J \ H) v → v ∉ J → p ∈ J → m ≠ 1 := by
  intro v hvZ J m hpv hJInd hLocal hChain hJCard hm4 hJHigh hmPos hRetained hvNotJ hpJ hm
  subst m
  have hJ9 : J.card = 9 := by simpa using hJCard
  have hJHigh' : (J ∩ H).card ≤ 3 := by simpa using hJHigh
  have hRetained' : 6 ≤ bareContacts G (J \ H) v := by simpa using hRetained
  exact rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_nine_impossible
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hvZ hpv
    hJInd hLocal hJ9 hJHigh' hpJ hvNotJ hRetained'

open Classical in
theorem rank_twelve_no_eight_noA_local_ten_raw_cap_65_with_marked_six_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ10 : J.card = 10)
    (hRaw : (∑ x ∈ J, bareDegree G x) ≤ 65) (hvNotJ : v ∉ J)
    (hMarked : 6 ≤ bareContacts G J v) : False := by
  have hFloor : 63 ≤ effective G J :=
    effective_floor_at_local_ten ctx.fourFree ctx.no14 hJInd hLocal hJ10
  change 63 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRawEq
  have hEx : 4 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  omega

open Classical in
/-- The four-spoke width-ten crossing profile bounds a local ten retaining p
by raw degree 65: only the two selected six-spoke anchors can exceed grade 7. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_ten_raw_cap
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hJInd : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hJHigh : (J ∩ H).card ≤ 5) (hpJ : p ∈ J) :
    (∑ x ∈ J, bareDegree G x) ≤ 65 := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hKcard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZcard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hRcard' : (X.filter (Bare G p)).card = 4 := by simpa [X] using hRcard
  have hZsubR : Z ⊆ X.filter (Bare G p) := by
    simpa [X, Z, K, Y] using
      rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_all_V_in_hub
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hZ_eq_R : Z = X.filter (Bare G p) :=
    Finset.eq_of_subset_of_card_le hZsubR (by rw [hZcard, hRcard'])
  have hR_eq_Z : X.filter (Bare G p) = Z := hZ_eq_R.symm
  have hDef : (∑ x ∈ X, (7 - spokes G H x)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKDef : (∑ x ∈ K, (7 - spokes G H x)) ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hSub
    omega
  have hKSp (x : Fin 67) (hx : x ∈ K) : spokes G H x = 6 := by
    have hxlt := (mem_filter.mp hx).2
    have hSpokeCap := hSp x (mem_inter.mp (mem_filter.mp hx).1).2
    have hOther : ∑ y ∈ K.erase x, (7 - spokes G H y) ≥ 1 := by
      have hCardErase : (K.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx, hKcard]
      have hsum1 : (∑ y ∈ K.erase x, (1 : ℕ)) = 1 := by simp [hCardErase]
      have hsumle : (∑ y ∈ K.erase x, (1 : ℕ)) ≤
          ∑ y ∈ K.erase x, (7 - spokes G H y) := by
        apply sum_le_sum
        intro y hy
        have hyK : y ∈ K := (Finset.mem_erase.mp hy).2
        have hylt := (mem_filter.mp hyK).2
        have hycap := hSp y (mem_inter.mp (mem_filter.mp hyK).1).2
        omega
      rw [← hsum1]
      exact hsumle
    have hOne : 1 ≤ 7 - spokes G H x := by omega
    have hSplit := sum_erase_add (s := K) (f := fun y => 7 - spokes G H y) hx
    omega
  have hXgrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 9 := by
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    exact hBudget.2.2 (by simp [X, hWidth] : 9 ≤ X.card) x hx
  have hpNotX : p ∉ X := by
    intro hpX
    have hpGrade := hXgrade p hpX
    omega
  have hYcard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := Finset.mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hPHigh : bareContacts G H p = 6 := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hPX : bareContacts G X p = 4 := by
    change (X.filter (Bare G p)).card = 4
    exact hRcard'
  have hPY : bareContacts G Y p = 2 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    have hSub : X ⊆ H := inter_subset_right
    have hPart' : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
      simpa [Y, inter_eq_right.mpr hSub] using hPart
    rw [hPHigh, hPX] at hPart'
    omega
  have hPAllY : ∀ q ∈ Y.erase p, Bare G p q := by
    intro q hq
    have hFilterSub : Y.filter (Bare G p) ⊆ Y.erase p := by
      intro y hy
      have hyY := (mem_filter.mp hy).1
      have hyBare := (mem_filter.mp hy).2
      have hyNe : y ≠ p := by
        intro hEq
        subst y
        exact hyBare.1.ne rfl
      exact Finset.mem_erase.mpr ⟨hyNe, hyY⟩
    have hFilterCard : (Y.filter (Bare G p)).card = 2 := by
      change bareContacts G Y p = 2
      exact hPY
    have hEraseCard : (Y.erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hpY, hYcard]
    have hFilterEq : Y.filter (Bare G p) = Y.erase p :=
      Finset.eq_of_subset_of_card_le hFilterSub (by rw [hFilterCard, hEraseCard])
    have hqMem : q ∈ Y.filter (Bare G p) := by simpa [hFilterEq] using hq
    exact (mem_filter.mp hqMem).2
  have hKgrade (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 8 := by
    have hxX := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxX).2
    have hxSp := hKSp x hx
    have hRow : bareContacts G H x ≤ 2 := by
      let N := H.filter (Bare G x)
      have hNsub : N ⊆ Y.erase p := by
        intro y hy
        have hyH := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        have hyX : y ∉ X := by
          intro hyX
          exact hI (mem_inter.mp hxX).1 (mem_inter.mp hyX).1 hyBare.1.ne hyBare.1
        have hyNeP : y ≠ p := by
          intro hyp
          subst y
          have hpR : x ∈ X.filter (Bare G p) :=
            mem_filter.mpr ⟨hxX, ⟨hyBare.1.symm, by
              intro ⟨w, hwx, hwp⟩
              exact hyBare.2 ⟨w, hwp, hwx⟩⟩⟩
          have hpZ : x ∈ Z := by simpa [hR_eq_Z] using hpR
          have hdisj : Disjoint K Z := by
            apply Finset.disjoint_left.mpr
            intro y hyK hyZ
            have hlt := (mem_filter.mp hyK).2
            have hseven := (mem_filter.mp hyZ).2.2
            omega
          exact (Finset.disjoint_left.mp hdisj) hx hpZ
        exact Finset.mem_erase.mpr ⟨hyNeP, Finset.mem_sdiff.mpr ⟨hyH, hyX⟩⟩
      have hYerase : (Y.erase p).card = 2 := by
        rw [Finset.card_erase_of_mem hpY, hYcard]
      change N.card ≤ 2
      calc
        N.card ≤ (Y.erase p).card := Finset.card_le_card hNsub
        _ = 2 := hYerase
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hpS : p ∈ S := mem_inter.mpr ⟨hpJ, hpH⟩
  have hOtherGrade (x : Fin 67) (hx : x ∈ S \ {p}) : bareDegree G x ≤ 8 := by
    have hxS := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxNeP : x ≠ p := by simpa using (mem_sdiff.mp hx).2
    by_cases hxY : x ∈ Y
    · have hxBare := hPAllY x (Finset.mem_erase.mpr ⟨hxNeP, hxY⟩)
      exact False.elim (hJInd hpJ hxJ hxBare.1.ne hxBare.1)
    · have hxX : x ∈ X := by
        by_contra hxX
        exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
      by_cases hxK : x ∈ K
      · exact hKgrade x hxK
      · by_cases hxZ : x ∈ Z
        · have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ
          have hpBare := (mem_filter.mp hxR).2
          exact False.elim (hJInd hpJ hxJ hpBare.1.ne hpBare.1)
        · have hxSp7 : spokes G H x = 7 := by
            have hxNotLt : ¬ spokes G H x < 7 := by
              intro hlt
              exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
            have hxCap := hSp x hxH
            omega
          have hxGrade := hXgrade x hxX
          by_contra! hb
          have hCases : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
          rcases hCases with hb8 | hb9
          · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hxSp7⟩)
          · exact hNoA x hxH hb9 hxSp7
  let D := (S \ {p}) ∩ K
  let U := (S \ {p}) \ K
  have hDsub : D ⊆ S \ {p} := inter_subset_left
  have hDcard : D.card ≤ 2 := by
    calc
      D.card ≤ K.card := card_le_card (inter_subset_right)
      _ = 2 := hKcard
  have hDsum : (∑ x ∈ D, bareDegree G x) ≤ 8 * D.card := by
    calc
      _ ≤ ∑ x ∈ D, (8 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hKgrade x (mem_inter.mp hx).2
      _ = 8 * D.card := by simp [Nat.mul_comm]
  have hUsum : (∑ x ∈ U, bareDegree G x) ≤ 7 * U.card := by
    calc
      _ ≤ ∑ x ∈ U, (7 : ℕ) := by
        apply sum_le_sum
        intro x hx
        have hxU := (mem_sdiff.mp hx).1
        have hxNotK := (mem_sdiff.mp hx).2
        have hxS := mem_sdiff.mp hxU
        have hxRest : x ∈ S \ {p} := hxU
        have hxGrade8 := hOtherGrade x hxRest
        have hxZ : x ∉ Z := by
          intro hxZ
          have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ
          have hpBare := (mem_filter.mp hxR).2
          exact hJInd hpJ (mem_inter.mp (mem_sdiff.mp hxRest).1).1 hpBare.1.ne hpBare.1
        have hxX : x ∈ X := by
          have hxH := (mem_inter.mp (mem_sdiff.mp hxRest).1).2
          have hxY : x ∉ Y := by
            intro hxY
            have hxNeP := (mem_sdiff.mp hxRest).2
            have hxBare := hPAllY x (Finset.mem_erase.mpr ⟨by simpa using hxNeP, hxY⟩)
            exact hJInd hpJ (mem_inter.mp (mem_sdiff.mp hxRest).1).1 hxBare.1.ne hxBare.1
          by_contra hxX
          exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
        have hxSp7 : spokes G H x = 7 := by
          have hxNotLt : ¬ spokes G H x < 7 := by
            intro hlt
            exact hxNotK (mem_filter.mpr ⟨hxX, hlt⟩)
          have hxCap := hSp x (mem_inter.mp hxX).2
          omega
        have hxGrade := hXgrade x hxX
        by_contra! hb
        have hCases : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
        rcases hCases with hb8 | hb9
        · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hxSp7⟩)
        · exact hNoA x (mem_inter.mp hxX).2 hb9 hxSp7
      _ = 7 * U.card := by simp [Nat.mul_comm]
  have hRestSplit : (∑ x ∈ D, bareDegree G x) + (∑ x ∈ U, bareDegree G x) =
      ∑ x ∈ S \ {p}, bareDegree G x := by
    have h := sum_sdiff (f := bareDegree G) hDsub
    have h' : (∑ x ∈ U, bareDegree G x) + (∑ x ∈ D, bareDegree G x) =
        ∑ x ∈ S \ {p}, bareDegree G x := by
      simpa [D, U, inter_comm, inter_left_comm, inter_assoc] using h
    omega
  have hRestCard : D.card + U.card = (S \ {p}).card := by
    have h := card_sdiff_add_card_inter (S \ {p}) K
    dsimp [D, U]
    simpa [inter_comm, inter_left_comm, inter_assoc] using h
  have hRestSum : (∑ x ∈ S \ {p}, bareDegree G x) ≤ 7 * (S \ {p}).card + 2 := by
    rw [← hRestSplit]
    rw [← hRestCard]
    calc
      _ ≤ 8 * D.card + 7 * U.card := add_le_add hDsum hUsum
      _ = 7 * (D.card + U.card) + D.card := by omega
      _ ≤ 7 * (D.card + U.card) + 2 := by omega
  have hRestCardP : (S \ {p}).card = S.card - 1 := by
    have h := card_sdiff_add_card_inter S ({p} : Finset (Fin 67))
    have hi : (S ∩ ({p} : Finset (Fin 67))).card = 1 := by simp [hpS]
    rw [hi] at h
    omega
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 10 + 7 * (S.card - 1) + 2 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show ({p} : Finset (Fin 67)) ⊆ S from by simp [hpS])
    have hSum : (∑ x ∈ S \ {p}, bareDegree G x) + bareDegree G p =
        ∑ x ∈ S, bareDegree G x := by simpa using hSplit
    rw [← hSum, hp10]
    rw [hRestCardP] at hRestSum
    omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hCard : (J \ H).card + S.card = 10 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ10] using h
  have hSmin : 1 ≤ S.card := card_pos.mpr ⟨p, hpS⟩
  have hSmax : S.card ≤ 5 := hJHigh
  have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  calc
    _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
    _ ≤ 5 * (J \ H).card + (10 + 7 * (S.card - 1) + 2) := add_le_add hLowSum hHighSum
    _ = 5 * (10 - S.card) + (10 + 7 * (S.card - 1) + 2) := by
      have hLowCard : (J \ H).card = 10 - S.card := by omega
      rw [hLowCard]
    _ ≤ 65 := by
      omega

open Classical in
/-- The crossing profile bounds the raw degree of a local eleven containing p.
by raw degree 65: only the two selected six-spoke anchors can exceed grade 7. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_eleven_raw_cap
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hJInd : G.IsIndepSet J) (hJeleven : J.card = 11)
    (hJHigh : (J ∩ H).card ≤ 7) (hpJ : p ∈ J) :
    (∑ x ∈ J, bareDegree G x) ≤ 74 := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hKcard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZcard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hRcard' : (X.filter (Bare G p)).card = 4 := by simpa [X] using hRcard
  have hZsubR : Z ⊆ X.filter (Bare G p) := by
    simpa [X, Z, K, Y] using
      rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_all_V_in_hub
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hZ_eq_R : Z = X.filter (Bare G p) :=
    Finset.eq_of_subset_of_card_le hZsubR (by rw [hZcard, hRcard'])
  have hR_eq_Z : X.filter (Bare G p) = Z := hZ_eq_R.symm
  have hDef : (∑ x ∈ X, (7 - spokes G H x)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKDef : (∑ x ∈ K, (7 - spokes G H x)) ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hSub
    omega
  have hKSp (x : Fin 67) (hx : x ∈ K) : spokes G H x = 6 := by
    have hxlt := (mem_filter.mp hx).2
    have hSpokeCap := hSp x (mem_inter.mp (mem_filter.mp hx).1).2
    have hOther : ∑ y ∈ K.erase x, (7 - spokes G H y) ≥ 1 := by
      have hCardErase : (K.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx, hKcard]
      have hsum1 : (∑ y ∈ K.erase x, (1 : ℕ)) = 1 := by simp [hCardErase]
      have hsumle : (∑ y ∈ K.erase x, (1 : ℕ)) ≤
          ∑ y ∈ K.erase x, (7 - spokes G H y) := by
        apply sum_le_sum
        intro y hy
        have hyK : y ∈ K := (Finset.mem_erase.mp hy).2
        have hylt := (mem_filter.mp hyK).2
        have hycap := hSp y (mem_inter.mp (mem_filter.mp hyK).1).2
        omega
      rw [← hsum1]
      exact hsumle
    have hOne : 1 ≤ 7 - spokes G H x := by omega
    have hSplit := sum_erase_add (s := K) (f := fun y => 7 - spokes G H y) hx
    omega
  have hXgrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 9 := by
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    exact hBudget.2.2 (by simp [X, hWidth] : 9 ≤ X.card) x hx
  have hpNotX : p ∉ X := by
    intro hpX
    have hpGrade := hXgrade p hpX
    omega
  have hYcard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := Finset.mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hPHigh : bareContacts G H p = 6 := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hPX : bareContacts G X p = 4 := by
    change (X.filter (Bare G p)).card = 4
    exact hRcard'
  have hPY : bareContacts G Y p = 2 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    have hSub : X ⊆ H := inter_subset_right
    have hPart' : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
      simpa [Y, inter_eq_right.mpr hSub] using hPart
    rw [hPHigh, hPX] at hPart'
    omega
  have hPAllY : ∀ q ∈ Y.erase p, Bare G p q := by
    intro q hq
    have hFilterSub : Y.filter (Bare G p) ⊆ Y.erase p := by
      intro y hy
      have hyY := (mem_filter.mp hy).1
      have hyBare := (mem_filter.mp hy).2
      have hyNe : y ≠ p := by
        intro hEq
        subst y
        exact hyBare.1.ne rfl
      exact Finset.mem_erase.mpr ⟨hyNe, hyY⟩
    have hFilterCard : (Y.filter (Bare G p)).card = 2 := by
      change bareContacts G Y p = 2
      exact hPY
    have hEraseCard : (Y.erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hpY, hYcard]
    have hFilterEq : Y.filter (Bare G p) = Y.erase p :=
      Finset.eq_of_subset_of_card_le hFilterSub (by rw [hFilterCard, hEraseCard])
    have hqMem : q ∈ Y.filter (Bare G p) := by simpa [hFilterEq] using hq
    exact (mem_filter.mp hqMem).2
  have hKgrade (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 8 := by
    have hxX := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxX).2
    have hxSp := hKSp x hx
    have hRow : bareContacts G H x ≤ 2 := by
      let N := H.filter (Bare G x)
      have hNsub : N ⊆ Y.erase p := by
        intro y hy
        have hyH := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        have hyX : y ∉ X := by
          intro hyX
          exact hI (mem_inter.mp hxX).1 (mem_inter.mp hyX).1 hyBare.1.ne hyBare.1
        have hyNeP : y ≠ p := by
          intro hyp
          subst y
          have hpR : x ∈ X.filter (Bare G p) :=
            mem_filter.mpr ⟨hxX, ⟨hyBare.1.symm, by
              intro ⟨w, hwx, hwp⟩
              exact hyBare.2 ⟨w, hwp, hwx⟩⟩⟩
          have hpZ : x ∈ Z := by simpa [hR_eq_Z] using hpR
          have hdisj : Disjoint K Z := by
            apply Finset.disjoint_left.mpr
            intro y hyK hyZ
            have hlt := (mem_filter.mp hyK).2
            have hseven := (mem_filter.mp hyZ).2.2
            omega
          exact (Finset.disjoint_left.mp hdisj) hx hpZ
        exact Finset.mem_erase.mpr ⟨hyNeP, Finset.mem_sdiff.mpr ⟨hyH, hyX⟩⟩
      have hYerase : (Y.erase p).card = 2 := by
        rw [Finset.card_erase_of_mem hpY, hYcard]
      change N.card ≤ 2
      calc
        N.card ≤ (Y.erase p).card := Finset.card_le_card hNsub
        _ = 2 := hYerase
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hpS : p ∈ S := mem_inter.mpr ⟨hpJ, hpH⟩
  have hOtherGrade (x : Fin 67) (hx : x ∈ S \ {p}) : bareDegree G x ≤ 8 := by
    have hxS := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxNeP : x ≠ p := by simpa using (mem_sdiff.mp hx).2
    by_cases hxY : x ∈ Y
    · have hxBare := hPAllY x (Finset.mem_erase.mpr ⟨hxNeP, hxY⟩)
      exact False.elim (hJInd hpJ hxJ hxBare.1.ne hxBare.1)
    · have hxX : x ∈ X := by
        by_contra hxX
        exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
      by_cases hxK : x ∈ K
      · exact hKgrade x hxK
      · by_cases hxZ : x ∈ Z
        · have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ
          have hpBare := (mem_filter.mp hxR).2
          exact False.elim (hJInd hpJ hxJ hpBare.1.ne hpBare.1)
        · have hxSp7 : spokes G H x = 7 := by
            have hxNotLt : ¬ spokes G H x < 7 := by
              intro hlt
              exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
            have hxCap := hSp x hxH
            omega
          have hxGrade := hXgrade x hxX
          by_contra! hb
          have hCases : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
          rcases hCases with hb8 | hb9
          · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hxSp7⟩)
          · exact hNoA x hxH hb9 hxSp7
  let D := (S \ {p}) ∩ K
  let U := (S \ {p}) \ K
  have hDsub : D ⊆ S \ {p} := inter_subset_left
  have hDcard : D.card ≤ 2 := by
    calc
      D.card ≤ K.card := card_le_card (inter_subset_right)
      _ = 2 := hKcard
  have hDsum : (∑ x ∈ D, bareDegree G x) ≤ 8 * D.card := by
    calc
      _ ≤ ∑ x ∈ D, (8 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hKgrade x (mem_inter.mp hx).2
      _ = 8 * D.card := by simp [Nat.mul_comm]
  have hUsum : (∑ x ∈ U, bareDegree G x) ≤ 7 * U.card := by
    calc
      _ ≤ ∑ x ∈ U, (7 : ℕ) := by
        apply sum_le_sum
        intro x hx
        have hxU := (mem_sdiff.mp hx).1
        have hxNotK := (mem_sdiff.mp hx).2
        have hxS := mem_sdiff.mp hxU
        have hxRest : x ∈ S \ {p} := hxU
        have hxGrade8 := hOtherGrade x hxRest
        have hxZ : x ∉ Z := by
          intro hxZ
          have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ
          have hpBare := (mem_filter.mp hxR).2
          exact hJInd hpJ (mem_inter.mp (mem_sdiff.mp hxRest).1).1 hpBare.1.ne hpBare.1
        have hxX : x ∈ X := by
          have hxH := (mem_inter.mp (mem_sdiff.mp hxRest).1).2
          have hxY : x ∉ Y := by
            intro hxY
            have hxNeP := (mem_sdiff.mp hxRest).2
            have hxBare := hPAllY x (Finset.mem_erase.mpr ⟨by simpa using hxNeP, hxY⟩)
            exact hJInd hpJ (mem_inter.mp (mem_sdiff.mp hxRest).1).1 hxBare.1.ne hxBare.1
          by_contra hxX
          exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
        have hxSp7 : spokes G H x = 7 := by
          have hxNotLt : ¬ spokes G H x < 7 := by
            intro hlt
            exact hxNotK (mem_filter.mpr ⟨hxX, hlt⟩)
          have hxCap := hSp x (mem_inter.mp hxX).2
          omega
        have hxGrade := hXgrade x hxX
        by_contra! hb
        have hCases : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
        rcases hCases with hb8 | hb9
        · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hxSp7⟩)
        · exact hNoA x (mem_inter.mp hxX).2 hb9 hxSp7
      _ = 7 * U.card := by simp [Nat.mul_comm]
  have hRestSplit : (∑ x ∈ D, bareDegree G x) + (∑ x ∈ U, bareDegree G x) =
      ∑ x ∈ S \ {p}, bareDegree G x := by
    have h := sum_sdiff (f := bareDegree G) hDsub
    have h' : (∑ x ∈ U, bareDegree G x) + (∑ x ∈ D, bareDegree G x) =
        ∑ x ∈ S \ {p}, bareDegree G x := by
      simpa [D, U, inter_comm, inter_left_comm, inter_assoc] using h
    omega
  have hRestCard : D.card + U.card = (S \ {p}).card := by
    have h := card_sdiff_add_card_inter (S \ {p}) K
    dsimp [D, U]
    simpa [inter_comm, inter_left_comm, inter_assoc] using h
  have hRestSum : (∑ x ∈ S \ {p}, bareDegree G x) ≤ 7 * (S \ {p}).card + 2 := by
    rw [← hRestSplit]
    rw [← hRestCard]
    calc
      _ ≤ 8 * D.card + 7 * U.card := add_le_add hDsum hUsum
      _ = 7 * (D.card + U.card) + D.card := by omega
      _ ≤ 7 * (D.card + U.card) + 2 := by omega
  have hRestCardP : (S \ {p}).card = S.card - 1 := by
    have h := card_sdiff_add_card_inter S ({p} : Finset (Fin 67))
    have hi : (S ∩ ({p} : Finset (Fin 67))).card = 1 := by simp [hpS]
    rw [hi] at h
    omega
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 10 + 7 * (S.card - 1) + 2 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show ({p} : Finset (Fin 67)) ⊆ S from by simp [hpS])
    have hSum : (∑ x ∈ S \ {p}, bareDegree G x) + bareDegree G p =
        ∑ x ∈ S, bareDegree G x := by simpa using hSplit
    rw [← hSum, hp10]
    rw [hRestCardP] at hRestSum
    omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hCard : (J \ H).card + S.card = 11 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJeleven] using h
  have hSmin : 1 ≤ S.card := card_pos.mpr ⟨p, hpS⟩
  have hSmax : S.card ≤ 7 := hJHigh
  have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  calc
    _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
    _ ≤ 5 * (J \ H).card + (10 + 7 * (S.card - 1) + 2) := add_le_add hLowSum hHighSum
    _ = 5 * (11 - S.card) + (10 + 7 * (S.card - 1) + 2) := by
      have hLowCard : (J \ H).card = 11 - S.card := by omega
      rw [hLowCard]
    _ ≤ 74 := by
      omega


open Classical in
/-- The crossing profile bounds the raw degree of a local twelve containing p.
by raw degree 65: only the two selected six-spoke anchors can exceed grade 7. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_twelve_raw_cap
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hJInd : G.IsIndepSet J) (hJtwelve : J.card = 12)
    (hJHigh : (J ∩ H).card ≤ 9) (hpJ : p ∈ J) :
    (∑ x ∈ J, bareDegree G x) ≤ 83 := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hKcard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZcard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hRcard' : (X.filter (Bare G p)).card = 4 := by simpa [X] using hRcard
  have hZsubR : Z ⊆ X.filter (Bare G p) := by
    simpa [X, Z, K, Y] using
      rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_all_V_in_hub
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hZ_eq_R : Z = X.filter (Bare G p) :=
    Finset.eq_of_subset_of_card_le hZsubR (by rw [hZcard, hRcard'])
  have hR_eq_Z : X.filter (Bare G p) = Z := hZ_eq_R.symm
  have hDef : (∑ x ∈ X, (7 - spokes G H x)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKDef : (∑ x ∈ K, (7 - spokes G H x)) ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hSub
    omega
  have hKSp (x : Fin 67) (hx : x ∈ K) : spokes G H x = 6 := by
    have hxlt := (mem_filter.mp hx).2
    have hSpokeCap := hSp x (mem_inter.mp (mem_filter.mp hx).1).2
    have hOther : ∑ y ∈ K.erase x, (7 - spokes G H y) ≥ 1 := by
      have hCardErase : (K.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx, hKcard]
      have hsum1 : (∑ y ∈ K.erase x, (1 : ℕ)) = 1 := by simp [hCardErase]
      have hsumle : (∑ y ∈ K.erase x, (1 : ℕ)) ≤
          ∑ y ∈ K.erase x, (7 - spokes G H y) := by
        apply sum_le_sum
        intro y hy
        have hyK : y ∈ K := (Finset.mem_erase.mp hy).2
        have hylt := (mem_filter.mp hyK).2
        have hycap := hSp y (mem_inter.mp (mem_filter.mp hyK).1).2
        omega
      rw [← hsum1]
      exact hsumle
    have hOne : 1 ≤ 7 - spokes G H x := by omega
    have hSplit := sum_erase_add (s := K) (f := fun y => 7 - spokes G H y) hx
    omega
  have hXgrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 9 := by
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    exact hBudget.2.2 (by simp [X, hWidth] : 9 ≤ X.card) x hx
  have hpNotX : p ∉ X := by
    intro hpX
    have hpGrade := hXgrade p hpX
    omega
  have hYcard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := Finset.mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hPHigh : bareContacts G H p = 6 := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hPX : bareContacts G X p = 4 := by
    change (X.filter (Bare G p)).card = 4
    exact hRcard'
  have hPY : bareContacts G Y p = 2 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    have hSub : X ⊆ H := inter_subset_right
    have hPart' : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
      simpa [Y, inter_eq_right.mpr hSub] using hPart
    rw [hPHigh, hPX] at hPart'
    omega
  have hPAllY : ∀ q ∈ Y.erase p, Bare G p q := by
    intro q hq
    have hFilterSub : Y.filter (Bare G p) ⊆ Y.erase p := by
      intro y hy
      have hyY := (mem_filter.mp hy).1
      have hyBare := (mem_filter.mp hy).2
      have hyNe : y ≠ p := by
        intro hEq
        subst y
        exact hyBare.1.ne rfl
      exact Finset.mem_erase.mpr ⟨hyNe, hyY⟩
    have hFilterCard : (Y.filter (Bare G p)).card = 2 := by
      change bareContacts G Y p = 2
      exact hPY
    have hEraseCard : (Y.erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hpY, hYcard]
    have hFilterEq : Y.filter (Bare G p) = Y.erase p :=
      Finset.eq_of_subset_of_card_le hFilterSub (by rw [hFilterCard, hEraseCard])
    have hqMem : q ∈ Y.filter (Bare G p) := by simpa [hFilterEq] using hq
    exact (mem_filter.mp hqMem).2
  have hKgrade (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 8 := by
    have hxX := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxX).2
    have hxSp := hKSp x hx
    have hRow : bareContacts G H x ≤ 2 := by
      let N := H.filter (Bare G x)
      have hNsub : N ⊆ Y.erase p := by
        intro y hy
        have hyH := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        have hyX : y ∉ X := by
          intro hyX
          exact hI (mem_inter.mp hxX).1 (mem_inter.mp hyX).1 hyBare.1.ne hyBare.1
        have hyNeP : y ≠ p := by
          intro hyp
          subst y
          have hpR : x ∈ X.filter (Bare G p) :=
            mem_filter.mpr ⟨hxX, ⟨hyBare.1.symm, by
              intro ⟨w, hwx, hwp⟩
              exact hyBare.2 ⟨w, hwp, hwx⟩⟩⟩
          have hpZ : x ∈ Z := by simpa [hR_eq_Z] using hpR
          have hdisj : Disjoint K Z := by
            apply Finset.disjoint_left.mpr
            intro y hyK hyZ
            have hlt := (mem_filter.mp hyK).2
            have hseven := (mem_filter.mp hyZ).2.2
            omega
          exact (Finset.disjoint_left.mp hdisj) hx hpZ
        exact Finset.mem_erase.mpr ⟨hyNeP, Finset.mem_sdiff.mpr ⟨hyH, hyX⟩⟩
      have hYerase : (Y.erase p).card = 2 := by
        rw [Finset.card_erase_of_mem hpY, hYcard]
      change N.card ≤ 2
      calc
        N.card ≤ (Y.erase p).card := Finset.card_le_card hNsub
        _ = 2 := hYerase
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hpS : p ∈ S := mem_inter.mpr ⟨hpJ, hpH⟩
  have hOtherGrade (x : Fin 67) (hx : x ∈ S \ {p}) : bareDegree G x ≤ 8 := by
    have hxS := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxNeP : x ≠ p := by simpa using (mem_sdiff.mp hx).2
    by_cases hxY : x ∈ Y
    · have hxBare := hPAllY x (Finset.mem_erase.mpr ⟨hxNeP, hxY⟩)
      exact False.elim (hJInd hpJ hxJ hxBare.1.ne hxBare.1)
    · have hxX : x ∈ X := by
        by_contra hxX
        exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
      by_cases hxK : x ∈ K
      · exact hKgrade x hxK
      · by_cases hxZ : x ∈ Z
        · have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ
          have hpBare := (mem_filter.mp hxR).2
          exact False.elim (hJInd hpJ hxJ hpBare.1.ne hpBare.1)
        · have hxSp7 : spokes G H x = 7 := by
            have hxNotLt : ¬ spokes G H x < 7 := by
              intro hlt
              exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
            have hxCap := hSp x hxH
            omega
          have hxGrade := hXgrade x hxX
          by_contra! hb
          have hCases : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
          rcases hCases with hb8 | hb9
          · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hxSp7⟩)
          · exact hNoA x hxH hb9 hxSp7
  let D := (S \ {p}) ∩ K
  let U := (S \ {p}) \ K
  have hDsub : D ⊆ S \ {p} := inter_subset_left
  have hDcard : D.card ≤ 2 := by
    calc
      D.card ≤ K.card := card_le_card (inter_subset_right)
      _ = 2 := hKcard
  have hDsum : (∑ x ∈ D, bareDegree G x) ≤ 8 * D.card := by
    calc
      _ ≤ ∑ x ∈ D, (8 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hKgrade x (mem_inter.mp hx).2
      _ = 8 * D.card := by simp [Nat.mul_comm]
  have hUsum : (∑ x ∈ U, bareDegree G x) ≤ 7 * U.card := by
    calc
      _ ≤ ∑ x ∈ U, (7 : ℕ) := by
        apply sum_le_sum
        intro x hx
        have hxU := (mem_sdiff.mp hx).1
        have hxNotK := (mem_sdiff.mp hx).2
        have hxS := mem_sdiff.mp hxU
        have hxRest : x ∈ S \ {p} := hxU
        have hxGrade8 := hOtherGrade x hxRest
        have hxZ : x ∉ Z := by
          intro hxZ
          have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ
          have hpBare := (mem_filter.mp hxR).2
          exact hJInd hpJ (mem_inter.mp (mem_sdiff.mp hxRest).1).1 hpBare.1.ne hpBare.1
        have hxX : x ∈ X := by
          have hxH := (mem_inter.mp (mem_sdiff.mp hxRest).1).2
          have hxY : x ∉ Y := by
            intro hxY
            have hxNeP := (mem_sdiff.mp hxRest).2
            have hxBare := hPAllY x (Finset.mem_erase.mpr ⟨by simpa using hxNeP, hxY⟩)
            exact hJInd hpJ (mem_inter.mp (mem_sdiff.mp hxRest).1).1 hxBare.1.ne hxBare.1
          by_contra hxX
          exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
        have hxSp7 : spokes G H x = 7 := by
          have hxNotLt : ¬ spokes G H x < 7 := by
            intro hlt
            exact hxNotK (mem_filter.mpr ⟨hxX, hlt⟩)
          have hxCap := hSp x (mem_inter.mp hxX).2
          omega
        have hxGrade := hXgrade x hxX
        by_contra! hb
        have hCases : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
        rcases hCases with hb8 | hb9
        · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hxSp7⟩)
        · exact hNoA x (mem_inter.mp hxX).2 hb9 hxSp7
      _ = 7 * U.card := by simp [Nat.mul_comm]
  have hRestSplit : (∑ x ∈ D, bareDegree G x) + (∑ x ∈ U, bareDegree G x) =
      ∑ x ∈ S \ {p}, bareDegree G x := by
    have h := sum_sdiff (f := bareDegree G) hDsub
    have h' : (∑ x ∈ U, bareDegree G x) + (∑ x ∈ D, bareDegree G x) =
        ∑ x ∈ S \ {p}, bareDegree G x := by
      simpa [D, U, inter_comm, inter_left_comm, inter_assoc] using h
    omega
  have hRestCard : D.card + U.card = (S \ {p}).card := by
    have h := card_sdiff_add_card_inter (S \ {p}) K
    dsimp [D, U]
    simpa [inter_comm, inter_left_comm, inter_assoc] using h
  have hRestSum : (∑ x ∈ S \ {p}, bareDegree G x) ≤ 7 * (S \ {p}).card + 2 := by
    rw [← hRestSplit]
    rw [← hRestCard]
    calc
      _ ≤ 8 * D.card + 7 * U.card := add_le_add hDsum hUsum
      _ = 7 * (D.card + U.card) + D.card := by omega
      _ ≤ 7 * (D.card + U.card) + 2 := by omega
  have hRestCardP : (S \ {p}).card = S.card - 1 := by
    have h := card_sdiff_add_card_inter S ({p} : Finset (Fin 67))
    have hi : (S ∩ ({p} : Finset (Fin 67))).card = 1 := by simp [hpS]
    rw [hi] at h
    omega
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 10 + 7 * (S.card - 1) + 2 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show ({p} : Finset (Fin 67)) ⊆ S from by simp [hpS])
    have hSum : (∑ x ∈ S \ {p}, bareDegree G x) + bareDegree G p =
        ∑ x ∈ S, bareDegree G x := by simpa using hSplit
    rw [← hSum, hp10]
    rw [hRestCardP] at hRestSum
    omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hCard : (J \ H).card + S.card = 12 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJtwelve] using h
  have hSmin : 1 ≤ S.card := card_pos.mpr ⟨p, hpS⟩
  have hSmax : S.card ≤ 9 := hJHigh
  have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  calc
    _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
    _ ≤ 5 * (J \ H).card + (10 + 7 * (S.card - 1) + 2) := add_le_add hLowSum hHighSum
    _ = 5 * (12 - S.card) + (10 + 7 * (S.card - 1) + 2) := by
      have hLowCard : (J \ H).card = 12 - S.card := by omega
      rw [hLowCard]
    _ ≤ 83 := by
      omega

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_ten_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ10 : J.card = 10)
    (hJHigh : (J ∩ H).card ≤ 5) (hpJ : p ∈ J) (hvNotJ : v ∉ J)
    (hRetained : 5 ≤ bareContacts G (J \ H) v) (hpv : Bare G p v) : False := by
  have hRaw := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_ten_raw_cap
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hJ10 hJHigh hpJ
  have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
  change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
  have hpBare : Bare G v p := by
    refine ⟨hpv.1.symm, ?_⟩
    rintro ⟨w, hwv, hwp⟩
    exact hpv.2 ⟨w, hwp, hwv⟩
  have hpContact : 1 ≤ bareContacts G (J ∩ H) v := by
    have hpMem : p ∈ (J ∩ H).filter (Bare G v) :=
      mem_filter.mpr ⟨mem_inter.mpr ⟨hpJ, hpH⟩, hpBare⟩
    have hpPos : 0 < ((J ∩ H).filter (Bare G v)).card := card_pos.mpr ⟨p, hpMem⟩
    simpa [bareContacts] using hpPos
  have hMarked : 6 ≤ bareContacts G J v := by omega
  exact rank_twelve_no_eight_noA_local_ten_raw_cap_65_with_marked_six_impossible
    ctx hJInd hLocal hJ10 hRaw hvNotJ hMarked

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_V_successor_cannot_retain_p_at_order_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4) :
    ∀ v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7),
      ∀ J : Finset (Fin 67), ∀ m : ℕ, Bare G p v →
        G.IsIndepSet J → OrdinaryLocal G J →
        EnlargementChain (ManyHigh.bareRow G v) J m → J.card = 8 + m →
        m ≤ 4 → (J ∩ H).card ≤ 1 + 2 * m → 1 ≤ m →
        7 - m ≤ bareContacts G (J \ H) v → v ∉ J → p ∈ J → m ≠ 2 := by
  intro v hvZ J m hpv hJInd hLocal hChain hJCard hm4 hJHigh hmPos hRetained hvNotJ hpJ hm
  subst m
  have hJ10 : J.card = 10 := by simpa using hJCard
  have hJHigh' : (J ∩ H).card ≤ 5 := by simpa using hJHigh
  have hRetained' : 5 ≤ bareContacts G (J \ H) v := by simpa using hRetained
  exact rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_ten_impossible
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hLocal hJ10
    hJHigh' hpJ hvNotJ hRetained' hpv

open Classical in
/-- In the width-ten four-spoke profile, dropping p from a local nine still
forces raw degree 56 and then a second omitted high contributes extra excess. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_nine_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ9 : J.card = 9)
    (hJHigh : (J ∩ H).card ≤ 3) (hpNotJ : p ∉ J) (hvNotJ : v ∉ J)
    (hRetained : 6 ≤ bareContacts G (J \ H) v) (hvZ : v ∈ (I ∩ H).filter
      (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)) (hpv : Bare G p v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  let Q := Y.erase p
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hKcard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZcard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hRcard' : (X.filter (Bare G p)).card = 4 := by simpa [X] using hRcard
  have hZsubR : Z ⊆ X.filter (Bare G p) := by
    simpa [X, Z, K, Y] using
      rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_all_V_in_hub
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hZ_eq_R : Z = X.filter (Bare G p) :=
    Finset.eq_of_subset_of_card_le hZsubR (by rw [hZcard, hRcard'])
  have hR_eq_Z : X.filter (Bare G p) = Z := hZ_eq_R.symm
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hxlt := (mem_filter.mp hxK).2
    have hx7 := (mem_filter.mp hxZ).2.2
    omega
  have hDef : (∑ x ∈ X, (7 - spokes G H x)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKDef : (∑ x ∈ K, (7 - spokes G H x)) ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hSub
    omega
  have hKSp (x : Fin 67) (hx : x ∈ K) : spokes G H x = 6 := by
    have hxlt := (mem_filter.mp hx).2
    have hxcap := hSp x (mem_inter.mp (mem_filter.mp hx).1).2
    have hOther : ∑ y ∈ K.erase x, (7 - spokes G H y) ≥ 1 := by
      have hErase : (K.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx, hKcard]
      have hOneSum : (∑ y ∈ K.erase x, (1 : ℕ)) = 1 := by simp [hErase]
      have hLe : (∑ y ∈ K.erase x, (1 : ℕ)) ≤
          ∑ y ∈ K.erase x, (7 - spokes G H y) := by
        apply sum_le_sum
        intro y hy
        have hyK := (Finset.mem_erase.mp hy).2
        have hylt := (mem_filter.mp hyK).2
        have hycap := hSp y (mem_inter.mp (mem_filter.mp hyK).1).2
        omega
      rw [← hOneSum]
      exact hLe
    have hOne : 1 ≤ 7 - spokes G H x := by omega
    have hSplit := sum_erase_add (s := K) (f := fun y => 7 - spokes G H y) hx
    omega
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hXgrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 9 :=
    hBudget.2.2 (by simp [X, hWidth] : 9 ≤ X.card) x hx
  have hpNotX : p ∉ X := by
    intro hpX
    have h := hXgrade p hpX
    omega
  have hYcard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := Finset.mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hQcard : Q.card = 2 := by
    rw [Finset.card_erase_of_mem hpY, hYcard]
  have hPHigh : bareContacts G H p = 6 := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hPX : bareContacts G X p = 4 := by
    change (X.filter (Bare G p)).card = 4
    exact hRcard'
  have hPY : bareContacts G Y p = 2 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    have hSub : X ⊆ H := inter_subset_right
    have hPart' : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
      simpa [Y, inter_eq_right.mpr hSub] using hPart
    rw [hPHigh, hPX] at hPart'
    omega
  have hPAllQ : ∀ q ∈ Q, Bare G p q := by
    intro q hq
    have hFilterSub : Y.filter (Bare G p) ⊆ Q := by
      intro y hy
      have hyY := (mem_filter.mp hy).1
      have hyBare := (mem_filter.mp hy).2
      have hyNe : y ≠ p := by
        intro heq
        subst y
        exact hyBare.1.ne rfl
      exact Finset.mem_erase.mpr ⟨hyNe, hyY⟩
    have hFilterCard : (Y.filter (Bare G p)).card = 2 := by
      change bareContacts G Y p = 2
      exact hPY
    have hFilterEq : Y.filter (Bare G p) = Q :=
      Finset.eq_of_subset_of_card_le hFilterSub (by rw [hFilterCard, hQcard])
    have hqMem : q ∈ Y.filter (Bare G p) := by simpa [Q, hFilterEq] using hq
    exact (mem_filter.mp hqMem).2
  have hPContactQ : bareContacts G Q p = 2 := by
    change (Q.filter (Bare G p)).card = 2
    have hEq : Q.filter (Bare G p) = Q := by
      apply Finset.Subset.antisymm
      · exact filter_subset _ _
      · intro q hq
        exact mem_filter.mpr ⟨hq, hPAllQ q hq⟩
    rw [hEq, hQcard]
  have hKgrade (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 8 := by
    have hxX := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxX).2
    have hxSp := hKSp x hx
    have hRow : bareContacts G H x ≤ 2 := by
      let N := H.filter (Bare G x)
      have hNsub : N ⊆ Q := by
        intro y hy
        have hyH := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        have hyX : y ∉ X := by
          intro hyX
          exact hI (mem_inter.mp hxX).1 (mem_inter.mp hyX).1 hyBare.1.ne hyBare.1
        have hyNeP : y ≠ p := by
          intro hyp
          subst y
          have hpR : x ∈ X.filter (Bare G p) :=
            mem_filter.mpr ⟨hxX, ⟨hyBare.1.symm, by
              intro ⟨w, hwx, hwp⟩
              exact hyBare.2 ⟨w, hwp, hwx⟩⟩⟩
          have hpZ : x ∈ Z := by simpa [hR_eq_Z] using hpR
          exact (Finset.disjoint_left.mp hKZDisj) hx hpZ
        exact Finset.mem_erase.mpr ⟨hyNeP, Finset.mem_sdiff.mpr ⟨hyH, hyX⟩⟩
      have hNcard : N.card ≤ 2 := by
        calc
          N.card ≤ Q.card := Finset.card_le_card hNsub
          _ = 2 := hQcard
      change N.card ≤ 2
      exact hNcard
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hRegularGrade (x : Fin 67) (hx : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareDegree G x ≤ 7 := by
    have hxH := (mem_inter.mp hx).2
    have hxSp : spokes G H x = 7 := by
      have hxNotLt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hx, hlt⟩)
      have hxCap := hSp x hxH
      omega
    have hxGrade := hXgrade x hx
    by_contra! hbad
    have hcases : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
    rcases hcases with hb8 | hb9
    · exact hxZ (mem_filter.mpr ⟨hx, hb8, hxSp⟩)
    · exact hNoA x hxH hb9 hxSp
  have hQHigh (q : Fin 67) (hq : q ∈ Q) : bareDegree G q ≤ 9 := by
    have hContactsX : bareContacts G X q = 2 := by
      have h := hGeom.2.2.2.1 q hq
      simpa [X, Y, Q] using h
    have hContactsY : bareContacts G Y q ≤ 1 := by
      let N := Y.filter (Bare G q)
      have hNsub : N ⊆ ({p} : Finset (Fin 67)) := by
        intro y hy
        have hyY := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        by_cases hyp : y = p
        · simpa [hyp] using (Finset.mem_singleton_self p)
        · have hyQ : y ∈ Q := Finset.mem_erase.mpr ⟨by
            intro hyEq
            subst y
            exact hyp rfl, hyY⟩
          have hqp : Bare G q p := by
            have hqp0 := hPAllQ q hq
            refine ⟨hqp0.1.symm, ?_⟩
            rintro ⟨w, hwq, hwp⟩
            exact hqp0.2 ⟨w, hwp, hwq⟩
          have hypBare := hPAllQ y hyQ
          exact False.elim (hqp.2 ⟨y, hyBare.1.symm, hypBare.1.symm⟩)
      have hNcard : N.card ≤ 1 := by
        calc
          N.card ≤ ({p} : Finset (Fin 67)).card := Finset.card_le_card hNsub
          _ = 1 := by simp
      change N.card ≤ 1
      exact hNcard
    have hContactsH : bareContacts G H q ≤ 3 := by
      have hPart := bareContacts_partition (G := G) (I := H) (H := X) q
      have hSub : X ⊆ H := inter_subset_right
      have hPart' : bareContacts G Y q + bareContacts G X q = bareContacts G H q := by
        simpa [Y, inter_eq_right.mpr hSub] using hPart
      omega
    have hGrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp (mem_sdiff.mp
      (Finset.mem_erase.mp hq).2).1
    by_contra! h10
    have hb10 : bareDegree G q = 10 := by omega
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp
      (mem_sdiff.mp (Finset.mem_erase.mp hq).2).1 hb10
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) q
    rw [hEq] at hCut
    omega
  have hpS : p ∉ S := by
    intro hpS
    exact hpNotJ (mem_inter.mp hpS).1
  have hSgrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxQ : x ∈ Q
    · exact hQHigh x hxQ
    · have hxX : x ∈ X := by
        have hxY : x ∉ Y := by
          intro hxY
          have hxP := hpY
          have hxNotP : x ≠ p := by
            intro hEq
            subst x
            exact hpS (mem_inter.mpr ⟨(mem_inter.mp hx).1, hpH⟩)
          have hxQ' : x ∈ Q := Finset.mem_erase.mpr ⟨hxNotP, hxY⟩
          exact hxQ hxQ'
        by_contra hxX
        exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
      by_cases hxK : x ∈ K
      · exact le_trans (hKgrade x hxK) (by omega)
      · by_cases hxZ : x ∈ Z
        · have hx8 := (mem_filter.mp hxZ).2.1
          omega
        · exact le_trans (hRegularGrade x hxX hxK hxZ) (by omega)
  let D := S ∩ Q
  let U := S \ Q
  have hSgradeU (x : Fin 67) (hx : x ∈ U) : bareDegree G x ≤ 8 := by
    have hxS := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxNotQ := (mem_sdiff.mp hx).2
    have hxX : x ∈ X := by
      by_contra hxNotX
      have hxY : x ∈ Y := Finset.mem_sdiff.mpr ⟨hxH, hxNotX⟩
      have hxNotP : x ≠ p := by
        intro hEq
        subst x
        exact hpNotJ hxJ
      exact hxNotQ (Finset.mem_erase.mpr ⟨hxNotP, hxY⟩)
    by_cases hxK : x ∈ K
    · exact hKgrade x hxK
    · by_cases hxZ : x ∈ Z
      · have hx8 := (mem_filter.mp hxZ).2.1
        omega
      · exact le_trans (hRegularGrade x hxX hxK hxZ) (by omega)
  have hDcard : D.card ≤ 2 := by
    calc
      D.card ≤ Q.card := card_le_card inter_subset_right
      _ = 2 := hQcard
  have hDsum : (∑ x ∈ D, bareDegree G x) ≤ 9 * D.card := by
    calc
      _ ≤ ∑ x ∈ D, (9 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hQHigh x (mem_inter.mp hx).2
      _ = 9 * D.card := by simp [Nat.mul_comm]
  have hUsum : (∑ x ∈ U, bareDegree G x) ≤ 8 * U.card := by
    calc
      _ ≤ ∑ x ∈ U, (8 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hSgradeU x hx
      _ = 8 * U.card := by simp [Nat.mul_comm]
  have hSplit : (∑ x ∈ D, bareDegree G x) + (∑ x ∈ U, bareDegree G x) =
      ∑ x ∈ S, bareDegree G x := by
    have h := sum_sdiff (f := bareDegree G) (show D ⊆ S from inter_subset_left)
    have h' : (∑ x ∈ U, bareDegree G x) + (∑ x ∈ D, bareDegree G x) =
        ∑ x ∈ S, bareDegree G x := by simpa [D, U, inter_comm] using h
    omega
  have hCard : D.card + U.card = S.card := by
    have h := card_sdiff_add_card_inter S Q
    dsimp [D, U]
    simpa [inter_comm] using h
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card + 2 := by
    rw [← hSplit, ← hCard]
    calc
      _ ≤ 9 * D.card + 8 * U.card := add_le_add hDsum hUsum
      _ = 8 * (D.card + U.card) + D.card := by omega
      _ ≤ 8 * (D.card + U.card) + 2 := by omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hCardJ : (J \ H).card + S.card = 9 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ9] using h
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 56 := by
    have hSplit' := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit'
    rw [sdiff_inter_self_left] at hSplit'
    have hSle : S.card ≤ 3 := hJHigh
    have hLowCard : (J \ H).card = 9 - S.card := by omega
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit'.symm
      _ ≤ 5 * (J \ H).card + (8 * S.card + 2) := add_le_add hLowSum hHighSum
      _ = 5 * (9 - S.card) + (8 * S.card + 2) := by rw [hLowCard]
      _ ≤ 56 := by omega
  have hMarked : 6 ≤ bareContacts G J v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
    omega
  have hFloor : 52 ≤ effective G J :=
    effective_floor_at_local_nine ctx.fourFree ctx.no14 hJInd hLocal hJ9
  change 52 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRawEq
  have hExV : 4 ≤ bareContacts G J v - 2 := by omega
  have hExSet : 4 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  have hRawLower : 56 ≤ (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by omega
  have hRawEq56 : (∑ x ∈ J, bareDegree G x) = 56 := by omega
  have hSCard : S.card = 3 := by
    by_contra hs
    have hSle3 : S.card ≤ 3 := by simpa [S] using hJHigh
    have hsle : S.card ≤ 2 := by omega
    have hLowCard : (J \ H).card = 9 - S.card := by omega
    have hUpper : (∑ x ∈ J, bareDegree G x) ≤ 5 * (9 - S.card) + (8 * S.card + 2) := by
      have hSplit' := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
      change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit'
      have hSplit'' : (∑ x ∈ J, bareDegree G x) =
          (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := by
        simpa [S, sdiff_inter_self_left] using hSplit'.symm
      calc
        _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit''
        _ ≤ 5 * (J \ H).card + (8 * S.card + 2) := add_le_add hLowSum hHighSum
        _ = 5 * (9 - S.card) + (8 * S.card + 2) := by rw [hLowCard]
    omega
  have hHighEq : (∑ x ∈ S, bareDegree G x) = 26 := by
    have hSplit' := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit'
    rw [sdiff_inter_self_left] at hSplit'
    have hLowCard : (J \ H).card = 6 := by omega
    have hLowMax : (∑ x ∈ J \ H, bareDegree G x) ≤ 30 := by
      calc
        _ ≤ 5 * (J \ H).card := hLowSum
        _ = 30 := by simp [hLowCard]
    rw [hLowCard] at hCardJ
    have hSplit'' : (∑ x ∈ J, bareDegree G x) = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := by
      simpa [S, sdiff_inter_self_left] using hSplit'.symm
    rw [hSplit''] at hRawEq56
    omega
  have hDcardEq : D.card = 2 := by
    by_contra hnot
    have hDle : D.card ≤ 1 := by omega
    have hUcard' : U.card = 3 - D.card := by omega
    have hDsum' : (∑ x ∈ D, bareDegree G x) ≤ 9 * D.card := hDsum
    have hUsum' : (∑ x ∈ U, bareDegree G x) ≤ 8 * U.card := hUsum
    rw [hUcard'] at hUsum'
    have hSplitHigh : (∑ x ∈ D, bareDegree G x) + (∑ x ∈ U, bareDegree G x) = 26 := by
      exact hSplit.trans hHighEq
    omega
  have hDEqQ : D = Q := by
    apply Finset.eq_of_subset_of_card_le (show D ⊆ Q from inter_subset_right)
    rw [hDcardEq, hQcard]
  have hQsubS : Q ⊆ S := by
    rw [← hDEqQ]
    exact inter_subset_left
  have hpQ : ∀ q ∈ Q, Bare G p q := hPAllQ
  have hQfilterSubK (q : Fin 67) (hq : q ∈ Q) : X.filter (Bare G q) ⊆ K := by
    intro x hx
    have hxER := hGeom.2.2.2.2.2 q hq hx
    have hxE := (Finset.mem_sdiff.mp hxER).1
    have hxNotR := (Finset.mem_sdiff.mp hxER).2
    rcases Finset.mem_union.mp hxE with hxK | hxZ
    · exact hxK
    · have hxZ' : x ∈ Z := by simpa [X, Z] using hxZ
      have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ'
      exact False.elim (hxNotR hxR)
  have hQfilterEq (q : Fin 67) (hq : q ∈ Q) : X.filter (Bare G q) = K := by
    have hcard : (X.filter (Bare G q)).card = 2 := by
      change bareContacts G X q = 2
      exact (hGeom.2.2.2.1 q hq)
    exact Finset.eq_of_subset_of_card_le (hQfilterSubK q hq) (by rw [hcard, hKcard])
  have hUcard : U.card = 1 := by rw [hDcardEq, hSCard] at hCard; omega
  obtain ⟨x, hxU⟩ := card_pos.mp (by rw [hUcard]; norm_num : 0 < U.card)
  have hUeq : U = {x} := by
    have hSub : ({x} : Finset (Fin 67)) ⊆ U := by simp [hxU]
    exact (Finset.eq_of_subset_of_card_le hSub (by rw [hUcard]; simp)).symm
  have hSumD : (∑ y ∈ D, bareDegree G y) = 18 := by
    have hDsum' : (∑ y ∈ D, bareDegree G y) ≤ 18 := by
      calc
        _ ≤ 9 * D.card := hDsum
        _ = 18 := by simp [hDcardEq]
    have hUsum' : (∑ y ∈ U, bareDegree G y) ≤ 8 := by
      calc
        _ ≤ 8 * U.card := hUsum
        _ = 8 := by simp [hUcard]
    have hSplitHigh : (∑ y ∈ D, bareDegree G y) + (∑ y ∈ U, bareDegree G y) = 26 := by
      exact hSplit.trans hHighEq
    omega
  have hSumU : (∑ y ∈ U, bareDegree G y) = 8 := by
    have hSplitHigh : (∑ y ∈ D, bareDegree G y) + (∑ y ∈ U, bareDegree G y) = 26 := by
      exact hSplit.trans hHighEq
    omega
  have hxGrade : bareDegree G x = 8 := by
    rw [hUeq] at hSumU
    simpa using hSumU
  have hxS : x ∈ S := (mem_sdiff.mp hxU).1
  have hxNotQ : x ∉ Q := (mem_sdiff.mp hxU).2
  have hxNotP : x ≠ p := by
    intro hEq
    subst x
    exact hpNotJ (mem_inter.mp hxS).1
  have hxY : x ∉ Y := by
    intro hxY
    exact hxNotQ (Finset.mem_erase.mpr ⟨hxNotP, hxY⟩)
  have hxX : x ∈ X := by
    by_contra hxX
    exact hxY (Finset.mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, hxX⟩)
  have hqExists : ∃ q, q ∈ Q := by
    have hpos : 0 < Q.card := by rw [hQcard]; norm_num
    exact card_pos.mp hpos
  obtain ⟨q, hqQ⟩ := hqExists
  have hqS : q ∈ S := hQsubS hqQ
  have hxNotK : x ∉ K := by
    intro hxK
    have hxBare : Bare G q x := by
      have hxFilter : x ∈ X.filter (Bare G q) := by
        rw [hQfilterEq q hqQ]
        exact hxK
      exact (mem_filter.mp hxFilter).2
    exact hJInd (mem_inter.mp hqS).1 (mem_inter.mp hxS).1 hxBare.1.ne hxBare.1
  have hxZ : x ∈ Z := by
    have hxH := (mem_inter.mp hxS).2
    have hxSp : spokes G H x = 7 := by
      have hxNotLt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxNotK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hxCap := hSp x hxH
      omega
    exact mem_filter.mpr ⟨hxX, hxGrade, hxSp⟩
  have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ
  have hpBareX := (mem_filter.mp hxR).2
  have hPContacts : 3 ≤ bareContacts G J p := by
    have hPSub : insert x Q ⊆ J.filter (Bare G p) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyQ
      · exact mem_filter.mpr ⟨(mem_inter.mp hxS).1, hpBareX⟩
      · have hyS := hQsubS hyQ
        exact mem_filter.mpr ⟨(mem_inter.mp hyS).1, hPAllQ y hyQ⟩
    have hCardSub := card_le_card hPSub
    have hxNotQ' : x ∉ Q := hxNotQ
    have hInsertCard : (insert x Q).card = 3 := by
      simp [hxNotQ', hQcard]
    rw [hInsertCard] at hCardSub
    change 3 ≤ bareContacts G J p
    exact hCardSub
  have hpNeV : p ≠ v := by
    intro hEq
    subst v
    exact hpNotX ((mem_filter.mp hvZ).1)
  have hExP : 1 ≤ bareContacts G J p - 2 := by omega
  have hExV : 4 ≤ bareContacts G J v - 2 := by omega
  have hExPair : 5 ≤ ∑ y ∈ insert p ({v} : Finset (Fin 67)),
      (bareContacts G J y - 2) := by
    have hpvNe : p ≠ v := hpNeV
    simp [hpvNe]
    omega
  have hPairSub : insert p ({v} : Finset (Fin 67)) ⊆ univ \ J := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyv
    · exact Finset.mem_sdiff.mpr ⟨mem_univ _, hpNotJ⟩
    · have hyEq : y = v := by simpa using hyv
      subst y
      exact Finset.mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩
  have hExAll : 5 ≤ ∑ y ∈ univ \ J, (bareContacts G J y - 2) := by
    have hSub := sum_le_sum_of_subset_of_nonneg
      (s := insert p ({v} : Finset (Fin 67))) (t := univ \ J)
      (f := fun y => bareContacts G J y - 2) hPairSub (by intros; exact Nat.zero_le _)
    exact le_trans hExPair hSub
  omega

open Classical in
/-- In the width-ten four-spoke profile, dropping p from a local ten still
forces raw degree 56 and then a second omitted high contributes extra excess. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_ten_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ10 : J.card = 10)
    (hJHigh : (J ∩ H).card ≤ 4) (hpNotJ : p ∉ J) (hvNotJ : v ∉ J)
    (hRetained : 5 ≤ bareContacts G (J \ H) v) (hvZ : v ∈ (I ∩ H).filter
      (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)) (hpv : Bare G p v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  let Q := Y.erase p
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hKcard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZcard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hRcard' : (X.filter (Bare G p)).card = 4 := by simpa [X] using hRcard
  have hZsubR : Z ⊆ X.filter (Bare G p) := by
    simpa [X, Z, K, Y] using
      rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_all_V_in_hub
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hZ_eq_R : Z = X.filter (Bare G p) :=
    Finset.eq_of_subset_of_card_le hZsubR (by rw [hZcard, hRcard'])
  have hR_eq_Z : X.filter (Bare G p) = Z := hZ_eq_R.symm
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hxlt := (mem_filter.mp hxK).2
    have hx7 := (mem_filter.mp hxZ).2.2
    omega
  have hDef : (∑ x ∈ X, (7 - spokes G H x)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKDef : (∑ x ∈ K, (7 - spokes G H x)) ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hSub
    omega
  have hKSp (x : Fin 67) (hx : x ∈ K) : spokes G H x = 6 := by
    have hxlt := (mem_filter.mp hx).2
    have hxcap := hSp x (mem_inter.mp (mem_filter.mp hx).1).2
    have hOther : ∑ y ∈ K.erase x, (7 - spokes G H y) ≥ 1 := by
      have hErase : (K.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx, hKcard]
      have hOneSum : (∑ y ∈ K.erase x, (1 : ℕ)) = 1 := by simp [hErase]
      have hLe : (∑ y ∈ K.erase x, (1 : ℕ)) ≤
          ∑ y ∈ K.erase x, (7 - spokes G H y) := by
        apply sum_le_sum
        intro y hy
        have hyK := (Finset.mem_erase.mp hy).2
        have hylt := (mem_filter.mp hyK).2
        have hycap := hSp y (mem_inter.mp (mem_filter.mp hyK).1).2
        omega
      rw [← hOneSum]
      exact hLe
    have hOne : 1 ≤ 7 - spokes G H x := by omega
    have hSplit := sum_erase_add (s := K) (f := fun y => 7 - spokes G H y) hx
    omega
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hXgrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 9 :=
    hBudget.2.2 (by simp [X, hWidth] : 9 ≤ X.card) x hx
  have hpNotX : p ∉ X := by
    intro hpX
    have h := hXgrade p hpX
    omega
  have hYcard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := Finset.mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hQcard : Q.card = 2 := by
    rw [Finset.card_erase_of_mem hpY, hYcard]
  have hPHigh : bareContacts G H p = 6 := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hPX : bareContacts G X p = 4 := by
    change (X.filter (Bare G p)).card = 4
    exact hRcard'
  have hPY : bareContacts G Y p = 2 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    have hSub : X ⊆ H := inter_subset_right
    have hPart' : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
      simpa [Y, inter_eq_right.mpr hSub] using hPart
    rw [hPHigh, hPX] at hPart'
    omega
  have hPAllQ : ∀ q ∈ Q, Bare G p q := by
    intro q hq
    have hFilterSub : Y.filter (Bare G p) ⊆ Q := by
      intro y hy
      have hyY := (mem_filter.mp hy).1
      have hyBare := (mem_filter.mp hy).2
      have hyNe : y ≠ p := by
        intro heq
        subst y
        exact hyBare.1.ne rfl
      exact Finset.mem_erase.mpr ⟨hyNe, hyY⟩
    have hFilterCard : (Y.filter (Bare G p)).card = 2 := by
      change bareContacts G Y p = 2
      exact hPY
    have hFilterEq : Y.filter (Bare G p) = Q :=
      Finset.eq_of_subset_of_card_le hFilterSub (by rw [hFilterCard, hQcard])
    have hqMem : q ∈ Y.filter (Bare G p) := by simpa [Q, hFilterEq] using hq
    exact (mem_filter.mp hqMem).2
  have hPContactQ : bareContacts G Q p = 2 := by
    change (Q.filter (Bare G p)).card = 2
    have hEq : Q.filter (Bare G p) = Q := by
      apply Finset.Subset.antisymm
      · exact filter_subset _ _
      · intro q hq
        exact mem_filter.mpr ⟨hq, hPAllQ q hq⟩
    rw [hEq, hQcard]
  have hKgrade (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 8 := by
    have hxX := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxX).2
    have hxSp := hKSp x hx
    have hRow : bareContacts G H x ≤ 2 := by
      let N := H.filter (Bare G x)
      have hNsub : N ⊆ Q := by
        intro y hy
        have hyH := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        have hyX : y ∉ X := by
          intro hyX
          exact hI (mem_inter.mp hxX).1 (mem_inter.mp hyX).1 hyBare.1.ne hyBare.1
        have hyNeP : y ≠ p := by
          intro hyp
          subst y
          have hpR : x ∈ X.filter (Bare G p) :=
            mem_filter.mpr ⟨hxX, ⟨hyBare.1.symm, by
              intro ⟨w, hwx, hwp⟩
              exact hyBare.2 ⟨w, hwp, hwx⟩⟩⟩
          have hpZ : x ∈ Z := by simpa [hR_eq_Z] using hpR
          exact (Finset.disjoint_left.mp hKZDisj) hx hpZ
        exact Finset.mem_erase.mpr ⟨hyNeP, Finset.mem_sdiff.mpr ⟨hyH, hyX⟩⟩
      have hNcard : N.card ≤ 2 := by
        calc
          N.card ≤ Q.card := Finset.card_le_card hNsub
          _ = 2 := hQcard
      change N.card ≤ 2
      exact hNcard
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hRegularGrade (x : Fin 67) (hx : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareDegree G x ≤ 7 := by
    have hxH := (mem_inter.mp hx).2
    have hxSp : spokes G H x = 7 := by
      have hxNotLt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hx, hlt⟩)
      have hxCap := hSp x hxH
      omega
    have hxGrade := hXgrade x hx
    by_contra! hbad
    have hcases : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
    rcases hcases with hb8 | hb9
    · exact hxZ (mem_filter.mpr ⟨hx, hb8, hxSp⟩)
    · exact hNoA x hxH hb9 hxSp
  have hQHigh (q : Fin 67) (hq : q ∈ Q) : bareDegree G q ≤ 9 := by
    have hContactsX : bareContacts G X q = 2 := by
      have h := hGeom.2.2.2.1 q hq
      simpa [X, Y, Q] using h
    have hContactsY : bareContacts G Y q ≤ 1 := by
      let N := Y.filter (Bare G q)
      have hNsub : N ⊆ ({p} : Finset (Fin 67)) := by
        intro y hy
        have hyY := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        by_cases hyp : y = p
        · simpa [hyp] using (Finset.mem_singleton_self p)
        · have hyQ : y ∈ Q := Finset.mem_erase.mpr ⟨by
            intro hyEq
            subst y
            exact hyp rfl, hyY⟩
          have hqp : Bare G q p := by
            have hqp0 := hPAllQ q hq
            refine ⟨hqp0.1.symm, ?_⟩
            rintro ⟨w, hwq, hwp⟩
            exact hqp0.2 ⟨w, hwp, hwq⟩
          have hypBare := hPAllQ y hyQ
          exact False.elim (hqp.2 ⟨y, hyBare.1.symm, hypBare.1.symm⟩)
      have hNcard : N.card ≤ 1 := by
        calc
          N.card ≤ ({p} : Finset (Fin 67)).card := Finset.card_le_card hNsub
          _ = 1 := by simp
      change N.card ≤ 1
      exact hNcard
    have hContactsH : bareContacts G H q ≤ 3 := by
      have hPart := bareContacts_partition (G := G) (I := H) (H := X) q
      have hSub : X ⊆ H := inter_subset_right
      have hPart' : bareContacts G Y q + bareContacts G X q = bareContacts G H q := by
        simpa [Y, inter_eq_right.mpr hSub] using hPart
      omega
    have hGrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp (mem_sdiff.mp
      (Finset.mem_erase.mp hq).2).1
    by_contra! h10
    have hb10 : bareDegree G q = 10 := by omega
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp
      (mem_sdiff.mp (Finset.mem_erase.mp hq).2).1 hb10
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) q
    rw [hEq] at hCut
    omega
  have hpS : p ∉ S := by
    intro hpS
    exact hpNotJ (mem_inter.mp hpS).1
  have hSgrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxQ : x ∈ Q
    · exact hQHigh x hxQ
    · have hxX : x ∈ X := by
        have hxY : x ∉ Y := by
          intro hxY
          have hxP := hpY
          have hxNotP : x ≠ p := by
            intro hEq
            subst x
            exact hpS (mem_inter.mpr ⟨(mem_inter.mp hx).1, hpH⟩)
          have hxQ' : x ∈ Q := Finset.mem_erase.mpr ⟨hxNotP, hxY⟩
          exact hxQ hxQ'
        by_contra hxX
        exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
      by_cases hxK : x ∈ K
      · exact le_trans (hKgrade x hxK) (by omega)
      · by_cases hxZ : x ∈ Z
        · have hx8 := (mem_filter.mp hxZ).2.1
          omega
        · exact le_trans (hRegularGrade x hxX hxK hxZ) (by omega)
  let D := S ∩ Q
  let U := S \ Q
  have hSgradeU (x : Fin 67) (hx : x ∈ U) : bareDegree G x ≤ 8 := by
    have hxS := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxNotQ := (mem_sdiff.mp hx).2
    have hxX : x ∈ X := by
      by_contra hxNotX
      have hxY : x ∈ Y := Finset.mem_sdiff.mpr ⟨hxH, hxNotX⟩
      have hxNotP : x ≠ p := by
        intro hEq
        subst x
        exact hpNotJ hxJ
      exact hxNotQ (Finset.mem_erase.mpr ⟨hxNotP, hxY⟩)
    by_cases hxK : x ∈ K
    · exact hKgrade x hxK
    · by_cases hxZ : x ∈ Z
      · have hx8 := (mem_filter.mp hxZ).2.1
        omega
      · exact le_trans (hRegularGrade x hxX hxK hxZ) (by omega)
  have hDcard : D.card ≤ 2 := by
    calc
      D.card ≤ Q.card := card_le_card inter_subset_right
      _ = 2 := hQcard
  have hDsum : (∑ x ∈ D, bareDegree G x) ≤ 9 * D.card := by
    calc
      _ ≤ ∑ x ∈ D, (9 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hQHigh x (mem_inter.mp hx).2
      _ = 9 * D.card := by simp [Nat.mul_comm]
  have hUsum : (∑ x ∈ U, bareDegree G x) ≤ 8 * U.card := by
    calc
      _ ≤ ∑ x ∈ U, (8 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hSgradeU x hx
      _ = 8 * U.card := by simp [Nat.mul_comm]
  have hSplit : (∑ x ∈ D, bareDegree G x) + (∑ x ∈ U, bareDegree G x) =
      ∑ x ∈ S, bareDegree G x := by
    have h := sum_sdiff (f := bareDegree G) (show D ⊆ S from inter_subset_left)
    have h' : (∑ x ∈ U, bareDegree G x) + (∑ x ∈ D, bareDegree G x) =
        ∑ x ∈ S, bareDegree G x := by simpa [D, U, inter_comm] using h
    omega
  have hCard : D.card + U.card = S.card := by
    have h := card_sdiff_add_card_inter S Q
    dsimp [D, U]
    simpa [inter_comm] using h
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card + 2 := by
    rw [← hSplit, ← hCard]
    calc
      _ ≤ 9 * D.card + 8 * U.card := add_le_add hDsum hUsum
      _ = 8 * (D.card + U.card) + D.card := by omega
      _ ≤ 8 * (D.card + U.card) + 2 := by omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hCardJ : (J \ H).card + S.card = 10 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ10] using h
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 64 := by
    have hSplit' := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit'
    rw [sdiff_inter_self_left] at hSplit'
    have hSle : S.card ≤ 4 := by simpa [S] using hJHigh
    have hLowCard : (J \ H).card = 10 - S.card := by omega
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit'.symm
      _ ≤ 5 * (J \ H).card + (8 * S.card + 2) := add_le_add hLowSum hHighSum
      _ = 5 * (10 - S.card) + (8 * S.card + 2) := by rw [hLowCard]
      _ ≤ 64 := by omega
  have hMarked : 5 ≤ bareContacts G J v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
    omega
  have hFloor : 63 ≤ effective G J :=
    effective_floor_at_local_ten ctx.fourFree ctx.no14 hJInd hLocal hJ10
  change 63 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRawEq
  have hExV : 3 ≤ bareContacts G J v - 2 := by omega
  have hExSet : 3 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  have hRawLower : 66 ≤ (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by omega
  omega
open Classical in
/-- In the width-ten four-spoke profile, dropping p from a local eleven still
forces raw degree 56 and then a second omitted high contributes extra excess. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_eleven_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hJHigh : (J ∩ H).card ≤ 7) (hpNotJ : p ∉ J) (hvNotJ : v ∉ J)
    (hRetained : 4 ≤ bareContacts G (J \ H) v) (hvZ : v ∈ (I ∩ H).filter
      (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)) (hpv : Bare G p v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  let Q := Y.erase p
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hKcard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZcard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hRcard' : (X.filter (Bare G p)).card = 4 := by simpa [X] using hRcard
  have hZsubR : Z ⊆ X.filter (Bare G p) := by
    simpa [X, Z, K, Y] using
      rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_all_V_in_hub
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hZ_eq_R : Z = X.filter (Bare G p) :=
    Finset.eq_of_subset_of_card_le hZsubR (by rw [hZcard, hRcard'])
  have hR_eq_Z : X.filter (Bare G p) = Z := hZ_eq_R.symm
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hxlt := (mem_filter.mp hxK).2
    have hx7 := (mem_filter.mp hxZ).2.2
    omega
  have hDef : (∑ x ∈ X, (7 - spokes G H x)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKDef : (∑ x ∈ K, (7 - spokes G H x)) ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hSub
    omega
  have hKSp (x : Fin 67) (hx : x ∈ K) : spokes G H x = 6 := by
    have hxlt := (mem_filter.mp hx).2
    have hxcap := hSp x (mem_inter.mp (mem_filter.mp hx).1).2
    have hOther : ∑ y ∈ K.erase x, (7 - spokes G H y) ≥ 1 := by
      have hErase : (K.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx, hKcard]
      have hOneSum : (∑ y ∈ K.erase x, (1 : ℕ)) = 1 := by simp [hErase]
      have hLe : (∑ y ∈ K.erase x, (1 : ℕ)) ≤
          ∑ y ∈ K.erase x, (7 - spokes G H y) := by
        apply sum_le_sum
        intro y hy
        have hyK := (Finset.mem_erase.mp hy).2
        have hylt := (mem_filter.mp hyK).2
        have hycap := hSp y (mem_inter.mp (mem_filter.mp hyK).1).2
        omega
      rw [← hOneSum]
      exact hLe
    have hOne : 1 ≤ 7 - spokes G H x := by omega
    have hSplit := sum_erase_add (s := K) (f := fun y => 7 - spokes G H y) hx
    omega
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hXgrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 9 :=
    hBudget.2.2 (by simp [X, hWidth] : 9 ≤ X.card) x hx
  have hpNotX : p ∉ X := by
    intro hpX
    have h := hXgrade p hpX
    omega
  have hYcard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := Finset.mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hQcard : Q.card = 2 := by
    rw [Finset.card_erase_of_mem hpY, hYcard]
  have hPHigh : bareContacts G H p = 6 := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hPX : bareContacts G X p = 4 := by
    change (X.filter (Bare G p)).card = 4
    exact hRcard'
  have hPY : bareContacts G Y p = 2 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    have hSub : X ⊆ H := inter_subset_right
    have hPart' : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
      simpa [Y, inter_eq_right.mpr hSub] using hPart
    rw [hPHigh, hPX] at hPart'
    omega
  have hPAllQ : ∀ q ∈ Q, Bare G p q := by
    intro q hq
    have hFilterSub : Y.filter (Bare G p) ⊆ Q := by
      intro y hy
      have hyY := (mem_filter.mp hy).1
      have hyBare := (mem_filter.mp hy).2
      have hyNe : y ≠ p := by
        intro heq
        subst y
        exact hyBare.1.ne rfl
      exact Finset.mem_erase.mpr ⟨hyNe, hyY⟩
    have hFilterCard : (Y.filter (Bare G p)).card = 2 := by
      change bareContacts G Y p = 2
      exact hPY
    have hFilterEq : Y.filter (Bare G p) = Q :=
      Finset.eq_of_subset_of_card_le hFilterSub (by rw [hFilterCard, hQcard])
    have hqMem : q ∈ Y.filter (Bare G p) := by simpa [Q, hFilterEq] using hq
    exact (mem_filter.mp hqMem).2
  have hPContactQ : bareContacts G Q p = 2 := by
    change (Q.filter (Bare G p)).card = 2
    have hEq : Q.filter (Bare G p) = Q := by
      apply Finset.Subset.antisymm
      · exact filter_subset _ _
      · intro q hq
        exact mem_filter.mpr ⟨hq, hPAllQ q hq⟩
    rw [hEq, hQcard]
  have hKgrade (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 8 := by
    have hxX := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxX).2
    have hxSp := hKSp x hx
    have hRow : bareContacts G H x ≤ 2 := by
      let N := H.filter (Bare G x)
      have hNsub : N ⊆ Q := by
        intro y hy
        have hyH := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        have hyX : y ∉ X := by
          intro hyX
          exact hI (mem_inter.mp hxX).1 (mem_inter.mp hyX).1 hyBare.1.ne hyBare.1
        have hyNeP : y ≠ p := by
          intro hyp
          subst y
          have hpR : x ∈ X.filter (Bare G p) :=
            mem_filter.mpr ⟨hxX, ⟨hyBare.1.symm, by
              intro ⟨w, hwx, hwp⟩
              exact hyBare.2 ⟨w, hwp, hwx⟩⟩⟩
          have hpZ : x ∈ Z := by simpa [hR_eq_Z] using hpR
          exact (Finset.disjoint_left.mp hKZDisj) hx hpZ
        exact Finset.mem_erase.mpr ⟨hyNeP, Finset.mem_sdiff.mpr ⟨hyH, hyX⟩⟩
      have hNcard : N.card ≤ 2 := by
        calc
          N.card ≤ Q.card := Finset.card_le_card hNsub
          _ = 2 := hQcard
      change N.card ≤ 2
      exact hNcard
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hRegularGrade (x : Fin 67) (hx : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareDegree G x ≤ 7 := by
    have hxH := (mem_inter.mp hx).2
    have hxSp : spokes G H x = 7 := by
      have hxNotLt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hx, hlt⟩)
      have hxCap := hSp x hxH
      omega
    have hxGrade := hXgrade x hx
    by_contra! hbad
    have hcases : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
    rcases hcases with hb8 | hb9
    · exact hxZ (mem_filter.mpr ⟨hx, hb8, hxSp⟩)
    · exact hNoA x hxH hb9 hxSp
  have hQHigh (q : Fin 67) (hq : q ∈ Q) : bareDegree G q ≤ 9 := by
    have hContactsX : bareContacts G X q = 2 := by
      have h := hGeom.2.2.2.1 q hq
      simpa [X, Y, Q] using h
    have hContactsY : bareContacts G Y q ≤ 1 := by
      let N := Y.filter (Bare G q)
      have hNsub : N ⊆ ({p} : Finset (Fin 67)) := by
        intro y hy
        have hyY := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        by_cases hyp : y = p
        · simpa [hyp] using (Finset.mem_singleton_self p)
        · have hyQ : y ∈ Q := Finset.mem_erase.mpr ⟨by
            intro hyEq
            subst y
            exact hyp rfl, hyY⟩
          have hqp : Bare G q p := by
            have hqp0 := hPAllQ q hq
            refine ⟨hqp0.1.symm, ?_⟩
            rintro ⟨w, hwq, hwp⟩
            exact hqp0.2 ⟨w, hwp, hwq⟩
          have hypBare := hPAllQ y hyQ
          exact False.elim (hqp.2 ⟨y, hyBare.1.symm, hypBare.1.symm⟩)
      have hNcard : N.card ≤ 1 := by
        calc
          N.card ≤ ({p} : Finset (Fin 67)).card := Finset.card_le_card hNsub
          _ = 1 := by simp
      change N.card ≤ 1
      exact hNcard
    have hContactsH : bareContacts G H q ≤ 3 := by
      have hPart := bareContacts_partition (G := G) (I := H) (H := X) q
      have hSub : X ⊆ H := inter_subset_right
      have hPart' : bareContacts G Y q + bareContacts G X q = bareContacts G H q := by
        simpa [Y, inter_eq_right.mpr hSub] using hPart
      omega
    have hGrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp (mem_sdiff.mp
      (Finset.mem_erase.mp hq).2).1
    by_contra! h10
    have hb10 : bareDegree G q = 10 := by omega
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp
      (mem_sdiff.mp (Finset.mem_erase.mp hq).2).1 hb10
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) q
    rw [hEq] at hCut
    omega
  have hpS : p ∉ S := by
    intro hpS
    exact hpNotJ (mem_inter.mp hpS).1
  have hSgrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxQ : x ∈ Q
    · exact hQHigh x hxQ
    · have hxX : x ∈ X := by
        have hxY : x ∉ Y := by
          intro hxY
          have hxP := hpY
          have hxNotP : x ≠ p := by
            intro hEq
            subst x
            exact hpS (mem_inter.mpr ⟨(mem_inter.mp hx).1, hpH⟩)
          have hxQ' : x ∈ Q := Finset.mem_erase.mpr ⟨hxNotP, hxY⟩
          exact hxQ hxQ'
        by_contra hxX
        exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
      by_cases hxK : x ∈ K
      · exact le_trans (hKgrade x hxK) (by omega)
      · by_cases hxZ : x ∈ Z
        · have hx8 := (mem_filter.mp hxZ).2.1
          omega
        · exact le_trans (hRegularGrade x hxX hxK hxZ) (by omega)
  let D := S ∩ Q
  let U := S \ Q
  have hSgradeU (x : Fin 67) (hx : x ∈ U) : bareDegree G x ≤ 8 := by
    have hxS := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxNotQ := (mem_sdiff.mp hx).2
    have hxX : x ∈ X := by
      by_contra hxNotX
      have hxY : x ∈ Y := Finset.mem_sdiff.mpr ⟨hxH, hxNotX⟩
      have hxNotP : x ≠ p := by
        intro hEq
        subst x
        exact hpNotJ hxJ
      exact hxNotQ (Finset.mem_erase.mpr ⟨hxNotP, hxY⟩)
    by_cases hxK : x ∈ K
    · exact hKgrade x hxK
    · by_cases hxZ : x ∈ Z
      · have hx8 := (mem_filter.mp hxZ).2.1
        omega
      · exact le_trans (hRegularGrade x hxX hxK hxZ) (by omega)
  have hDcard : D.card ≤ 2 := by
    calc
      D.card ≤ Q.card := card_le_card inter_subset_right
      _ = 2 := hQcard
  have hDsum : (∑ x ∈ D, bareDegree G x) ≤ 9 * D.card := by
    calc
      _ ≤ ∑ x ∈ D, (9 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hQHigh x (mem_inter.mp hx).2
      _ = 9 * D.card := by simp [Nat.mul_comm]
  have hUsum : (∑ x ∈ U, bareDegree G x) ≤ 8 * U.card := by
    calc
      _ ≤ ∑ x ∈ U, (8 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hSgradeU x hx
      _ = 8 * U.card := by simp [Nat.mul_comm]
  have hSplit : (∑ x ∈ D, bareDegree G x) + (∑ x ∈ U, bareDegree G x) =
      ∑ x ∈ S, bareDegree G x := by
    have h := sum_sdiff (f := bareDegree G) (show D ⊆ S from inter_subset_left)
    have h' : (∑ x ∈ U, bareDegree G x) + (∑ x ∈ D, bareDegree G x) =
        ∑ x ∈ S, bareDegree G x := by simpa [D, U, inter_comm] using h
    omega
  have hCard : D.card + U.card = S.card := by
    have h := card_sdiff_add_card_inter S Q
    dsimp [D, U]
    simpa [inter_comm] using h
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card + 2 := by
    rw [← hSplit, ← hCard]
    calc
      _ ≤ 9 * D.card + 8 * U.card := add_le_add hDsum hUsum
      _ = 8 * (D.card + U.card) + D.card := by omega
      _ ≤ 8 * (D.card + U.card) + 2 := by omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hCardJ : (J \ H).card + S.card = 11 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ11] using h
  have hSle : S.card ≤ 7 := by simpa [S] using hJHigh
  have hLowCard : (J \ H).card = 11 - S.card := by omega
  have hSplitJ : (∑ x ∈ J, bareDegree G x) =
      (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := by
    have hs := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    simpa [S, sdiff_inter_self_left] using hs.symm
  have hRawUpperFormula : (∑ x ∈ J, bareDegree G x) ≤ 57 + 3 * S.card := by
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplitJ
      _ ≤ 5 * (J \ H).card + (8 * S.card + 2) := add_le_add hLowSum hHighSum
      _ = 5 * (11 - S.card) + (8 * S.card + 2) := by rw [hLowCard]
      _ = 57 + 3 * S.card := by omega
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 78 := by omega
  have hMarked : 4 ≤ bareContacts G J v := by
    have hp := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hp
    omega
  have hFloor : 74 ≤ effective G J :=
    effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJInd hLocal hJ11
  change 74 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRawEq
  have hExV : 2 ≤ bareContacts G J v - 2 := by omega
  have hExSet : 2 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  have hRawLower : 76 ≤ (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by omega
  have hRawLowerJ : 76 ≤ ∑ x ∈ J, bareDegree G x := by omega
  have hSCard : S.card = 7 := by omega
  have hLowMax : (∑ x ∈ J \ H, bareDegree G x) ≤ 20 := by
    calc
      _ ≤ 5 * (J \ H).card := hLowSum
      _ = 20 := by simp [hLowCard, hSCard]
  have hHighLower : 56 ≤ ∑ x ∈ S, bareDegree G x := by omega
  have hUX : U ⊆ X := by
    intro x hx
    have hxS := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxNotQ := (mem_sdiff.mp hx).2
    by_contra hxNotX
    have hxY : x ∈ Y := Finset.mem_sdiff.mpr ⟨hxH, hxNotX⟩
    have hxNotP : x ≠ p := by
      intro heq
      subst x
      exact hpNotJ hxJ
    exact hxNotQ (Finset.mem_erase.mpr ⟨hxNotP, hxY⟩)
  have sum_grade8_cap (A : Finset (Fin 67)) (hA : ∀ x ∈ A, bareDegree G x ≤ 8)
      (n : ℕ) (hCount : (A.filter (fun x => bareDegree G x = 8)).card ≤ n) :
      (∑ x ∈ A, bareDegree G x) ≤ 7 * A.card + n := by
    let W := A.filter (fun x => bareDegree G x = 8)
    have hWsub : W ⊆ A := filter_subset _ _
    have hCount' : W.card ≤ n := by simpa [W] using hCount
    have hRestGrade (x : Fin 67) (hx : x ∈ A \ W) : bareDegree G x ≤ 7 := by
      have hxA := (mem_sdiff.mp hx).1
      have hxNotW := (mem_sdiff.mp hx).2
      have hxNot8 : bareDegree G x ≠ 8 := by
        intro h8
        exact hxNotW (mem_filter.mpr ⟨hxA, h8⟩)
      have hxgrade := hA x hxA
      omega
    have hSplit := sum_sdiff (f := bareDegree G) (show W ⊆ A from hWsub)
    have hCardSplit := card_sdiff_add_card_inter A W
    have hCardSplit' : (A \ W).card + W.card = A.card := by
      simpa [inter_eq_right.mpr hWsub] using hCardSplit
    calc
      _ = (∑ x ∈ W, bareDegree G x) + (∑ x ∈ A \ W, bareDegree G x) := by omega
      _ ≤ (∑ x ∈ W, (8 : ℕ)) + (∑ x ∈ A \ W, (7 : ℕ)) := by
        apply add_le_add
        · apply sum_le_sum
          intro x hx
          rw [(mem_filter.mp hx).2]
        · apply sum_le_sum
          intro x hx
          exact hRestGrade x hx
      _ = 8 * W.card + 7 * (A \ W).card := by simp [Nat.mul_comm]
      _ = 7 * A.card + W.card := by omega
      _ ≤ 7 * A.card + n := by omega
  have hQtoK (q : Fin 67) (hq : q ∈ Q) : X.filter (Bare G q) = K := by
    have hSub : X.filter (Bare G q) ⊆ K := by
      intro x hx
      have hER := hGeom.2.2.2.2.2 q hq hx
      have hE := (Finset.mem_sdiff.mp hER).1
      have hNotR := (Finset.mem_sdiff.mp hER).2
      rcases Finset.mem_union.mp hE with hxK | hxZ
      · exact hxK
      · have hxZ' : x ∈ Z := by simpa [X, Z] using hxZ
        have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ'
        exact False.elim (hNotR hxR)
    have hCard : (X.filter (Bare G q)).card = 2 := by
      change bareContacts G X q = 2
      exact hGeom.2.2.2.1 q hq
    exact Finset.eq_of_subset_of_card_le hSub (by rw [hCard, hKcard])
  have hCardD : D.card ≤ 2 := by
    calc
      D.card ≤ Q.card := card_le_card inter_subset_right
      _ = 2 := hQcard
  have hD0 : D.card = 0 → False := by
    intro hd
    have hUcard : U.card = 7 := by rw [hSCard, hd] at hCard; omega
    have hWsub : (U.filter (fun x => bareDegree G x = 8)) ⊆ K ∪ Z := by
      intro x hx
      have hxU := (mem_filter.mp hx).1
      have hxX := hUX hxU
      have hx8 := (mem_filter.mp hx).2
      by_cases hxK : x ∈ K
      · exact Finset.mem_union.mpr (Or.inl hxK)
      · by_cases hxZ : x ∈ Z
        · exact Finset.mem_union.mpr (Or.inr hxZ)
        · have hlt := hRegularGrade x hxX hxK hxZ
          omega
    have hWcard : (U.filter (fun x => bareDegree G x = 8)).card ≤ 6 := by
      calc
        _ ≤ (K ∪ Z).card := card_le_card hWsub
        _ = 6 := by simp [card_union_of_disjoint hKZDisj, hKcard, hZcard]
    have hUgrade : ∀ x ∈ U, bareDegree G x ≤ 8 := hSgradeU
    have hUsum0 := sum_grade8_cap U hUgrade 6 hWcard
    have hDsum0 : (∑ x ∈ D, bareDegree G x) = 0 := by
      have h := hDsum
      rw [hd] at h
      omega
    have hHigh := hSplit.symm
    omega
  have hD1 : D.card = 1 → False := by
    intro hd
    obtain ⟨q, hqD⟩ := card_pos.mp (by rw [hd]; norm_num : 0 < D.card)
    have hqQ : q ∈ Q := (mem_inter.mp hqD).2
    have hqS : q ∈ S := (mem_inter.mp hqD).1
    have hDisjUK : Disjoint U K := by
      apply Finset.disjoint_left.mpr
      intro x hxU hxK
      have hxFilter : x ∈ X.filter (Bare G q) := by rw [hQtoK q hqQ]; exact hxK
      have hxBare := (mem_filter.mp hxFilter).2
      exact hJInd (mem_inter.mp hqS).1 (mem_inter.mp (mem_sdiff.mp hxU).1).1 hxBare.1.ne hxBare.1
    have hWsub : (U.filter (fun x => bareDegree G x = 8)) ⊆ Z := by
      intro x hx
      have hxU := (mem_filter.mp hx).1
      have hxX := hUX hxU
      have hx8 := (mem_filter.mp hx).2
      have hxNotK : x ∉ K := by
        intro hxK
        exact (Finset.disjoint_left.mp hDisjUK) hxU hxK
      by_cases hxZ : x ∈ Z
      · exact hxZ
      · have hlt := hRegularGrade x hxX hxNotK hxZ
        omega
    have hWcard : (U.filter (fun x => bareDegree G x = 8)).card ≤ 4 := by
      calc
        _ ≤ Z.card := card_le_card hWsub
        _ = 4 := hZcard
    have hUcard : U.card = 6 := by rw [hSCard, hd] at hCard; omega
    have hUgrade : ∀ x ∈ U, bareDegree G x ≤ 8 := hSgradeU
    have hUsumTight : (∑ x ∈ U, bareDegree G x) ≤ 46 := by
      have hW := sum_grade8_cap U hUgrade 4 hWcard
      calc
        _ ≤ 7 * U.card + 4 := hW
        _ = 46 := by simp [hUcard]
    have hDsum1 : (∑ x ∈ D, bareDegree G x) ≤ 9 := by
      calc
        _ ≤ 9 * D.card := hDsum
        _ = 9 := by simp [hd]
    have hHigh := hSplit.symm
    omega
  have hDcardEq : D.card = 2 := by
    by_contra hnot
    have hCases : D.card = 0 ∨ D.card = 1 := by omega
    rcases hCases with hd | hd
    · exact False.elim (hD0 hd)
    · exact False.elim (hD1 hd)
  have hDEqQ : D = Q := by
    apply Finset.eq_of_subset_of_card_le (show D ⊆ Q from inter_subset_right)
    rw [hDcardEq, hQcard]
  have hQsubS : Q ⊆ S := by rw [← hDEqQ]; exact inter_subset_left
  have hUcard : U.card = 5 := by rw [hSCard, hDcardEq] at hCard; omega
  have hUKdisj : Disjoint U K := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxK
    obtain ⟨q, hqQ⟩ := card_pos.mp (by rw [hQcard]; norm_num : 0 < Q.card)
    have hxFilter : x ∈ X.filter (Bare G q) := by rw [hQtoK q hqQ]; exact hxK
    have hxBare := (mem_filter.mp hxFilter).2
    exact hJInd (mem_inter.mp (hQsubS hqQ)).1 (mem_inter.mp (mem_sdiff.mp hxU).1).1 hxBare.1.ne hxBare.1
  let W := U.filter (fun x => bareDegree G x = 8)
  have hWsubZ : W ⊆ Z := by
    intro x hx
    have hxU := (mem_filter.mp hx).1
    have hxX := hUX hxU
    have hx8 := (mem_filter.mp hx).2
    have hxNotK : x ∉ K := by intro hxK; exact (Finset.disjoint_left.mp hUKdisj) hxU hxK
    by_cases hxZ : x ∈ Z
    · exact hxZ
    · have hlt := hRegularGrade x hxX hxNotK hxZ
      omega
  have hzCard : W.card ≤ 4 := by
    calc
      _ ≤ Z.card := card_le_card hWsubZ
      _ = 4 := hZcard
  have hUgrade : ∀ x ∈ U, bareDegree G x ≤ 8 := hSgradeU
  have hUsum : (∑ x ∈ U, bareDegree G x) ≤ 35 + W.card := by
    have h := sum_grade8_cap U hUgrade W.card (by simp [W])
    simpa [hUcard, Nat.mul_comm] using h
  have hHighUpper : (∑ x ∈ S, bareDegree G x) ≤ 53 + W.card := by
    have hDupper : (∑ x ∈ D, bareDegree G x) ≤ 18 := by
      calc
        _ ≤ 9 * D.card := hDsum
        _ = 18 := by simp [hDcardEq]
    have hSplitHigh := hSplit
    omega
  have hpNeV : p ≠ v := by
    intro heq
    subst v
    exact hpNotX ((mem_filter.mp hvZ).1)
  have hPContacts : 2 + W.card ≤ bareContacts G J p := by
    let P := Q ∪ W
    have hDisj : Disjoint Q W := by
      apply Finset.disjoint_left.mpr
      intro x hxQ hxW
      have hxW' := (mem_filter.mp hxW).1
      have hxX := hUX hxW'
      have hxY := (mem_erase.mp hxQ).2
      exact (mem_sdiff.mp hxY).2 hxX
    have hPsub : P ⊆ J.filter (Bare G p) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxQ | hxW
      · exact mem_filter.mpr ⟨(mem_inter.mp (hQsubS hxQ)).1, hPAllQ x hxQ⟩
      · have hxU := (mem_filter.mp hxW).1
        have hxS := (mem_sdiff.mp hxU).1
        have hxZ : x ∈ Z := hWsubZ hxW
        have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ
        exact mem_filter.mpr ⟨(mem_inter.mp hxS).1, (mem_filter.mp hxR).2⟩
    have hPcard : P.card = 2 + W.card := by
      simp [P, hDisj, hQcard, Nat.add_comm]
    change 2 + W.card ≤ (J.filter (Bare G p)).card
    rw [← hPcard]
    exact card_le_card hPsub
  have hExP : W.card ≤ bareContacts G J p - 2 := by omega
  have hExPair : 2 + W.card ≤ ∑ x ∈ insert p ({v} : Finset (Fin 67)),
      (bareContacts G J x - 2) := by
    have hpvNe : p ≠ v := hpNeV
    simp [hpvNe]
    omega
  have hPairSub : insert p ({v} : Finset (Fin 67)) ⊆ univ \ J := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact Finset.mem_sdiff.mpr ⟨mem_univ _, hpNotJ⟩
    · have heq : x = v := by simpa using hxv
      subst x
      exact Finset.mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩
  have hExAll : 2 + W.card ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have h := sum_le_sum_of_subset_of_nonneg (s := insert p ({v} : Finset (Fin 67)))
      (t := univ \ J) (f := fun x => bareContacts G J x - 2) hPairSub
      (by intros; exact Nat.zero_le _)
    exact le_trans hExPair h
  have hRawLowerW : 76 + W.card ≤ (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by omega
  have hRawUpperW : (∑ x ∈ J, bareDegree G x) ≤ 73 + W.card := by
    rw [hSplitJ]
    omega
  omega
open Classical in
/-- In the width-ten four-spoke profile, dropping p from a local eleven still
forces raw degree 56 and then a second omitted high contributes extra excess. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_twelve_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hJHigh : (J ∩ H).card ≤ 9) (hpNotJ : p ∉ J) (hvNotJ : v ∉ J)
    (hRetained : 3 ≤ bareContacts G (J \ H) v) (hvZ : v ∈ (I ∩ H).filter
      (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)) (hpv : Bare G p v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  let Q := Y.erase p
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hKcard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZcard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hRcard' : (X.filter (Bare G p)).card = 4 := by simpa [X] using hRcard
  have hZsubR : Z ⊆ X.filter (Bare G p) := by
    simpa [X, Z, K, Y] using
      rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_all_V_in_hub
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  have hZ_eq_R : Z = X.filter (Bare G p) :=
    Finset.eq_of_subset_of_card_le hZsubR (by rw [hZcard, hRcard'])
  have hR_eq_Z : X.filter (Bare G p) = Z := hZ_eq_R.symm
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hxlt := (mem_filter.mp hxK).2
    have hx7 := (mem_filter.mp hxZ).2.2
    omega
  have hDef : (∑ x ∈ X, (7 - spokes G H x)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKDef : (∑ x ∈ K, (7 - spokes G H x)) ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hSub
    omega
  have hKSp (x : Fin 67) (hx : x ∈ K) : spokes G H x = 6 := by
    have hxlt := (mem_filter.mp hx).2
    have hxcap := hSp x (mem_inter.mp (mem_filter.mp hx).1).2
    have hOther : ∑ y ∈ K.erase x, (7 - spokes G H y) ≥ 1 := by
      have hErase : (K.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx, hKcard]
      have hOneSum : (∑ y ∈ K.erase x, (1 : ℕ)) = 1 := by simp [hErase]
      have hLe : (∑ y ∈ K.erase x, (1 : ℕ)) ≤
          ∑ y ∈ K.erase x, (7 - spokes G H y) := by
        apply sum_le_sum
        intro y hy
        have hyK := (Finset.mem_erase.mp hy).2
        have hylt := (mem_filter.mp hyK).2
        have hycap := hSp y (mem_inter.mp (mem_filter.mp hyK).1).2
        omega
      rw [← hOneSum]
      exact hLe
    have hOne : 1 ≤ 7 - spokes G H x := by omega
    have hSplit := sum_erase_add (s := K) (f := fun y => 7 - spokes G H y) hx
    omega
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hXgrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 9 :=
    hBudget.2.2 (by simp [X, hWidth] : 9 ≤ X.card) x hx
  have hpNotX : p ∉ X := by
    intro hpX
    have h := hXgrade p hpX
    omega
  have hYcard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := Finset.mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hQcard : Q.card = 2 := by
    rw [Finset.card_erase_of_mem hpY, hYcard]
  have hPHigh : bareContacts G H p = 6 := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hPX : bareContacts G X p = 4 := by
    change (X.filter (Bare G p)).card = 4
    exact hRcard'
  have hPY : bareContacts G Y p = 2 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) p
    have hSub : X ⊆ H := inter_subset_right
    have hPart' : bareContacts G Y p + bareContacts G X p = bareContacts G H p := by
      simpa [Y, inter_eq_right.mpr hSub] using hPart
    rw [hPHigh, hPX] at hPart'
    omega
  have hPAllQ : ∀ q ∈ Q, Bare G p q := by
    intro q hq
    have hFilterSub : Y.filter (Bare G p) ⊆ Q := by
      intro y hy
      have hyY := (mem_filter.mp hy).1
      have hyBare := (mem_filter.mp hy).2
      have hyNe : y ≠ p := by
        intro heq
        subst y
        exact hyBare.1.ne rfl
      exact Finset.mem_erase.mpr ⟨hyNe, hyY⟩
    have hFilterCard : (Y.filter (Bare G p)).card = 2 := by
      change bareContacts G Y p = 2
      exact hPY
    have hFilterEq : Y.filter (Bare G p) = Q :=
      Finset.eq_of_subset_of_card_le hFilterSub (by rw [hFilterCard, hQcard])
    have hqMem : q ∈ Y.filter (Bare G p) := by simpa [Q, hFilterEq] using hq
    exact (mem_filter.mp hqMem).2
  have hPContactQ : bareContacts G Q p = 2 := by
    change (Q.filter (Bare G p)).card = 2
    have hEq : Q.filter (Bare G p) = Q := by
      apply Finset.Subset.antisymm
      · exact filter_subset _ _
      · intro q hq
        exact mem_filter.mpr ⟨hq, hPAllQ q hq⟩
    rw [hEq, hQcard]
  have hKgrade (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 8 := by
    have hxX := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxX).2
    have hxSp := hKSp x hx
    have hRow : bareContacts G H x ≤ 2 := by
      let N := H.filter (Bare G x)
      have hNsub : N ⊆ Q := by
        intro y hy
        have hyH := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        have hyX : y ∉ X := by
          intro hyX
          exact hI (mem_inter.mp hxX).1 (mem_inter.mp hyX).1 hyBare.1.ne hyBare.1
        have hyNeP : y ≠ p := by
          intro hyp
          subst y
          have hpR : x ∈ X.filter (Bare G p) :=
            mem_filter.mpr ⟨hxX, ⟨hyBare.1.symm, by
              intro ⟨w, hwx, hwp⟩
              exact hyBare.2 ⟨w, hwp, hwx⟩⟩⟩
          have hpZ : x ∈ Z := by simpa [hR_eq_Z] using hpR
          exact (Finset.disjoint_left.mp hKZDisj) hx hpZ
        exact Finset.mem_erase.mpr ⟨hyNeP, Finset.mem_sdiff.mpr ⟨hyH, hyX⟩⟩
      have hNcard : N.card ≤ 2 := by
        calc
          N.card ≤ Q.card := Finset.card_le_card hNsub
          _ = 2 := hQcard
      change N.card ≤ 2
      exact hNcard
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hRegularGrade (x : Fin 67) (hx : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareDegree G x ≤ 7 := by
    have hxH := (mem_inter.mp hx).2
    have hxSp : spokes G H x = 7 := by
      have hxNotLt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hx, hlt⟩)
      have hxCap := hSp x hxH
      omega
    have hxGrade := hXgrade x hx
    by_contra! hbad
    have hcases : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
    rcases hcases with hb8 | hb9
    · exact hxZ (mem_filter.mpr ⟨hx, hb8, hxSp⟩)
    · exact hNoA x hxH hb9 hxSp
  have hQHigh (q : Fin 67) (hq : q ∈ Q) : bareDegree G q ≤ 9 := by
    have hContactsX : bareContacts G X q = 2 := by
      have h := hGeom.2.2.2.1 q hq
      simpa [X, Y, Q] using h
    have hContactsY : bareContacts G Y q ≤ 1 := by
      let N := Y.filter (Bare G q)
      have hNsub : N ⊆ ({p} : Finset (Fin 67)) := by
        intro y hy
        have hyY := (mem_filter.mp hy).1
        have hyBare := (mem_filter.mp hy).2
        by_cases hyp : y = p
        · simpa [hyp] using (Finset.mem_singleton_self p)
        · have hyQ : y ∈ Q := Finset.mem_erase.mpr ⟨by
            intro hyEq
            subst y
            exact hyp rfl, hyY⟩
          have hqp : Bare G q p := by
            have hqp0 := hPAllQ q hq
            refine ⟨hqp0.1.symm, ?_⟩
            rintro ⟨w, hwq, hwp⟩
            exact hqp0.2 ⟨w, hwp, hwq⟩
          have hypBare := hPAllQ y hyQ
          exact False.elim (hqp.2 ⟨y, hyBare.1.symm, hypBare.1.symm⟩)
      have hNcard : N.card ≤ 1 := by
        calc
          N.card ≤ ({p} : Finset (Fin 67)).card := Finset.card_le_card hNsub
          _ = 1 := by simp
      change N.card ≤ 1
      exact hNcard
    have hContactsH : bareContacts G H q ≤ 3 := by
      have hPart := bareContacts_partition (G := G) (I := H) (H := X) q
      have hSub : X ⊆ H := inter_subset_right
      have hPart' : bareContacts G Y q + bareContacts G X q = bareContacts G H q := by
        simpa [Y, inter_eq_right.mpr hSub] using hPart
      omega
    have hGrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp (mem_sdiff.mp
      (Finset.mem_erase.mp hq).2).1
    by_contra! h10
    have hb10 : bareDegree G q = 10 := by omega
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp
      (mem_sdiff.mp (Finset.mem_erase.mp hq).2).1 hb10
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) q
    rw [hEq] at hCut
    omega
  have hpS : p ∉ S := by
    intro hpS
    exact hpNotJ (mem_inter.mp hpS).1
  have hSgrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxQ : x ∈ Q
    · exact hQHigh x hxQ
    · have hxX : x ∈ X := by
        have hxY : x ∉ Y := by
          intro hxY
          have hxP := hpY
          have hxNotP : x ≠ p := by
            intro hEq
            subst x
            exact hpS (mem_inter.mpr ⟨(mem_inter.mp hx).1, hpH⟩)
          have hxQ' : x ∈ Q := Finset.mem_erase.mpr ⟨hxNotP, hxY⟩
          exact hxQ hxQ'
        by_contra hxX
        exact hxY (Finset.mem_sdiff.mpr ⟨hxH, hxX⟩)
      by_cases hxK : x ∈ K
      · exact le_trans (hKgrade x hxK) (by omega)
      · by_cases hxZ : x ∈ Z
        · have hx8 := (mem_filter.mp hxZ).2.1
          omega
        · exact le_trans (hRegularGrade x hxX hxK hxZ) (by omega)
  let D := S ∩ Q
  let U := S \ Q
  have hSgradeU (x : Fin 67) (hx : x ∈ U) : bareDegree G x ≤ 8 := by
    have hxS := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxNotQ := (mem_sdiff.mp hx).2
    have hxX : x ∈ X := by
      by_contra hxNotX
      have hxY : x ∈ Y := Finset.mem_sdiff.mpr ⟨hxH, hxNotX⟩
      have hxNotP : x ≠ p := by
        intro hEq
        subst x
        exact hpNotJ hxJ
      exact hxNotQ (Finset.mem_erase.mpr ⟨hxNotP, hxY⟩)
    by_cases hxK : x ∈ K
    · exact hKgrade x hxK
    · by_cases hxZ : x ∈ Z
      · have hx8 := (mem_filter.mp hxZ).2.1
        omega
      · exact le_trans (hRegularGrade x hxX hxK hxZ) (by omega)
  have hDcard : D.card ≤ 2 := by
    calc
      D.card ≤ Q.card := card_le_card inter_subset_right
      _ = 2 := hQcard
  have hDsum : (∑ x ∈ D, bareDegree G x) ≤ 9 * D.card := by
    calc
      _ ≤ ∑ x ∈ D, (9 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hQHigh x (mem_inter.mp hx).2
      _ = 9 * D.card := by simp [Nat.mul_comm]
  have hUsum : (∑ x ∈ U, bareDegree G x) ≤ 8 * U.card := by
    calc
      _ ≤ ∑ x ∈ U, (8 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact hSgradeU x hx
      _ = 8 * U.card := by simp [Nat.mul_comm]
  have hSplit : (∑ x ∈ D, bareDegree G x) + (∑ x ∈ U, bareDegree G x) =
      ∑ x ∈ S, bareDegree G x := by
    have h := sum_sdiff (f := bareDegree G) (show D ⊆ S from inter_subset_left)
    have h' : (∑ x ∈ U, bareDegree G x) + (∑ x ∈ D, bareDegree G x) =
        ∑ x ∈ S, bareDegree G x := by simpa [D, U, inter_comm] using h
    omega
  have hCard : D.card + U.card = S.card := by
    have h := card_sdiff_add_card_inter S Q
    dsimp [D, U]
    simpa [inter_comm] using h
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card + 2 := by
    rw [← hSplit, ← hCard]
    calc
      _ ≤ 9 * D.card + 8 * U.card := add_le_add hDsum hUsum
      _ = 8 * (D.card + U.card) + D.card := by omega
      _ ≤ 8 * (D.card + U.card) + 2 := by omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hCardJ : (J \ H).card + S.card = 12 := by
    have h := card_sdiff_add_card_inter J H
    simpa [S, hJ12] using h
  have hSle : S.card ≤ 9 := by simpa [S] using hJHigh
  have hLowCard : (J \ H).card = 12 - S.card := by omega
  have hSplitJ : (∑ x ∈ J, bareDegree G x) =
      (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := by
    have hs := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    simpa [S, sdiff_inter_self_left] using hs.symm
  have hRawUpperFormula : (∑ x ∈ J, bareDegree G x) ≤ 62 + 3 * S.card := by
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplitJ
      _ ≤ 5 * (J \ H).card + (8 * S.card + 2) := add_le_add hLowSum hHighSum
      _ = 5 * (12 - S.card) + (8 * S.card + 2) := by rw [hLowCard]
      _ = 62 + 3 * S.card := by omega
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 89 := by omega
  have hMarked : 3 ≤ bareContacts G J v := by
    have hp := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hp
    omega
  have hFloor : 84 ≤ effective G J :=
    effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJInd hLocal hJ12
  change 84 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRawEq
  have hExV : 1 ≤ bareContacts G J v - 2 := by omega
  have hExSet : 1 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  have hRawLower : 85 ≤ (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by omega
  have hRawLowerJ : 85 ≤ ∑ x ∈ J, bareDegree G x := by omega
  have hUX : U ⊆ X := by
    intro x hx
    have hxS := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxNotQ := (mem_sdiff.mp hx).2
    by_contra hxNotX
    have hxY : x ∈ Y := Finset.mem_sdiff.mpr ⟨hxH, hxNotX⟩
    have hxNotP : x ≠ p := by
      intro heq
      subst x
      exact hpNotJ hxJ
    exact hxNotQ (Finset.mem_erase.mpr ⟨hxNotP, hxY⟩)
  have sum_grade8_cap (A : Finset (Fin 67)) (hA : ∀ x ∈ A, bareDegree G x ≤ 8)
      (n : ℕ) (hCount : (A.filter (fun x => bareDegree G x = 8)).card ≤ n) :
      (∑ x ∈ A, bareDegree G x) ≤ 7 * A.card + n := by
    let W := A.filter (fun x => bareDegree G x = 8)
    have hWsub : W ⊆ A := filter_subset _ _
    have hCount' : W.card ≤ n := by simpa [W] using hCount
    have hRestGrade (x : Fin 67) (hx : x ∈ A \ W) : bareDegree G x ≤ 7 := by
      have hxA := (mem_sdiff.mp hx).1
      have hxNotW := (mem_sdiff.mp hx).2
      have hxNot8 : bareDegree G x ≠ 8 := by
        intro h8
        exact hxNotW (mem_filter.mpr ⟨hxA, h8⟩)
      have hxgrade := hA x hxA
      omega
    have hSplit := sum_sdiff (f := bareDegree G) (show W ⊆ A from hWsub)
    have hCardSplit := card_sdiff_add_card_inter A W
    have hCardSplit' : (A \ W).card + W.card = A.card := by
      simpa [inter_eq_right.mpr hWsub] using hCardSplit
    calc
      _ = (∑ x ∈ W, bareDegree G x) + (∑ x ∈ A \ W, bareDegree G x) := by omega
      _ ≤ (∑ x ∈ W, (8 : ℕ)) + (∑ x ∈ A \ W, (7 : ℕ)) := by
        apply add_le_add
        · apply sum_le_sum
          intro x hx
          rw [(mem_filter.mp hx).2]
        · apply sum_le_sum
          intro x hx
          exact hRestGrade x hx
      _ = 8 * W.card + 7 * (A \ W).card := by simp [Nat.mul_comm]
      _ = 7 * A.card + W.card := by omega
      _ ≤ 7 * A.card + n := by omega
  have hQtoK (q : Fin 67) (hq : q ∈ Q) : X.filter (Bare G q) = K := by
    have hSub : X.filter (Bare G q) ⊆ K := by
      intro x hx
      have hER := hGeom.2.2.2.2.2 q hq hx
      have hE := (Finset.mem_sdiff.mp hER).1
      have hNotR := (Finset.mem_sdiff.mp hER).2
      rcases Finset.mem_union.mp hE with hxK | hxZ
      · exact hxK
      · have hxZ' : x ∈ Z := by simpa [X, Z] using hxZ
        have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ'
        exact False.elim (hNotR hxR)
    have hCard : (X.filter (Bare G q)).card = 2 := by
      change bareContacts G X q = 2
      exact hGeom.2.2.2.1 q hq
    exact Finset.eq_of_subset_of_card_le hSub (by rw [hCard, hKcard])
  have hCardD : D.card ≤ 2 := by
    calc
      D.card ≤ Q.card := card_le_card inter_subset_right
      _ = 2 := hQcard
  have hD0 : D.card = 0 → False := by
    intro hd
    have hUcard : U.card = S.card := by rw [hd] at hCard; omega
    have hWsub : (U.filter (fun x => bareDegree G x = 8)) ⊆ K ∪ Z := by
      intro x hx
      have hxU := (mem_filter.mp hx).1
      have hxX := hUX hxU
      have hx8 := (mem_filter.mp hx).2
      by_cases hxK : x ∈ K
      · exact Finset.mem_union.mpr (Or.inl hxK)
      · by_cases hxZ : x ∈ Z
        · exact Finset.mem_union.mpr (Or.inr hxZ)
        · have hlt := hRegularGrade x hxX hxK hxZ
          omega
    have hWcard : (U.filter (fun x => bareDegree G x = 8)).card ≤ 6 := by
      calc
        _ ≤ (K ∪ Z).card := card_le_card hWsub
        _ = 6 := by simp [card_union_of_disjoint hKZDisj, hKcard, hZcard]
    have hUgrade : ∀ x ∈ U, bareDegree G x ≤ 8 := hSgradeU
    have hUsum0 := sum_grade8_cap U hUgrade 6 hWcard
    have hDsum0 : (∑ x ∈ D, bareDegree G x) = 0 := by
      have h := hDsum
      rw [hd] at h
      omega
    have hHigh := hSplit.symm
    omega
  have hD1 : D.card = 1 → False := by
    intro hd
    obtain ⟨q, hqD⟩ := card_pos.mp (by rw [hd]; norm_num : 0 < D.card)
    have hqQ : q ∈ Q := (mem_inter.mp hqD).2
    have hqS : q ∈ S := (mem_inter.mp hqD).1
    have hDisjUK : Disjoint U K := by
      apply Finset.disjoint_left.mpr
      intro x hxU hxK
      have hxFilter : x ∈ X.filter (Bare G q) := by rw [hQtoK q hqQ]; exact hxK
      have hxBare := (mem_filter.mp hxFilter).2
      exact hJInd (mem_inter.mp hqS).1 (mem_inter.mp (mem_sdiff.mp hxU).1).1 hxBare.1.ne hxBare.1
    have hWsub : (U.filter (fun x => bareDegree G x = 8)) ⊆ Z := by
      intro x hx
      have hxU := (mem_filter.mp hx).1
      have hxX := hUX hxU
      have hx8 := (mem_filter.mp hx).2
      have hxNotK : x ∉ K := by
        intro hxK
        exact (Finset.disjoint_left.mp hDisjUK) hxU hxK
      by_cases hxZ : x ∈ Z
      · exact hxZ
      · have hlt := hRegularGrade x hxX hxNotK hxZ
        omega
    have hWcard : (U.filter (fun x => bareDegree G x = 8)).card ≤ 4 := by
      calc
        _ ≤ Z.card := card_le_card hWsub
        _ = 4 := hZcard
    have hUcard : U.card + 1 = S.card := by rw [hd] at hCard; omega
    have hUgrade : ∀ x ∈ U, bareDegree G x ≤ 8 := hSgradeU
    have hUsumTight : (∑ x ∈ U, bareDegree G x) ≤ 7 * S.card - 3 := by
      have hW := sum_grade8_cap U hUgrade 4 hWcard
      calc
        _ ≤ 7 * U.card + 4 := hW
        _ = 7 * S.card - 3 := by omega
    have hDsum1 : (∑ x ∈ D, bareDegree G x) ≤ 9 := by
      calc
        _ ≤ 9 * D.card := hDsum
        _ = 9 := by simp [hd]
    have hHigh := hSplit.symm
    omega
  have hDcardEq : D.card = 2 := by
    by_contra hnot
    have hCases : D.card = 0 ∨ D.card = 1 := by omega
    rcases hCases with hd | hd
    · exact False.elim (hD0 hd)
    · exact False.elim (hD1 hd)
  have hDEqQ : D = Q := by
    apply Finset.eq_of_subset_of_card_le (show D ⊆ Q from inter_subset_right)
    rw [hDcardEq, hQcard]
  have hQsubS : Q ⊆ S := by rw [← hDEqQ]; exact inter_subset_left
  have hUcard : U.card + 2 = S.card := by rw [hDcardEq] at hCard; omega
  have hUKdisj : Disjoint U K := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxK
    obtain ⟨q, hqQ⟩ := card_pos.mp (by rw [hQcard]; norm_num : 0 < Q.card)
    have hxFilter : x ∈ X.filter (Bare G q) := by rw [hQtoK q hqQ]; exact hxK
    have hxBare := (mem_filter.mp hxFilter).2
    exact hJInd (mem_inter.mp (hQsubS hqQ)).1 (mem_inter.mp (mem_sdiff.mp hxU).1).1 hxBare.1.ne hxBare.1
  let W := U.filter (fun x => bareDegree G x = 8)
  have hWsubZ : W ⊆ Z := by
    intro x hx
    have hxU := (mem_filter.mp hx).1
    have hxX := hUX hxU
    have hx8 := (mem_filter.mp hx).2
    have hxNotK : x ∉ K := by intro hxK; exact (Finset.disjoint_left.mp hUKdisj) hxU hxK
    by_cases hxZ : x ∈ Z
    · exact hxZ
    · have hlt := hRegularGrade x hxX hxNotK hxZ
      omega
  have hzCard : W.card ≤ 4 := by
    calc
      _ ≤ Z.card := card_le_card hWsubZ
      _ = 4 := hZcard
  have hUgrade : ∀ x ∈ U, bareDegree G x ≤ 8 := hSgradeU
  have hUsum : (∑ x ∈ U, bareDegree G x) ≤ 7 * S.card - 14 + W.card := by
    have h := sum_grade8_cap U hUgrade W.card (by simp [W])
    omega
  have hHighUpper : (∑ x ∈ S, bareDegree G x) ≤ 4 + 7 * S.card + W.card := by
    have hDupper : (∑ x ∈ D, bareDegree G x) ≤ 18 := by
      calc
        _ ≤ 9 * D.card := hDsum
        _ = 18 := by simp [hDcardEq]
    have hSplitHigh := hSplit
    omega
  have hpNeV : p ≠ v := by
    intro heq
    subst v
    exact hpNotX ((mem_filter.mp hvZ).1)
  have hPContacts : 2 + W.card ≤ bareContacts G J p := by
    let P := Q ∪ W
    have hDisj : Disjoint Q W := by
      apply Finset.disjoint_left.mpr
      intro x hxQ hxW
      have hxW' := (mem_filter.mp hxW).1
      have hxX := hUX hxW'
      have hxY := (mem_erase.mp hxQ).2
      exact (mem_sdiff.mp hxY).2 hxX
    have hPsub : P ⊆ J.filter (Bare G p) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxQ | hxW
      · exact mem_filter.mpr ⟨(mem_inter.mp (hQsubS hxQ)).1, hPAllQ x hxQ⟩
      · have hxU := (mem_filter.mp hxW).1
        have hxS := (mem_sdiff.mp hxU).1
        have hxZ : x ∈ Z := hWsubZ hxW
        have hxR : x ∈ X.filter (Bare G p) := by simpa [hR_eq_Z] using hxZ
        exact mem_filter.mpr ⟨(mem_inter.mp hxS).1, (mem_filter.mp hxR).2⟩
    have hPcard : P.card = 2 + W.card := by
      simp [P, hDisj, hQcard, Nat.add_comm]
    change 2 + W.card ≤ (J.filter (Bare G p)).card
    rw [← hPcard]
    exact card_le_card hPsub
  have hExP : W.card ≤ bareContacts G J p - 2 := by omega
  have hExPair : 1 + W.card ≤ ∑ x ∈ insert p ({v} : Finset (Fin 67)),
      (bareContacts G J x - 2) := by
    have hpvNe : p ≠ v := hpNeV
    simp [hpvNe]
    omega
  have hPairSub : insert p ({v} : Finset (Fin 67)) ⊆ univ \ J := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact Finset.mem_sdiff.mpr ⟨mem_univ _, hpNotJ⟩
    · have heq : x = v := by simpa using hxv
      subst x
      exact Finset.mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩
  have hExAll : 1 + W.card ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have h := sum_le_sum_of_subset_of_nonneg (s := insert p ({v} : Finset (Fin 67)))
      (t := univ \ J) (f := fun x => bareContacts G J x - 2) hPairSub
      (by intros; exact Nat.zero_le _)
    exact le_trans hExPair h
  have hRawLowerW : 76 + W.card ≤ (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by omega
  have hRawUpperW : (∑ x ∈ J, bareDegree G x) ≤ 73 + W.card := by
    rw [hSplitJ]
    omega
  omega
open Classical in
/-- If p is retained in an order-eleven V-leaf successor, the two selected
six-spoke anchors are the only highs besides p that can reach degree eight.
The raw cap 74 conflicts with the local floor and the marked leaf excess. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_eleven_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hJHigh : (J ∩ H).card ≤ 7) (hpJ : p ∈ J) (hvNotJ : v ∉ J)
    (hRetained : 4 ≤ bareContacts G (J \ H) v) (hpv : Bare G p v) : False := by
  have hRaw := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_eleven_raw_cap
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hJ11 hJHigh hpJ
  have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
  change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
  have hpBare : Bare G v p := by
    refine ⟨hpv.1.symm, ?_⟩
    rintro ⟨w, hwv, hwp⟩
    exact hpv.2 ⟨w, hwp, hwv⟩
  have hpContact : 1 ≤ bareContacts G (J ∩ H) v := by
    have hpMem : p ∈ (J ∩ H).filter (Bare G v) :=
      mem_filter.mpr ⟨mem_inter.mpr ⟨hpJ, hpH⟩, hpBare⟩
    have hpPos : 0 < ((J ∩ H).filter (Bare G v)).card := card_pos.mpr ⟨p, hpMem⟩
    simpa [bareContacts] using hpPos
  have hMarked : 5 ≤ bareContacts G J v := by omega
  have hFloor : 74 ≤ effective G J :=
    effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJInd hLocal hJ11
  change 74 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRawEq
  have hExV : 3 ≤ bareContacts G J v - 2 := by omega
  have hEx : 3 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  have hRawLower : 77 ≤ (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by omega
  omega

open Classical in
/-- The same K/Z crossing cap rules out retaining p in an order-twelve V-leaf
successor, even before using the extra excess forced at v. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_twelve_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hJHigh : (J ∩ H).card ≤ 9) (hpJ : p ∈ J) : False := by
  have hRaw := rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_twelve_raw_cap
    ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hJ12 hJHigh hpJ
  have hFloor : 84 ≤ effective G J :=
    effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJInd hLocal hJ12
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRawEq
  change 84 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  omega

open Classical in
/-- The z=4 width-ten V-leaf chain has no local endpoint of order 9–12.
When p is omitted at order ten, its retained starting high anchor sharpens
the chain's high-width bound by one. -/
theorem rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_V_successor_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4)
    (hWidth : (I ∩ H).card = 10)
    (hRcard : ((I ∩ H).filter (Bare G p)).card = 4) : False := by
  obtain ⟨v, hvZ, hRest⟩ :=
    rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_V_leaf_successor
      ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard
  obtain ⟨J, m, hpv, hJInd, hLocal, hChain, hJCard, hm4, hJHigh,
    hmPos, hRetained, hvNotJ⟩ := hRest
  let B := ManyHigh.bareRow G v
  have hv8 : bareDegree G v = 8 := (mem_filter.mp hvZ).2.1
  have hv7 : spokes G H v = 7 := (mem_filter.mp hvZ).2.2
  have hpv' : Bare G v p := by
    refine ⟨hpv.1.symm, ?_⟩
    rintro ⟨w, hwv, hwp⟩
    exact hpv.2 ⟨w, hwp, hwv⟩
  have hpB : p ∈ B := by
    exact mem_filter.mpr ⟨mem_univ _, hpv'⟩
  have hBHighCard : (B ∩ H).card = 1 := by
    obtain ⟨hCut, _⟩ := bare_row_cut (G := G) (H := H) v
    change (B ∩ H).card + spokes G H v = bareDegree G v at hCut
    omega
  have hpBHigh : p ∈ B ∩ H := mem_inter.mpr ⟨hpB, hpH⟩
  have hBHighSub : B ∩ H ⊆ ({p} : Finset (Fin 67)) := by
    intro x hx
    by_contra hxp
    have hxne : x ≠ p := by simpa using hxp
    have hPair : ({p, x} : Finset (Fin 67)) ⊆ B ∩ H := by
      intro y hy
      rcases Finset.mem_insert.mp hy with hyP | hyX
      · simpa [hyP] using hpBHigh
      · have hyX' : y = x := Finset.mem_singleton.mp hyX
        subst y
        exact hx
    have hPairCard : ({p, x} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hxne]
    have hCardLe := Finset.card_le_card hPair
    rw [hBHighCard] at hCardLe
    omega
  have hBHighEq : B ∩ H = {p} :=
    Finset.eq_of_subset_of_card_le hBHighSub (by rw [hBHighCard]; simp)
  have hmCases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hmCases with hm | hm | hm | hm
  · subst m
    have hJ9 : J.card = 9 := by simpa using hJCard
    have hJHigh' : (J ∩ H).card ≤ 3 := by simpa using hJHigh
    have hRetained' : 6 ≤ bareContacts G (J \ H) v := by simpa using hRetained
    by_cases hpJ : p ∈ J
    · exact rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_nine_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hvZ hpv
        hJInd hLocal hJ9 hJHigh' hpJ hvNotJ hRetained'
    · exact rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_nine_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hLocal
        hJ9 hJHigh' hpJ hvNotJ hRetained' hvZ hpv
  · subst m
    have hJ10 : J.card = 10 := by simpa using hJCard
    have hJHigh' : (J ∩ H).card ≤ 5 := by simpa using hJHigh
    have hRetained' : 5 ≤ bareContacts G (J \ H) v := by simpa using hRetained
    by_cases hpJ : p ∈ J
    · exact rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_ten_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hLocal
        hJ10 hJHigh' hpJ hvNotJ hRetained' hpv
    · have hHighNewSub : J ∩ H ⊆ J \ B := by
        intro x hx
        apply Finset.mem_sdiff.mpr
        refine ⟨(mem_inter.mp hx).1, ?_⟩
        intro hxB
        have hxBHigh : x ∈ B ∩ H := mem_inter.mpr ⟨hxB, (mem_inter.mp hx).2⟩
        have hxP : x = p := by
          have hxSingleton : x ∈ ({p} : Finset (Fin 67)) := hBHighSub hxBHigh
          exact Finset.mem_singleton.mp hxSingleton
        subst x
        exact hpJ (mem_inter.mp hx).1
      have hChainBounds := enlargement_chain_bounds hChain
      have hJHigh4 : (J ∩ H).card ≤ 4 := by
        calc
          _ ≤ (J \ B).card := card_le_card hHighNewSub
          _ ≤ 2 * 2 := hChainBounds.2.2
          _ = 4 := by norm_num
      exact rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_ten_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hLocal
        hJ10 hJHigh4 hpJ hvNotJ hRetained' hvZ hpv
  · subst m
    have hJ11 : J.card = 11 := by simpa using hJCard
    have hJHigh' : (J ∩ H).card ≤ 7 := by simpa using hJHigh
    have hRetained' : 4 ≤ bareContacts G (J \ H) v := by simpa using hRetained
    by_cases hpJ : p ∈ J
    · exact rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_eleven_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hLocal
        hJ11 hJHigh' hpJ hvNotJ hRetained' hpv
    · exact rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_eleven_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hLocal
        hJ11 hJHigh' hpJ hvNotJ hRetained' hvZ hpv
  · subst m
    have hJ12 : J.card = 12 := by simpa using hJCard
    have hJHigh' : (J ∩ H).card ≤ 9 := by simpa using hJHigh
    have hRetained' : 3 ≤ bareContacts G (J \ H) v := by simpa using hRetained
    by_cases hpJ : p ∈ J
    · exact rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_twelve_impossible
        (v := v)
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hLocal
        hJ12 hJHigh' hpJ
    · exact rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_twelve_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hpH hp10 hc4 hWidth hRcard hJInd hLocal
        hJ12 hJHigh' hpJ hvNotJ hRetained' hvZ hpv

open Classical in
theorem rank_twelve_no_eight_noA_full_width_ten_high_selected_geometry
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    let X := I ∩ H
    let K := X.filter (fun v => spokes G H v < 7)
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    K.card = 2 ∧ Z.card = 4 ∧ ∀ x ∈ K ∪ Z, Bare G p x := by
  let X := I ∩ H
  let K := X.filter (fun v => spokes G H v < 7)
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  have hWidth10 : 10 ≤ X.card := by
    change 10 ≤ (I ∩ H).card
    rw [hWidth]
    norm_num
  have hProfile := rank_twelve_no_eight_noA_large_z_grade_ten_selected_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hWidth10 (by simpa [X, Z] using hz) hpH hp10
  have hCross : bareContacts G X p = 6 := by
    have hLower : X.card - 6 ≤ bareContacts G X p := by simpa [X] using hProfile.1
    have hUpper : bareContacts G X p ≤ 6 := by simpa [X] using hProfile.2
    have ht12 : X.card = 12 := by simpa [X] using hWidth
    omega
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKCard : K.card ≤ 2 := by
    have hSub : K ⊆ X := filter_subset _ _
    have hKSum : (∑ v ∈ K, (7 - spokes G H v)) ≤
        ∑ v ∈ X, (7 - spokes G H v) := by
      have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hSub
      omega
    calc
      K.card = ∑ v ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        have hlt := (mem_filter.mp hv).2
        have hle := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
        omega
      _ ≤ ∑ v ∈ X, (7 - spokes G H v) := hKSum
      _ ≤ 2 := hDef
  have hZCard : Z.card ≤ 4 := by simpa [X, Z] using hz
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hlt := (mem_filter.mp hxK).2
    have heq := (mem_filter.mp hxZ).2.2
    omega
  have hRegularNoEdge (x : Fin 67) (hx : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hx).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hx, hlt⟩)
      have hs := hSp x hxH
      omega
    have hgrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hb7 : bareDegree G x ≤ 7 := by
      by_contra! hb
      have hc : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hc with hb8 | hb9 | hb10
      · exact hxZ (mem_filter.mpr ⟨hx, hb8, hsp7⟩)
      · exact hNoA x hxH hb9 hsp7
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five
          ctx hH hAlpha hSp hxH hb10
        omega
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  let R := X.filter (Bare G p)
  have hRsub : R ⊆ K ∪ Z := by
    intro x hx
    have hxX := (mem_filter.mp hx).1
    by_cases hxK : x ∈ K
    · exact mem_union.mpr (Or.inl hxK)
    · by_cases hxZ : x ∈ Z
      · exact mem_union.mpr (Or.inr hxZ)
      · have hzero := hRegularNoEdge x hxX hxK hxZ
        have hpInRow : p ∈ H.filter (Bare G x) := by
          have hpx := (mem_filter.mp hx).2
          exact mem_filter.mpr ⟨hpH, rank_twelve_no_eight_noA_large_z_bare_symm hpx⟩
        have hpos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨p, hpInRow⟩
        omega
  have hRcard : R.card = 6 := by
    change bareContacts G X p = 6
    exact hCross
  have hUnionCard : (K ∪ Z).card = 6 := by
    have hle : (K ∪ Z).card ≤ 6 := by
      calc
        _ ≤ K.card + Z.card := card_union_le _ _
        _ ≤ 6 := by omega
    have hge : 6 ≤ (K ∪ Z).card := by
      calc
        6 = R.card := hRcard.symm
        _ ≤ (K ∪ Z).card := card_le_card hRsub
    omega
  have hKZDisjCard : (K ∪ Z).card = K.card + Z.card := card_union_of_disjoint hKZDisj
  have hCardEq : K.card + Z.card = 6 := hKZDisjCard.symm.trans hUnionCard
  have hR_eq : R = K ∪ Z := Finset.eq_of_subset_of_card_le hRsub (by omega)
  have hKexact : K.card = 2 := by omega
  have hZexact : Z.card = 4 := by omega
  refine ⟨hKexact, hZexact, ?_⟩
  · intro x hx
    have hxR : x ∈ R := by rw [hR_eq]; exact hx
    exact (mem_filter.mp hxR).2

open Classical in
private theorem rank_twelve_no_eight_noA_full_width_ten_high_grade_envelope
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    let X := I ∩ H
    let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
    ∀ x ∈ H, x = p ∨ (x ∈ Z ∧ bareDegree G x = 8) ∨ bareDegree G x ≤ 7 := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  have hGeom := rank_twelve_no_eight_noA_full_width_ten_high_selected_geometry
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 (by simpa [X, hWidth])
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := hSelectedGrade p hpX
    omega
  have hYCard : Y.card = 1 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hRowHighBound (x : Fin 67) (hx : x ∈ X) : bareContacts G H x ≤ 1 := by
    let N := H.filter (Bare G x)
    have hNSub : N ⊆ Y := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hyAdj := (mem_filter.mp hy).2.1
      have hyNotX : y ∉ X := by
        intro hyX
        exact hI (mem_inter.mp hx).1 (mem_inter.mp hyX).1 hyAdj.ne hyAdj
      exact mem_sdiff.mpr ⟨hyH, hyNotX⟩
    have hNCard : N.card ≤ 1 := by
      calc
        N.card ≤ Y.card := card_le_card hNSub
        _ = 1 := hYCard
    change N.card ≤ 1
    exact hNCard
  have hKGrade (x : Fin 67) (hxK : x ∈ K) : bareDegree G x ≤ 7 := by
    have hxX := (mem_filter.mp hxK).1
    have hxSp := (mem_filter.mp hxK).2
    have hc6 : spokes G H x ≤ 6 := by omega
    have hRow := hRowHighBound x hxX
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hRegularGrade (x : Fin 67) (hxX : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareDegree G x ≤ 7 := by
    have hxH := (mem_inter.mp hxX).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hs := hSp x hxH
      omega
    have hb9 := hSelectedGrade x hxX
    by_contra! hb
    have hc : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
    rcases hc with hb8 | hb9'
    · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hsp7⟩)
    · exact hNoA x hxH hb9' hsp7
  dsimp only
  intro x hx
  by_cases hxp : x = p
  · exact Or.inl hxp
  · have hxX : x ∈ X := by
      by_contra hxNotX
      have hxY : x ∈ Y := mem_sdiff.mpr ⟨hx, hxNotX⟩
      have hTwo : 2 ≤ Y.card := by
        have hSub : insert p ({x} : Finset (Fin 67)) ⊆ Y := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hpY
          · exact hxY
        have hCard := card_le_card hSub
        have hpx : p ≠ x := Ne.symm hxp
        have hInsertCard : (insert p ({x} : Finset (Fin 67))).card = 2 := by simp [hpx]
        rw [hInsertCard, hYCard] at hCard
        omega
      omega
    by_cases hxK : x ∈ K
    · exact Or.inr (Or.inr (hKGrade x hxK))
    · by_cases hxZ : x ∈ Z
      · exact Or.inr (Or.inl ⟨hxZ, (mem_filter.mp hxZ).2.1⟩)
      · exact Or.inr (Or.inr (hRegularGrade x hxX hxK hxZ))

open Classical in
theorem rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_successor
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    let X := I ∩ H
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    ∃ v ∈ Z, ∃ J : Finset (Fin 67), ∃ m : ℕ,
      Bare G p v ∧ bareDegree G v = 8 ∧ spokes G H v = 7 ∧
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      EnlargementChain (ManyHigh.bareRow G v) J m ∧ J.card = 8 + m ∧
      m ≤ 4 ∧ (J ∩ H).card ≤ 1 + 2 * m ∧ 1 ≤ m ∧
      7 - m ≤ bareContacts G (J \ H) v ∧ v ∉ J := by
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  have hGeom := rank_twelve_no_eight_noA_full_width_ten_high_selected_geometry
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hZCard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  obtain ⟨v, hvZ⟩ := card_pos.mp (by rw [hZCard]; norm_num : 0 < Z.card)
  have hpv : Bare G p v := hGeom.2.2 v (mem_union.mpr (Or.inr hvZ))
  have hvType := (mem_filter.mp hvZ).2
  obtain ⟨J, m, hJInd, hLocal, hChain, hJCard, hm4, hJHigh, hmPos, hRetained, hvNotJ⟩ :=
    rank_twelve_no_eight_noA_width_nine_V_leaf_local_successor_profile
      ctx hAlpha hvType.1 hvType.2 hpH hpv
  exact ⟨v, hvZ, J, m, hpv, hvType.1, hvType.2, hJInd, hLocal, hChain,
    hJCard, hm4, hJHigh, hmPos, hRetained, hvNotJ⟩

open Classical in
theorem rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_order_nine_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvZ : v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7))
    (hpv : Bare G p v)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ9 : J.card = 9)
    (hJHigh : (J ∩ H).card ≤ 3) (hvNotJ : v ∉ J)
    (hRetained : 6 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_full_width_ten_high_selected_geometry
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hKCard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZCard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 (by simpa [X, hWidth])
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := hSelectedGrade p hpX
    omega
  have hYCard : Y.card = 1 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hRowHighBound (x : Fin 67) (hx : x ∈ X) : bareContacts G H x ≤ 1 := by
    let N := H.filter (Bare G x)
    have hNSub : N ⊆ Y := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hyAdj := (mem_filter.mp hy).2.1
      have hyNotX : y ∉ X := by
        intro hyX
        exact hI (mem_inter.mp hx).1 (mem_inter.mp hyX).1 hyAdj.ne hyAdj
      exact mem_sdiff.mpr ⟨hyH, hyNotX⟩
    have hNCard : N.card ≤ 1 := by
      calc
        N.card ≤ Y.card := card_le_card hNSub
        _ = 1 := hYCard
    change N.card ≤ 1
    exact hNCard
  have hKGrade (x : Fin 67) (hxK : x ∈ K) : bareDegree G x ≤ 7 := by
    have hxX := (mem_filter.mp hxK).1
    have hxH := (mem_inter.mp hxX).2
    have hxSp := (mem_filter.mp hxK).2
    have hc6 : spokes G H x ≤ 6 := by omega
    have hRow := hRowHighBound x hxX
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hRegularGrade (x : Fin 67) (hxX : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareDegree G x ≤ 7 := by
    have hxH := (mem_inter.mp hxX).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hs := hSp x hxH
      omega
    have hb9 := hSelectedGrade x hxX
    by_contra! hb
    have hc : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
    rcases hc with hb8 | hb9'
    · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hsp7⟩)
    · exact hNoA x hxH hb9' hsp7
  have hHighGrade (x : Fin 67) (hx : x ∈ H) :
      x = p ∨ (x ∈ Z ∧ bareDegree G x = 8) ∨ bareDegree G x ≤ 7 := by
    by_cases hxp : x = p
    · exact Or.inl hxp
    · have hxX : x ∈ X := by
        by_contra hxNotX
        have hxY : x ∈ Y := mem_sdiff.mpr ⟨hx, hxNotX⟩
        have hTwo : 2 ≤ Y.card := by
          have hSub : insert p ({x} : Finset (Fin 67)) ⊆ Y := by
            intro y hy
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hpY
            · exact hxY
          have hCard := card_le_card hSub
          have hpx : p ≠ x := Ne.symm hxp
          simp [hpx] at hCard
          omega
        omega
      by_cases hxK : x ∈ K
      · exact Or.inr (Or.inr (hKGrade x hxK))
      · by_cases hxZ : x ∈ Z
        · exact Or.inr (Or.inl ⟨hxZ, (mem_filter.mp hxZ).2.1⟩)
        · exact Or.inr (Or.inr (hRegularGrade x hxX hxK hxZ))
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤
      if hpS : p ∈ S then 10 + 7 * (S.card - 1) else 8 * S.card := by
    by_cases hpS : p ∈ S
    · have hRestGrade : ∀ x ∈ S \ {p}, bareDegree G x ≤ 7 := by
        intro x hx
        have hxS := (mem_sdiff.mp hx).1
        have hxNe : x ≠ p := by simpa using (mem_sdiff.mp hx).2
        have hxH := (mem_inter.mp hxS).2
        rcases hHighGrade x hxH with hxP | hxZ | hx7
        · exact (hxNe hxP).elim
        · have hpX : x ∈ K ∪ Z := mem_union.mpr (Or.inr hxZ.1)
          have hpx : Bare G p x := hGeom.2.2 x hpX
          have hpJ : p ∈ J := (mem_inter.mp hpS).1
          have hxJ : x ∈ J := (mem_inter.mp hxS).1
          exact False.elim (hJInd hpJ hxJ hpx.1.ne hpx.1)
        · exact hx7
      have hRestSum : (∑ x ∈ S \ {p}, bareDegree G x) ≤ 7 * (S \ {p}).card := by
        calc
          _ ≤ ∑ x ∈ S \ {p}, (7 : ℕ) := by
            apply sum_le_sum
            intro x hx
            exact hRestGrade x hx
          _ = 7 * (S \ {p}).card := by simp [Nat.mul_comm]
      have hSplit := sum_sdiff (f := bareDegree G) (show ({p} : Finset (Fin 67)) ⊆ S from by simp [hpS])
      have hSum : (∑ x ∈ S \ {p}, bareDegree G x) + bareDegree G p =
          ∑ x ∈ S, bareDegree G x := by
        simpa using hSplit
      have hCard0 := card_sdiff_add_card_inter S ({p} : Finset (Fin 67))
      change (S \ {p}).card + (S ∩ {p}).card = S.card at hCard0
      have hInter : (S ∩ {p}).card = 1 := by simp [hpS]
      rw [hInter] at hCard0
      have hGoal : (∑ x ∈ S, bareDegree G x) ≤ 10 + 7 * (S.card - 1) := by
        rw [← hSum, hp10]
        have hRest : (∑ x ∈ S \ {p}, bareDegree G x) ≤ 7 * (S.card - 1) := by
          have := hRestSum
          omega
        omega
      simpa [hpS] using hGoal
    · have hAllGrade : ∀ x ∈ S, bareDegree G x ≤ 8 := by
        intro x hx
        rcases hHighGrade x (mem_inter.mp hx).2 with hxP | hxZ | hx7
        · exact False.elim (hpS (hxP ▸ hx))
        · omega
        · omega
      have hGoal : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card := by
        calc
          _ ≤ ∑ x ∈ S, (8 : ℕ) := by
            apply sum_le_sum
            intro x hx
            exact hAllGrade x hx
          _ = 8 * S.card := by simp [Nat.mul_comm]
      simpa [hpS] using hGoal
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 54 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ J ∩ H, bareDegree G x) = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hCard : (J \ H).card + S.card = J.card := by
      simpa [S] using card_sdiff_add_card_inter J H
    rw [hJ9] at hCard
    have hLowMax : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (9 - S.card) := by
      have hLow := hLowSum
      omega
    by_cases hpS : p ∈ S
    · have hSCard : S.card ≤ 3 := hJHigh
      have hHi : (∑ x ∈ S, bareDegree G x) ≤ 10 + 7 * (S.card - 1) := by
        simpa [hpS] using hHighSum
      calc
        _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
        _ ≤ 5 * (9 - S.card) + (10 + 7 * (S.card - 1)) := add_le_add hLowMax hHi
        _ ≤ 54 := by
          have hSmin : 1 ≤ S.card := by
            have hp : p ∈ S := hpS
            have hpos : 0 < S.card := card_pos.mpr ⟨p, hp⟩
            omega
          have hSvals : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
          rcases hSvals with hs | hs | hs
          · rw [hs]
            norm_num
          · rw [hs]
            norm_num
          · rw [hs]
    · have hSCard : S.card ≤ 3 := hJHigh
      have hHi : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card := by
        simpa [hpS] using hHighSum
      calc
        _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
        _ ≤ 5 * (9 - S.card) + 8 * S.card := add_le_add hLowMax hHi
        _ ≤ 54 := by omega
  have hMarked : 6 ≤ bareContacts G J v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
    omega
  have hFloor : 52 ≤ effective G J :=
    effective_floor_at_local_nine ctx.fourFree ctx.no14 hJInd hLocal hJ9
  change 52 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hEx : 4 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  omega

open Classical in
theorem rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_order_ten_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvZ : v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7))
    (hpv : Bare G p v)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ10 : J.card = 10)
    (hJHigh : (J ∩ H).card ≤ 5) (hvNotJ : v ∉ J)
    (hRetained : 5 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let Y := H \ X
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_full_width_ten_high_selected_geometry
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hKCard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZCard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 (by simpa [X, hWidth])
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := hSelectedGrade p hpX
    omega
  have hYCard : Y.card = 1 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hRowHighBound (x : Fin 67) (hx : x ∈ X) : bareContacts G H x ≤ 1 := by
    let N := H.filter (Bare G x)
    have hNSub : N ⊆ Y := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hyAdj := (mem_filter.mp hy).2.1
      have hyNotX : y ∉ X := by
        intro hyX
        exact hI (mem_inter.mp hx).1 (mem_inter.mp hyX).1 hyAdj.ne hyAdj
      exact mem_sdiff.mpr ⟨hyH, hyNotX⟩
    have hNCard : N.card ≤ 1 := by
      calc
        N.card ≤ Y.card := card_le_card hNSub
        _ = 1 := hYCard
    change N.card ≤ 1
    exact hNCard
  have hKGrade (x : Fin 67) (hxK : x ∈ K) : bareDegree G x ≤ 7 := by
    have hxX := (mem_filter.mp hxK).1
    have hxH := (mem_inter.mp hxX).2
    have hxSp := (mem_filter.mp hxK).2
    have hc6 : spokes G H x ≤ 6 := by omega
    have hRow := hRowHighBound x hxX
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  have hRegularGrade (x : Fin 67) (hxX : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareDegree G x ≤ 7 := by
    have hxH := (mem_inter.mp hxX).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hs := hSp x hxH
      omega
    have hb9 := hSelectedGrade x hxX
    by_contra! hb
    have hc : bareDegree G x = 8 ∨ bareDegree G x = 9 := by omega
    rcases hc with hb8 | hb9'
    · exact hxZ (mem_filter.mpr ⟨hxX, hb8, hsp7⟩)
    · exact hNoA x hxH hb9' hsp7
  have hHighGrade (x : Fin 67) (hx : x ∈ H) :
      x = p ∨ (x ∈ Z ∧ bareDegree G x = 8) ∨ bareDegree G x ≤ 7 := by
    by_cases hxp : x = p
    · exact Or.inl hxp
    · have hxX : x ∈ X := by
        by_contra hxNotX
        have hxY : x ∈ Y := mem_sdiff.mpr ⟨hx, hxNotX⟩
        have hTwo : 2 ≤ Y.card := by
          have hSub : insert p ({x} : Finset (Fin 67)) ⊆ Y := by
            intro y hy
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hpY
            · exact hxY
          have hCard := card_le_card hSub
          have hpx : p ≠ x := Ne.symm hxp
          have hInsertCard : (insert p ({x} : Finset (Fin 67))).card = 2 := by simp [hpx]
          rw [hInsertCard, hYCard] at hCard
          omega
        omega
      by_cases hxK : x ∈ K
      · exact Or.inr (Or.inr (hKGrade x hxK))
      · by_cases hxZ : x ∈ Z
        · exact Or.inr (Or.inl ⟨hxZ, (mem_filter.mp hxZ).2.1⟩)
        · exact Or.inr (Or.inr (hRegularGrade x hxX hxK hxZ))
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤
      if hpS : p ∈ S then 10 + 7 * (S.card - 1) else 8 * S.card := by
    by_cases hpS : p ∈ S
    · have hRestGrade : ∀ x ∈ S \ {p}, bareDegree G x ≤ 7 := by
        intro x hx
        have hxS := (mem_sdiff.mp hx).1
        have hxNe : x ≠ p := by simpa using (mem_sdiff.mp hx).2
        have hxH := (mem_inter.mp hxS).2
        rcases hHighGrade x hxH with hxP | hxZ | hx7
        · exact (hxNe hxP).elim
        · have hpx : Bare G p x := hGeom.2.2 x (mem_union.mpr (Or.inr hxZ.1))
          have hpJ : p ∈ J := (mem_inter.mp hpS).1
          have hxJ : x ∈ J := (mem_inter.mp hxS).1
          exact False.elim (hJInd hpJ hxJ hpx.1.ne hpx.1)
        · exact hx7
      have hRestSum : (∑ x ∈ S \ {p}, bareDegree G x) ≤ 7 * (S \ {p}).card := by
        calc
          _ ≤ ∑ x ∈ S \ {p}, (7 : ℕ) := by
            apply sum_le_sum
            intro x hx
            exact hRestGrade x hx
          _ = 7 * (S \ {p}).card := by simp [Nat.mul_comm]
      have hSplit := sum_sdiff (f := bareDegree G) (show ({p} : Finset (Fin 67)) ⊆ S from by simp [hpS])
      have hSum : (∑ x ∈ S \ {p}, bareDegree G x) + bareDegree G p =
          ∑ x ∈ S, bareDegree G x := by simpa using hSplit
      have hCard0 := card_sdiff_add_card_inter S ({p} : Finset (Fin 67))
      change (S \ {p}).card + (S ∩ {p}).card = S.card at hCard0
      have hInter : (S ∩ {p}).card = 1 := by simp [hpS]
      rw [hInter] at hCard0
      have hGoal : (∑ x ∈ S, bareDegree G x) ≤ 10 + 7 * (S.card - 1) := by
        rw [← hSum, hp10]
        have hRest : (∑ x ∈ S \ {p}, bareDegree G x) ≤ 7 * (S.card - 1) := by
          have := hRestSum
          omega
        omega
      simpa [hpS] using hGoal
    · have hAllGrade : ∀ x ∈ S, bareDegree G x ≤ 8 := by
        intro x hx
        rcases hHighGrade x (mem_inter.mp hx).2 with hxP | hxZ | hx7
        · exact False.elim (hpS (hxP ▸ hx))
        · omega
        · omega
      have hGoal : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card := by
        calc
          _ ≤ ∑ x ∈ S, (8 : ℕ) := by
            apply sum_le_sum
            intro x hx
            exact hAllGrade x hx
          _ = 8 * S.card := by simp [Nat.mul_comm]
      simpa [hpS] using hGoal
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 65 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ J ∩ H, bareDegree G x) = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hCard : (J \ H).card + S.card = J.card := by
      simpa [S] using card_sdiff_add_card_inter J H
    rw [hJ10] at hCard
    have hLowMax : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (10 - S.card) := by
      have hLow := hLowSum
      omega
    by_cases hpS : p ∈ S
    · have hSCard : S.card ≤ 5 := hJHigh
      have hHi : (∑ x ∈ S, bareDegree G x) ≤ 10 + 7 * (S.card - 1) := by
        simpa [hpS] using hHighSum
      calc
        _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
        _ ≤ 5 * (10 - S.card) + (10 + 7 * (S.card - 1)) := add_le_add hLowMax hHi
        _ ≤ 65 := by
          have hSmin : 1 ≤ S.card := by
            have hpos : 0 < S.card := card_pos.mpr ⟨p, hpS⟩
            omega
          have hSvals : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
          rcases hSvals with hs | hs | hs | hs | hs
          · rw [hs]; norm_num
          · rw [hs]; norm_num
          · rw [hs]; norm_num
          · rw [hs]; norm_num
          · rw [hs]
            norm_num
    · have hSCard : S.card ≤ 5 := hJHigh
      have hHi : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card := by
        simpa [hpS] using hHighSum
      calc
        _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
        _ ≤ 5 * (10 - S.card) + 8 * S.card := add_le_add hLowMax hHi
        _ ≤ 65 := by omega
  have hMarked : 5 ≤ bareContacts G J v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
    omega
  have hFloor : 63 ≤ effective G J :=
    effective_floor_at_local_ten ctx.fourFree ctx.no14 hJInd hLocal hJ10
  change 63 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) =
    (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hEx : 3 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  omega

open Classical in
theorem rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_orders_eleven_twelve_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hJSize : J.card = 11 ∨ J.card = 12)
    (hJHigh11 : J.card = 11 → (J ∩ H).card ≤ 7)
    (hJHigh12 : J.card = 12 → (J ∩ H).card ≤ 9)
    (hvNotJ : v ∉ J)
    (hRetained11 : J.card = 11 → 4 ≤ bareContacts G (J \ H) v)
    (hRetained12 : J.card = 12 → 3 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let S := J ∩ H
  have hGeom := rank_twelve_no_eight_noA_full_width_ten_high_selected_geometry
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hEnv := rank_twelve_no_eight_noA_full_width_ten_high_grade_envelope
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hKCard : K.card = 2 := by simpa [X, K] using hGeom.1
  have hZCard : Z.card = 4 := by simpa [X, Z] using hGeom.2.1
  have hHighSumKeep : p ∈ S →
      (∑ x ∈ S, bareDegree G x) ≤ 10 + 7 * (S.card - 1) := by
    intro hpS
    have hRestGrade : ∀ x ∈ S \ {p}, bareDegree G x ≤ 7 := by
      intro x hx
      have hxS := (mem_sdiff.mp hx).1
      have hxNe : x ≠ p := by simpa using (mem_sdiff.mp hx).2
      rcases hEnv x (mem_inter.mp hxS).2 with hxP | hxZ | hx7
      · exact (hxNe hxP).elim
      · have hpx : Bare G p x := hGeom.2.2 x (mem_union.mpr (Or.inr hxZ.1))
        have hpJ : p ∈ J := (mem_inter.mp hpS).1
        have hxJ : x ∈ J := (mem_inter.mp hxS).1
        exact False.elim (hJInd hpJ hxJ hpx.1.ne hpx.1)
      · exact hx7
    have hRestSum : (∑ x ∈ S \ {p}, bareDegree G x) ≤ 7 * (S \ {p}).card := by
      calc
        _ ≤ ∑ x ∈ S \ {p}, (7 : ℕ) := by
          apply sum_le_sum
          intro x hx
          exact hRestGrade x hx
        _ = 7 * (S \ {p}).card := by simp [Nat.mul_comm]
    have hSplit := sum_sdiff (f := bareDegree G)
      (show ({p} : Finset (Fin 67)) ⊆ S from by simp [hpS])
    have hSum : (∑ x ∈ S \ {p}, bareDegree G x) + bareDegree G p =
        ∑ x ∈ S, bareDegree G x := by simpa using hSplit
    have hCard0 := card_sdiff_add_card_inter S ({p} : Finset (Fin 67))
    change (S \ {p}).card + (S ∩ {p}).card = S.card at hCard0
    have hInter : (S ∩ {p}).card = 1 := by simp [hpS]
    rw [hInter] at hCard0
    have hGoal : (∑ x ∈ S, bareDegree G x) ≤ 10 + 7 * (S.card - 1) := by
      rw [← hSum, hp10]
      have hRest : (∑ x ∈ S \ {p}, bareDegree G x) ≤ 7 * (S.card - 1) := by
        have := hRestSum
        omega
      omega
    exact hGoal
  have hHighSumDrop : p ∉ S →
      (∑ x ∈ S, bareDegree G x) ≤ 7 * S.card + 4 := by
    intro hpS
    let T := S ∩ Z
    have hTsub : T ⊆ S := inter_subset_left
    have hTcard : T.card ≤ 4 := by
      calc
        T.card ≤ Z.card := card_le_card inter_subset_right
        _ = 4 := hZCard
    have hTgrade : ∀ x ∈ T, bareDegree G x = 8 := by
      intro x hx
      exact (mem_filter.mp (mem_inter.mp hx).2).2.1
    have hRestGrade : ∀ x ∈ S \ T, bareDegree G x ≤ 7 := by
      intro x hx
      have hxS := (mem_sdiff.mp hx).1
      have hxH := (mem_inter.mp hxS).2
      rcases hEnv x hxH with hxP | hxZ | hx7
      · exact False.elim (hpS (hxP ▸ hxS))
      · have hxNotZ : x ∉ Z := by
          intro hxZ'
          exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hxS, hxZ'⟩)
        have : x ∈ Z := hxZ.1
        exact False.elim (hxNotZ this)
      · exact hx7
    have hTsum : (∑ x ∈ T, bareDegree G x) = 8 * T.card := by
      calc
        _ = ∑ x ∈ T, (8 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          exact hTgrade x hx
        _ = 8 * T.card := by simp [Nat.mul_comm]
    have hRestSum : (∑ x ∈ S \ T, bareDegree G x) ≤ 7 * (S \ T).card := by
      calc
        _ ≤ ∑ x ∈ S \ T, (7 : ℕ) := by
          apply sum_le_sum
          intro x hx
          exact hRestGrade x hx
        _ = 7 * (S \ T).card := by simp [Nat.mul_comm]
    have hSplit := sum_sdiff (f := bareDegree G) hTsub
    have hCard := card_sdiff_add_card_eq_card hTsub
    rw [← hSplit, hTsum]
    omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hRawUpper11 : J.card = 11 → (∑ x ∈ J, bareDegree G x) ≤ 73 := by
    intro h11
    have hs : S.card ≤ 7 := hJHigh11 h11
    have hCard : (J \ H).card + S.card = 11 := by
      have h := card_sdiff_add_card_inter J H
      rw [h11] at h
      simpa [S] using h
    have hLow : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (11 - S.card) := by omega
    have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    by_cases hpS : p ∈ S
    · have hHi := hHighSumKeep hpS
      rw [← hSplit]
      have hNum : 5 * (11 - S.card) + 10 + 7 * (S.card - 1) ≤ 73 := by
        have hmin : 1 ≤ S.card := by
          have : 0 < S.card := card_pos.mpr ⟨p, hpS⟩
          omega
        have hsval : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨
            S.card = 5 ∨ S.card = 6 ∨ S.card = 7 := by omega
        rcases hsval with hsval | hsval | hsval | hsval | hsval | hsval | hsval
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
      omega
    · have hHi := hHighSumDrop hpS
      rw [← hSplit]
      have hNum : 5 * (11 - S.card) + 7 * S.card + 4 ≤ 73 := by omega
      omega
  have hRawUpper12 : J.card = 12 → (∑ x ∈ J, bareDegree G x) ≤ 82 := by
    intro h12
    have hs : S.card ≤ 9 := hJHigh12 h12
    have hCard : (J \ H).card + S.card = 12 := by
      have h := card_sdiff_add_card_inter J H
      rw [h12] at h
      simpa [S] using h
    have hLow : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (12 - S.card) := by omega
    have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    by_cases hpS : p ∈ S
    · have hHi := hHighSumKeep hpS
      rw [← hSplit]
      have hNum : 5 * (12 - S.card) + 10 + 7 * (S.card - 1) ≤ 82 := by
        have hmin : 1 ≤ S.card := by
          have : 0 < S.card := card_pos.mpr ⟨p, hpS⟩
          omega
        have hsval : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 ∨
            S.card = 6 ∨ S.card = 7 ∨ S.card = 8 ∨ S.card = 9 := by omega
        rcases hsval with hsval | hsval | hsval | hsval | hsval | hsval | hsval | hsval | hsval
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
        · rw [hsval]; norm_num
      omega
    · have hHi := hHighSumDrop hpS
      rw [← hSplit]
      have hNum : 5 * (12 - S.card) + 7 * S.card + 4 ≤ 82 := by omega
      omega
  rcases hJSize with h11 | h12
  · have hMarked : 4 ≤ bareContacts G J v := by
      have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
      change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
      omega
    have hFloor : 74 ≤ effective G J :=
      effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJInd hLocal h11
    change 74 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
    have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
    change (∑ x ∈ J, bareDegree G x) =
      (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
    have hEx : 2 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
      have hOne := single_le_sum (s := univ \ J)
        (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
        (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
      omega
    omega
  · have hMarked : 3 ≤ bareContacts G J v := by
      have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
      change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v = bareContacts G J v at hPart
      omega
    have hFloor : 84 ≤ effective G J :=
      effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJInd hLocal h12
    change 84 ≤ ∑ x ∈ univ \ J, min (bareContacts G J x) 2 at hFloor
    have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
    change (∑ x ∈ J, bareDegree G x) =
      (∑ x ∈ univ \ J, min (bareContacts G J x) 2) +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
    have hEx : 1 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
      have hOne := single_le_sum (s := univ \ J)
        (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
        (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
      omega
    omega

open Classical in
theorem rank_twelve_no_eight_noA_full_width_ten_high_V_successor_has_order_at_least_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    ∃ v ∈ (I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7),
      ∃ J : Finset (Fin 67), ∃ m : ℕ,
        2 ≤ m ∧ G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        EnlargementChain (ManyHigh.bareRow G v) J m ∧ J.card = 8 + m := by
  obtain ⟨v, hvZ, J, m, hpv, hv8, hv7, hJInd, hLocal, hChain, hJCard,
      hm4, hJHigh, hmPos, hRetained, hvNotJ⟩ :=
    rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_successor
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hNotOne : m ≠ 1 := by
    intro hm
    subst m
    have hRetained6 : 6 ≤ bareContacts G (J \ H) v := by omega
    exact rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_order_nine_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hvZ hpv hJInd hLocal
      (by simpa using hJCard) (by simpa using hJHigh) hvNotJ hRetained6
  have hm2 : 2 ≤ m := by omega
  exact ⟨v, by simpa using hvZ, J, m, hm2, hJInd, hLocal, hChain, hJCard⟩

open Classical in
theorem rank_twelve_no_eight_noA_full_width_ten_high_V_successor_has_order_at_least_eleven
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    ∃ v ∈ (I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7),
      ∃ J : Finset (Fin 67), ∃ m : ℕ,
        3 ≤ m ∧ G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        EnlargementChain (ManyHigh.bareRow G v) J m ∧ J.card = 8 + m := by
  obtain ⟨v, hvZ, J, m, hpv, hv8, hv7, hJInd, hLocal, hChain, hJCard,
      hm4, hJHigh, hmPos, hRetained, hvNotJ⟩ :=
    rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_successor
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hNotOne : m ≠ 1 := by
    intro hm
    subst m
    have hRetained6 : 6 ≤ bareContacts G (J \ H) v := by omega
    exact rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_order_nine_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hvZ hpv hJInd hLocal
      (by simpa using hJCard) (by simpa using hJHigh) hvNotJ hRetained6
  have hNotTwo : m ≠ 2 := by
    intro hm
    subst m
    have hRetained5 : 5 ≤ bareContacts G (J \ H) v := by simpa using hRetained
    exact rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_order_ten_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hvZ hpv hJInd hLocal
      (by simpa using hJCard) (by simpa using hJHigh) hvNotJ hRetained5
  have hm3 : 3 ≤ m := by omega
  exact ⟨v, by simpa using hvZ, J, m, hm3, hJInd, hLocal, hChain, hJCard⟩

open Classical in
theorem rank_twelve_no_eight_noA_full_width_ten_high_V_successor_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) : False := by
  obtain ⟨v, hvZ, J, m, hpv, hv8, hv7, hJInd, hLocal, hChain, hJCard,
      hm4, hJHigh, hmPos, hRetained, hvNotJ⟩ :=
    rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_successor
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10
  have hmNe1 : m ≠ 1 := by
    intro hm
    subst m
    have hRetained6 : 6 ≤ bareContacts G (J \ H) v := by omega
    exact rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_order_nine_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hvZ hpv hJInd hLocal
      (by simpa using hJCard) (by simpa using hJHigh) hvNotJ hRetained6
  have hmNe2 : m ≠ 2 := by
    intro hm
    subst m
    have hRetained5 : 5 ≤ bareContacts G (J \ H) v := by simpa using hRetained
    exact rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_order_ten_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hvZ hpv hJInd hLocal
      (by simpa using hJCard) (by simpa using hJHigh) hvNotJ hRetained5
  have hmCases : m = 3 ∨ m = 4 := by omega
  rcases hmCases with hm | hm
  · subst m
    have hRetained4 : 4 ≤ bareContacts G (J \ H) v := by simpa using hRetained
    exact rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_orders_eleven_twelve_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hJInd hLocal
      (Or.inl (by simpa using hJCard))
      (by intro _; omega) (by intro _; omega)
      hvNotJ (by intro _; omega) (by intro _; omega)
  · subst m
    have hRetained3 : 3 ≤ bareContacts G (J \ H) v := by simpa using hRetained
    exact rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_orders_eleven_twelve_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hJInd hLocal
      (Or.inr (by simpa using hJCard))
      (by intro _; omega) (by intro _; omega)
      hvNotJ (by intro _; omega) (by intro _; omega)
open Classical in
theorem rank_twelve_no_eight_noA_z_le_four_full_width_excludes_grade_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hWidth : (I ∩ H).card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 4) :
    ∀ p ∈ H, bareDegree G p ≠ 10 := by
  intro p hpH hp10
  exact rank_twelve_no_eight_noA_full_width_ten_high_V_successor_impossible
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10

end Erdos151.Order67

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_large_z_adjacent_grade_tens_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_large_z_excludes_grade_ten_P
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_large_z_grade_ten_crossing_lower_bound
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_large_z_grade_ten_selected_crossing_profile
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_full_width_ten_high_selected_geometry
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_nine_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_V_successor_cannot_retain_p_at_order_nine
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_local_ten_raw_cap_65_with_marked_six_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_ten_raw_cap
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_retained_p_local_ten_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_V_successor_cannot_retain_p_at_order_ten
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_successor
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_order_nine_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_full_width_ten_high_V_leaf_order_ten_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_full_width_ten_high_V_successor_has_order_at_least_ten
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_full_width_ten_high_V_successor_has_order_at_least_eleven
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_full_width_ten_high_V_successor_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_le_four_full_width_excludes_grade_ten
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_large_z_grade_ten_width_ten_eleven_spokes_bounds
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_ten_eleven_crossing_shortage_budget
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_ten_eleven_saturated_hub_impossible

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_nine_impossible

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_ten_impossible

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_dropped_p_local_eleven_impossible
