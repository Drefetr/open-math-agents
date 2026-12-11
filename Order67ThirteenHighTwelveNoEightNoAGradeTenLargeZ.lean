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
