import Order67ThirteenHighTwelveNoEightNoABudget
import Order67ThirteenHighTwelveElevenThreeRetainFourDeficit
import Order67DominatingEightPrivate

/-! The maximum high support bounds crossings from an omitted adjacent grade-ten pair. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent omitted_of_positive_low_contacts)

private theorem rank_twelve_no_eight_noA_bare_symm
    {G : SimpleGraph (Fin 67)} {x y : Fin 67} (h : Bare G x y) : Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzx, hzy⟩
  exact h.2 ⟨z, hzy, hzx⟩

open Classical in
theorem rank_twelve_no_eight_noA_small_z_adjacent_grade_tens_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hq10 : bareDegree G q = 10) (hpq : Bare G p q)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3) :
    False := by
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let Y := H \ X
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hTwenty : 20 ≤ 2 * X.card + Z.card := by
    simpa [X, Z] using hBudget.2.1
  have hz3 : Z.card ≤ 3 := by simpa [X, Z] using hz
  have ht9 : 9 ≤ X.card := by omega
  have hSelectedGrade := hBudget.2.2 ht9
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
  have hKSub : K ⊆ X := filter_subset _ _
  have hKCard : K.card ≤ 2 := by
    have hKSum : (∑ v ∈ K, (7 - spokes G H v)) ≤
        ∑ v ∈ X, (7 - spokes G H v) := by
      have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hKSub
      omega
    calc
      K.card = ∑ v ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        have hvlt := (mem_filter.mp hv).2
        have hle := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
        omega
      _ ≤ ∑ v ∈ X, (7 - spokes G H v) := hKSum
      _ ≤ 2 := hDef
  have hX7NoEdge (x : Fin 67) (hx : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hx).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hx, hlt⟩)
      have hs := hSp x (mem_inter.mp hx).2
      omega
    have hgrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hb7 : bareDegree G x ≤ 7 := by
      by_contra! hb
      have hb8 : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hb8 with hb8 | hb9 | hb10
      · exact hxZ (mem_filter.mpr ⟨hx, hb8, hsp7⟩)
      · exact hNoA x hxH hb9 hsp7
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five
          ctx hH hAlpha hSp hxH hb10
        omega
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    have hZero : bareContacts G H x = 0 := by omega
    exact hZero
  let Np := H.filter (Bare G p)
  let Nq := H.filter (Bare G q)
  have hNDisj : Disjoint Np Nq := by
    apply Finset.disjoint_left.mpr
    intro w hwp hwq
    exact hpq.2 ⟨w, (rank_twelve_no_eight_noA_bare_symm (mem_filter.mp hwp).2).1,
      (rank_twelve_no_eight_noA_bare_symm (mem_filter.mp hwq).2).1⟩
  have hNSub : Np ∪ Nq ⊆ Y ∪ (K ∪ Z) := by
    intro w hw
    rcases mem_union.mp hw with hwp | hwq
    · have hwH := (mem_filter.mp hwp).1
      by_cases hwX : w ∈ X
      · by_cases hwK : w ∈ K
        · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl hwK)))
        · by_cases hwZ : w ∈ Z
          · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr hwZ)))
          · have hz0 := hX7NoEdge w hwX hwK hwZ
            have hwRow : p ∈ H.filter (Bare G w) :=
              mem_filter.mpr ⟨hpH, rank_twelve_no_eight_noA_bare_symm (mem_filter.mp hwp).2⟩
            have hpPos : 0 < bareContacts G H w := by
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
          · have hz0 := hX7NoEdge w hwX hwK hwZ
            have hwRow : q ∈ H.filter (Bare G w) :=
              mem_filter.mpr ⟨hqH, rank_twelve_no_eight_noA_bare_symm (mem_filter.mp hwq).2⟩
            have hqPos : 0 < bareContacts G H w := by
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
        have hKZ := card_union_le K Z
        omega
      _ = 13 - X.card + K.card + Z.card := by rw [hYCard]
  have hRows : Np.card + Nq.card = (Np ∪ Nq).card :=
    (card_union_of_disjoint hNDisj).symm
  have hPRow (x : Fin 67) : (H.filter (Bare G x)).card = bareContacts G H x := rfl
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
    simp [Np, Nq, hPRow]
  have hBound : bareContacts G H p + bareContacts G H q ≤ 13 - X.card + K.card + Z.card := by
    calc
      _ = Np.card + Nq.card := hRowsEq.symm
      _ = (Np ∪ Nq).card := hRows
      _ ≤ 13 - X.card + K.card + Z.card := hCardCap
  omega

#print axioms rank_twelve_no_eight_noA_small_z_adjacent_grade_tens_impossible

open Classical in
theorem rank_twelve_no_eight_noA_small_z_excludes_grade_ten_with_mate
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3)
    (hMate : ∀ p ∈ H, bareDegree G p = 10 →
      ∃ q ∈ H, bareDegree G q = 10 ∧ Bare G p q) :
    ∀ p ∈ H, bareDegree G p ≠ 10 := by
  intro p hpH hp10
  obtain ⟨q, hqH, hq10, hpq⟩ := hMate p hpH hp10
  exact rank_twelve_no_eight_noA_small_z_adjacent_grade_tens_impossible
    ctx hH hAlpha hSp hNoA hI hI12 hpH hp10 hqH hq10 hpq hz

#print axioms rank_twelve_no_eight_noA_small_z_excludes_grade_ten_with_mate

/-! The full-width endpoint is sharp: a grade-ten hub needs all eligible
selected high vertices and must be a (10,5) hub. -/
open Classical in
theorem rank_twelve_no_eight_noA_full_width_grade_ten_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 12) :
    let X := I ∩ H
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    let K := X.filter (fun v => spokes G H v < 7)
    spokes G H p = 5 ∧ Z.card = 3 ∧ K.card = 2 := by
  intro X Z K
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hTwenty : 20 ≤ 2 * X.card + Z.card := by simpa [X, Z] using hBudget.2.1
  have hz3 : Z.card ≤ 3 := by simpa [X, Z] using hz
  have hXWidth : X.card = 12 := by simpa [X] using hWidth
  have hSelectedGrade := hBudget.2.2 (by omega)
  have hpNotX : p ∉ X := by
    intro hpX
    have hb := hSelectedGrade p hpX
    omega
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hKSub : K ⊆ X := filter_subset _ _
  have hKCard : K.card ≤ 2 := by
    have hKSum : (∑ v ∈ K, (7 - spokes G H v)) ≤
        ∑ v ∈ X, (7 - spokes G H v) := by
      have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hKSub
      omega
    calc
      K.card = ∑ v ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        have hvlt := (mem_filter.mp hv).2
        have hs := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
        omega
      _ ≤ ∑ v ∈ X, (7 - spokes G H v) := hKSum
      _ ≤ 2 := hDef
  have hX7NoEdge (x : Fin 67) (hx : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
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
      have hb8 : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hb8 with hb8 | hb9 | hb10
      · exact hxZ (mem_filter.mpr ⟨hx, hb8, hsp7⟩)
      · exact hNoA x hxH hb9 hsp7
      · have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five
          ctx hH hAlpha hSp hxH hb10
        omega
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
    rw [hEq] at hCut
    omega
  let Y := H \ X
  have hYCard : Y.card = 1 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hXWidth] at h
    norm_num at h
    simpa [Y] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hYEq : Y = {p} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr hpY) (by simpa [hYCard])).symm
  let N := H.filter (Bare G p)
  have hNSub : N ⊆ K ∪ Z := by
    intro w hw
    have hwH := (mem_filter.mp hw).1
    have hwNotP : w ≠ p := by
      intro hwp
      subst w
      exact G.irrefl (mem_filter.mp hw).2.1
    have hwX : w ∈ X := by
      by_contra hwX
      have hwY : w ∈ Y := mem_sdiff.mpr ⟨hwH, hwX⟩
      rw [hYEq] at hwY
      exact hwNotP (mem_singleton.mp hwY)
    by_cases hwK : w ∈ K
    · exact mem_union.mpr (Or.inl hwK)
    · by_cases hwZ : w ∈ Z
      · exact mem_union.mpr (Or.inr hwZ)
      · have hZero := hX7NoEdge w hwX hwK hwZ
        have hpRow : p ∈ H.filter (Bare G w) :=
          mem_filter.mpr ⟨hpH, rank_twelve_no_eight_noA_bare_symm (mem_filter.mp hw).2⟩
        have hpPos : 0 < bareContacts G H w := by
          change 0 < (H.filter (Bare G w)).card
          exact card_pos.mpr ⟨p, hpRow⟩
        omega
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hk := (mem_filter.mp hxK).2
    have hzsp := (mem_filter.mp hxZ).2.2
    omega
  have hNUpper : N.card ≤ K.card + Z.card := by
    calc
      _ ≤ (K ∪ Z).card := card_le_card hNSub
      _ = K.card + Z.card := card_union_of_disjoint hKZDisj
  have hNLower : 5 ≤ N.card := by
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hpH hp10
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    change 5 ≤ bareContacts G H p
    omega
  have hKZUpper : K.card + Z.card ≤ 5 := by omega
  have hKZEq : K.card + Z.card = 5 := by omega
  have hNCard : N.card = 5 := by omega
  have hNZ : N = K ∪ Z := eq_of_subset_of_card_le hNSub (by
    rw [card_union_of_disjoint hKZDisj]
    omega)
  have hRow := (bare_row_cut (G := G) (H := H) p).1
  have hRowEq := (bare_row_cut (G := G) (H := H) p).2
  rw [hRowEq] at hRow
  have hNCard' : bareContacts G H p = 5 := by
    have hPRow : N.card = bareContacts G H p := rfl
    omega
  refine ⟨?_, ?_, ?_⟩
  · omega
  · have : Z.card ≤ 3 := hz3
    omega
  · omega

#print axioms rank_twelve_no_eight_noA_full_width_grade_ten_profile

open Classical in
theorem rank_twelve_no_eight_noA_full_width_excludes_grade_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3)
    (hPmate : ∀ p ∈ H, bareDegree G p = 10 → spokes G H p = 5 →
      ∃ q ∈ H, bareDegree G q = 10 ∧ Bare G p q)
    (hWidth : (I ∩ H).card = 12) : ∀ p ∈ H, bareDegree G p ≠ 10 := by
  intro p hpH hp10
  have hProfile := rank_twelve_no_eight_noA_full_width_grade_ten_profile
    ctx hH hAlpha hSp hNoA hI hI12 hpH hp10 hz hWidth
  obtain ⟨hp5, _, _⟩ := hProfile
  obtain ⟨q, hqH, hq10, hpq⟩ := hPmate p hpH hp10 hp5
  exact rank_twelve_no_eight_noA_small_z_adjacent_grade_tens_impossible
    ctx hH hAlpha hSp hNoA hI hI12 hpH hp10 hqH hq10 hpq hz

#print axioms rank_twelve_no_eight_noA_full_width_excludes_grade_ten

open Classical in
theorem rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp5 : spokes G H p = 5) :
    ∃ q ∈ H, bareDegree G q = 10 ∧ Bare G p q := by
  let C := ManyHigh.bareRow G p
  let S := C ∩ H
  have hCInd : G.IsIndepSet C := bare_row_independent p
  have hCCard : C.card = 10 := (bare_row_card p).trans hp10
  have hpC : p ∉ C := by
    intro hpC
    exact G.irrefl (mem_filter.mp hpC).2.1
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  change S.card + spokes G H p = bareDegree G p at hCut
  have hSCard : S.card = 5 := by omega
  have hLowCard : (C \ H).card = 5 := by
    have h := card_sdiff_add_card_inter C H
    change (C \ H).card + S.card = C.card at h
    omega
  have hLocalC : OrdinaryLocal G C := by
    by_contra hCNot
    obtain ⟨J, hJInd, hStep⟩ := exists_ordinary_enlargement_step hCInd hCNot
    have hJ11 : J.card = 11 := by rw [hStep.size, hCCard]
    have hLostC : (C \ J).card ≤ 1 := hStep.lost
    have hLowLost : ((C \ H) \ J).card ≤ 1 := by
      exact (card_le_card (show (C \ H) \ J ⊆ C \ J from by
        intro x hx
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩)).trans hLostC
    have hLowRet : 4 ≤ bareContacts G (J \ H) p := by
      have hLowPart : ((C \ H) \ J).card + ((C \ H) ∩ J).card = (C \ H).card := by
        have h := card_sdiff_add_card_inter (C \ H) J
        omega
      have hSub : (C \ H) ∩ J ⊆ J \ H := by
        intro x hx
        exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩
      have hFiltered := filter_subset_filter (Bare G p) hSub
      have hAll : (((C \ H) ∩ J).filter (Bare G p)) = (C \ H) ∩ J := by
        apply filter_eq_self.mpr
        intro x hx
        exact (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).2
      have hContacts := card_le_card hFiltered
      rw [hAll] at hContacts
      change ((C \ H) ∩ J).card ≤ bareContacts G (J \ H) p at hContacts
      omega
    have hRetainedC : 9 ≤ bareContacts G J p := by
      have hCPartition : (C \ J).card + (C ∩ J).card = C.card := by
        have h := card_sdiff_add_card_inter C J
        omega
      have hSub : C ∩ J ⊆ J := by
        intro x hx
        exact (mem_inter.mp hx).2
      have hFiltered := filter_subset_filter (Bare G p) hSub
      have hAll : (C ∩ J).filter (Bare G p) = C ∩ J := by
        apply filter_eq_self.mpr
        intro x hx
        exact (mem_filter.mp (mem_inter.mp hx).1).2
      have hContacts := card_le_card hFiltered
      rw [hAll] at hContacts
      change (C ∩ J).card ≤ bareContacts G J p at hContacts
      omega
    have hLocalJ : OrdinaryLocal G J :=
      retained_contacts_local_of_successor_cap hpH hJInd (k := 2) (by omega)
        (fun K hK hK12 hpK => thirteen_high_twelve_retained_contacts_le_two
          ctx hH hAlpha hSp hK (by omega) hpK)
    have hpJ : p ∉ J :=
      TwelveHighUpper.omitted_of_positive_low_contacts (H := H) hJInd (by omega)
    have hDef := rank_twelve_eleven_retaining_four_deficit_le_three
      ctx hH hAlpha hSp hpH hJInd hJ11 hLowRet
    let X := J ∩ H
    have hWidth : X.card ≤ 7 := by
      have hNew : (J \ C).card ≤ 2 := by
        have hJPart : (J \ C).card + (J ∩ C).card = J.card := by
          have h := card_sdiff_add_card_inter J C
          omega
        have hCPart : (C \ J).card + (J ∩ C).card = C.card := by
          have h := card_sdiff_add_card_inter C J
          simpa [inter_comm] using h
        omega
      have hSub : X ⊆ S ∪ (J \ C) := by
        intro x hx
        by_cases hxC : x ∈ C
        · exact mem_union_left _ (mem_inter.mpr ⟨hxC, (mem_inter.mp hx).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).1, hxC⟩)
      calc
        X.card ≤ (S ∪ (J \ C)).card := card_le_card hSub
        _ ≤ S.card + (J \ C).card := card_union_le _ _
        _ ≤ 7 := by omega
    have hGradeEnvelope : ∀ x ∈ X, bareDegree G x ≤ 8 + (7 - spokes G H x) := by
      intro x hx
      have hxH := (mem_inter.mp hx).2
      have hxCap := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
      have hs := hSp x hxH
      by_cases hs7 : spokes G H x = 7
      · have hb9 : bareDegree G x ≠ 9 := fun he => hNoA x hxH he hs7
        have hb10 : bareDegree G x ≠ 10 := by
          intro he
          have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five
            ctx hH hAlpha hSp hxH he
          omega
        omega
      · by_cases hs6 : spokes G H x = 6
        · have hb10 : bareDegree G x ≠ 10 := by
            intro he
            have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five
              ctx hH hAlpha hSp hxH he
            omega
          omega
        · omega
    have hHighBound : (∑ x ∈ X, bareDegree G x) ≤ 8 * X.card + 3 := by
      have hSum := sum_le_sum (s := X) hGradeEnvelope
      rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
      have hDef' : (∑ x ∈ X, (7 - spokes G H x)) ≤ 3 := by
        simpa [X] using hDef
      omega
    have hLowBound : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
      have hSum := sum_le_sum (s := J \ H)
        (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
      simpa [Nat.mul_comm] using hSum
    have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 79 := by
      have hSplit := sum_sdiff (f := bareDegree G) (show X ⊆ J from inter_subset_left)
      change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ X, bareDegree G x) = _ at hSplit
      rw [sdiff_inter_self_left] at hSplit
      have hCard : (J \ H).card + X.card = J.card := card_sdiff_add_card_inter J H
      omega
    have hFloor : 74 ≤ effective G J :=
      effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJInd hLocalJ hJ11
    have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
    change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
    have hEx : 7 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
      have hOne := single_le_sum (s := univ \ J)
        (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
        (mem_sdiff.mpr ⟨mem_univ _, hpJ⟩)
      omega
    omega
  have hFloor : 63 ≤ effective G C :=
    effective_floor_at_local_ten ctx.fourFree ctx.no14 hCInd hLocalC hCCard
  have hCenter : bareContacts G C p = 10 := by
    change (C.filter (Bare G p)).card = 10
    have hEq : C.filter (Bare G p) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [hEq, hCCard]
  have hRaw := bareDegree_sum_eq_effective_add_excess hCInd
  change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
  have hEx : 8 ≤ ∑ x ∈ univ \ C, (bareContacts G C x - 2) := by
    have hOne := single_le_sum (s := univ \ C)
      (f := fun x => bareContacts G C x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hpC⟩)
    omega
  have hRawLower : 71 ≤ ∑ x ∈ C, bareDegree G x := by omega
  have hMate : ∃ q ∈ H, bareDegree G q = 10 ∧ Bare G p q := by
    by_contra hn
    have hNoMate' : ∀ q ∈ S, bareDegree G q ≤ 9 := by
      intro q hq
      by_contra! hLarge
      have hqH := (mem_inter.mp hq).2
      have hqCap := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hqH
      have hq10 : bareDegree G q = 10 := by omega
      have hqBare := (mem_filter.mp (mem_inter.mp hq).1).2
      exact hn ⟨q, hqH, hq10, hqBare⟩
    have hRawUpper' : (∑ x ∈ C, bareDegree G x) ≤ 70 := by
      have hLow := sum_le_sum (s := C \ H)
        (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
      rw [sum_const, smul_eq_mul] at hLow
      have hHigh := sum_le_sum (s := S) hNoMate'
      rw [sum_const, smul_eq_mul] at hHigh
      have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ C from inter_subset_left)
      change (∑ x ∈ C \ (C ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
      rw [sdiff_inter_self_left] at hSplit
      have hCounts : (C \ H).card = 5 := hLowCard
      have hWidths : S.card = 5 := hSCard
      omega
    omega
  exact hMate

#print axioms rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate

open Classical in
theorem rank_twelve_no_eight_noA_full_width_small_z_excludes_grade_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 12) : ∀ p ∈ H, bareDegree G p ≠ 10 := by
  apply rank_twelve_no_eight_noA_full_width_excludes_grade_ten
    ctx hH hAlpha hSp hNoA hI hI12 hz
  · intro p hpH hp10 hp5
    exact rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
      ctx hH hAlpha hSp hNoA hpH hp10 hp5
  · exact hWidth

#print axioms rank_twelve_no_eight_noA_full_width_small_z_excludes_grade_ten

private theorem rank_twelve_no_eight_noA_selected_regular_seven_has_no_high_contacts
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hWidth : 9 ≤ (I ∩ H).card)
    (hx : x ∈ I ∩ H)
    (hxK : x ∉ (I ∩ H).filter (fun v => spokes G H v < 7))
    (hxZ : x ∉ (I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)) :
    bareContacts G H x = 0 := by
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  let X := I ∩ H
  have hSelectedGrade := hBudget.2.2 (by simpa [X] using hWidth)
  have hxH := (mem_inter.mp hx).2
  have hsp7 : spokes G H x = 7 := by
    have hnlt : ¬ spokes G H x < 7 := by
      intro hlt
      exact hxK (mem_filter.mpr ⟨hx, hlt⟩)
    have hs := hSp x hxH
    omega
  have hbCap := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
  have hb7 : bareDegree G x ≤ 7 := by
    by_contra! hb
    rcases (show bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 by omega) with h8 | h9 | h10
    · exact hxZ (mem_filter.mpr ⟨hx, h8, hsp7⟩)
    · exact hNoA x hxH h9 hsp7
    · have hc := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hxH h10
      omega
  obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) x
  rw [hEq] at hCut
  omega

open Classical in
theorem rank_twelve_no_eight_noA_width_eleven_small_z_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 11)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) : False := by
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let E := K ∪ Z
  let Y := H \ X
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 := by
    simpa [X] using rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hz3 : Z.card ≤ 3 := by simpa [X, Z] using hz
  have hKSub : K ⊆ X := filter_subset _ _
  have hKCard : K.card ≤ 2 := by
    have hSum : (∑ v ∈ K, (7 - spokes G H v)) ≤ ∑ v ∈ X, (7 - spokes G H v) := by
      have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hKSub
      omega
    calc
      K.card = ∑ v ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        have hs := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
        have hlt := (mem_filter.mp hv).2
        omega
      _ ≤ ∑ v ∈ X, (7 - spokes G H v) := hSum
      _ ≤ 2 := hDef
  have hECard : E.card ≤ 5 := by
    have hKZDisj : Disjoint K Z := by
      apply Finset.disjoint_left.mpr
      intro x hxK hxZ
      have hlt := (mem_filter.mp hxK).2
      have hEq := (mem_filter.mp hxZ).2.2
      omega
    change (K ∪ Z).card ≤ 5
    rw [card_union_of_disjoint hKZDisj]
    omega
  have hXWidth : 9 ≤ X.card := by simp [X, hWidth]
  have hSelectedGrade := hBudget.2.2 hXWidth
  have hpNotX : p ∉ X := by
    intro hpX
    have hpSelected := hSelectedGrade p hpX
    omega
  have hYCard : Y.card = 2 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hpNoP : spokes G H p ≠ 5 := by
    intro hp5
    obtain ⟨q, hqH, hq10, hpq⟩ :=
      rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
        ctx hH hAlpha hSp hNoA hpH hp10 hp5
    exact rank_twelve_no_eight_noA_small_z_adjacent_grade_tens_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hpH hp10 hqH hq10 hpq hz
  have hpSp : spokes G H p ≤ 4 := by
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hpH hp10
    omega
  have hNpLower : 6 ≤ bareContacts G H p := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    omega
  have hYEq : ∃ q, q ≠ p ∧ Y = {p, q} := by
    have hErase : (Y.erase p).card = 1 := by rw [card_erase_of_mem hpY, hYCard]
    obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (Y.erase p).card)
    have hqY := mem_of_mem_erase hq
    have hqp : q ≠ p := ne_of_mem_erase hq
    have hSub : Y ⊆ {p, q} := by
      intro x hx
      by_cases hxp : x = p
      · simp [hxp]
      · have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨hxp, hx⟩
        have hxq : x = q := by
          have he := (card_le_one.mp (by simpa [hErase] using hErase)) x hxErase q hq
          simpa using he
        simp [hxq]
    have hPairCard : ({p, q} : Finset (Fin 67)).card ≤ Y.card := by
      rw [card_pair (Ne.symm hqp), hYCard]
    have hEq : Y = {p, q} := eq_of_subset_of_card_le hSub hPairCard
    exact ⟨q, hqp, hEq⟩
  obtain ⟨q, hqp, hYPair⟩ := hYEq
  have hqY : q ∈ Y := by rw [hYPair]; simp [hqp]
  have hqH : q ∈ H := (mem_sdiff.mp hqY).1
  have hqNotX : q ∉ X := (mem_sdiff.mp hqY).2
  let N := H.filter (Bare G p)
  have hNLower : 6 ≤ N.card := by
    have hEq : N.card = bareContacts G H p := rfl
    omega
  have hNSub : N ⊆ E ∪ {q} := by
    intro w hw
    have hwH := (mem_filter.mp hw).1
    have hpw := (mem_filter.mp hw).2
    have hwNotP : w ≠ p := by
      intro hwp
      subst w
      exact G.irrefl hpw.1
    by_cases hwX : w ∈ X
    · by_cases hwK : w ∈ K
      · exact mem_union_left _ (mem_union_left _ hwK)
      · by_cases hwZ : w ∈ Z
        · exact mem_union_left _ (mem_union_right _ hwZ)
        · have hZero := rank_twelve_no_eight_noA_selected_regular_seven_has_no_high_contacts
            ctx hH hAlpha hSp hNoA hI hI12 hXWidth hwX hwK hwZ
          have hRow : p ∈ H.filter (Bare G w) :=
            mem_filter.mpr ⟨hpH, rank_twelve_no_eight_noA_bare_symm hpw⟩
          have hPos : 0 < bareContacts G H w := by
            change 0 < (H.filter (Bare G w)).card
            exact card_pos.mpr ⟨p, hRow⟩
          omega
    · have hwY : w ∈ Y := mem_sdiff.mpr ⟨hwH, hwX⟩
      rw [hYPair] at hwY
      rcases mem_insert.mp hwY with rfl | hwq
      · exact (hwNotP rfl).elim
      · exact mem_union_right _ hwq
  have hEsubX : E ⊆ X := union_subset hKSub (filter_subset _ _)
  have hNUpper : N.card ≤ E.card + 1 := by
    calc
      N.card ≤ (E ∪ {q}).card := card_le_card hNSub
      _ = E.card + 1 := card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by
        intro hqE
        have hqX := hEsubX hqE
        exact hqNotX hqX))
  have hEExact : E.card = 5 := by omega
  have hqInN : q ∈ N := by
    by_contra hqN
    have hSub' : N ⊆ E := by
      intro x hx
      have := hNSub hx
      rcases mem_union.mp this with he | he
      · exact he
      · have hxq : x = q := mem_singleton.mp he
        exact False.elim (hqN (hxq ▸ hx))
    have hUpper' : N.card ≤ E.card := card_le_card hSub'
    omega
  have hqBare : Bare G p q := (mem_filter.mp hqInN).2
  have hqXZero : bareContacts G X q = 0 := by
    change (X.filter (Bare G q)).card = 0
    have hNoE : ∀ x ∈ E, ¬ Bare G q x := by
      intro x hx hxq
      have hxP : Bare G p x := by
        have hxN : x ∈ N := by
          have hqNotE : q ∉ E := fun hqE => hqNotX (hEsubX hqE)
          have hEq : N = E ∪ {q} := eq_of_subset_of_card_le hNSub (by
            calc
              (E ∪ {q}).card = E.card + 1 :=
                card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hqNotE)
              _ = 6 := by rw [hEExact]
              _ ≤ N.card := hNLower)
          rw [hEq]
          exact mem_union_left _ hx
        exact (mem_filter.mp hxN).2
      exact hxq.2 ⟨p, hqBare.1, hxP.1⟩
    have hNoX : ∀ x ∈ X, ¬ Bare G q x := by
      intro x hx hxq
      by_cases hxE : x ∈ E
      · exact hNoE x hxE hxq
      · have hxK : x ∉ K := by
          intro h
          exact hxE (mem_union_left _ h)
        have hxZ : x ∉ Z := by
          intro h
          exact hxE (mem_union_right _ h)
        have hZero := rank_twelve_no_eight_noA_selected_regular_seven_has_no_high_contacts
          ctx hH hAlpha hSp hNoA hI hI12 hXWidth hx hxK hxZ
        have hxRow : q ∈ H.filter (Bare G x) :=
          mem_filter.mpr ⟨hqH, rank_twelve_no_eight_noA_bare_symm hxq⟩
        have hPos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨q, hxRow⟩
        omega
    have hEmpty : X.filter (Bare G q) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx hxq
      exact hNoX x hx hxq
    rw [hEmpty]
    simp
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hlt := (mem_filter.mp hxK).2
    have hEq := (mem_filter.mp hxZ).2.2
    omega
  have hKExact : K.card = 2 := by
    have hE' : (K ∪ Z).card = 5 := by simpa [E] using hEExact
    have hSum : K.card + Z.card = 5 := by
      calc
        K.card + Z.card = (K ∪ Z).card := (card_union_of_disjoint hKZDisj).symm
        _ = 5 := hE'
    omega
  have hDeltaEq : (∑ v ∈ X, (7 - spokes G H v)) = 2 := by
    have hLower : 2 ≤ ∑ v ∈ X, (7 - spokes G H v) := by
      calc
        2 = K.card := hKExact.symm
        _ = ∑ v ∈ K, (1 : ℕ) := by simp
        _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
          apply sum_le_sum
          intro v hv
          have hlt := (mem_filter.mp hv).2
          omega
        _ ≤ ∑ v ∈ X, (7 - spokes G H v) := by
          have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hKSub
          omega
    omega
  have hSpokeDefEq : ManyHigh.spokeDeficit G H I = 13 := by
    unfold ManyHigh.spokeDeficit
    change (∑ x ∈ X, (8 - spokes G H x)) = 13
    have hEach (x : Fin 67) (hx : x ∈ X) : 8 - spokes G H x = (7 - spokes G H x) + 1 := by
      have hxH := (mem_inter.mp hx).2
      have hs := hSp x hxH
      omega
    calc
      _ = ∑ x ∈ X, ((7 - spokes G H x) + 1) := by
        apply sum_congr rfl
        exact hEach
      _ = (∑ x ∈ X, (7 - spokes G H x)) + X.card := by simp [sum_add_distrib]
      _ = 13 := by rw [hDeltaEq, hWidth]
  have hpNotI : p ∉ I := by
    intro hpI
    exact hpNotX (mem_inter.mpr ⟨hpI, hpH⟩)
  have hMark := ctx.marked_budget hI (mem_sdiff.mpr ⟨hpH, hpNotI⟩)
  have hQshort : 2 ≤ ManyHigh.markedShortage G H I p := by
    unfold ManyHigh.markedShortage
    have hqNotI : q ∉ I := by
      intro hqI
      exact hqNotX (mem_inter.mpr ⟨hqI, hqH⟩)
    have hqErase : q ∈ (H \ I).erase p := mem_erase.mpr ⟨hqp, mem_sdiff.mpr ⟨hqH, hqNotI⟩⟩
    have hTerm := single_le_sum (s := (H \ I).erase p)
      (f := fun v => 2 - bareContacts G X v) (fun _ _ => Nat.zero_le _) hqErase
    rw [hqXZero] at hTerm
    omega
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  rw [hSpokeDefEq, hWidth] at hMark
  omega

#print axioms rank_twelve_no_eight_noA_width_eleven_small_z_impossible

open Classical in
theorem rank_twelve_no_eight_noA_width_ten_small_z_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) : False := by
  let X := I ∩ H
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let E := K ∪ Z
  let Y := H \ X
  let R := Y.erase p
  let N := H.filter (Bare G p)
  let T := N ∩ X
  let R0 := N ∩ R
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 := by
    simpa [X] using rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hz3 : Z.card ≤ 3 := by simpa [X, Z] using hz
  have hKSub : K ⊆ X := filter_subset _ _
  have hKCard : K.card ≤ 2 := by
    have hSum : (∑ v ∈ K, (7 - spokes G H v)) ≤ ∑ v ∈ X, (7 - spokes G H v) := by
      have hSplit := sum_sdiff (f := fun v => 7 - spokes G H v) hKSub
      omega
    calc
      K.card = ∑ v ∈ K, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        have hs := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
        have hlt := (mem_filter.mp hv).2
        omega
      _ ≤ ∑ v ∈ X, (7 - spokes G H v) := hSum
      _ ≤ 2 := hDef
  have hKZDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hlt := (mem_filter.mp hxK).2
    have hEq := (mem_filter.mp hxZ).2.2
    omega
  have hECard : E.card ≤ 5 := by
    change (K ∪ Z).card ≤ 5
    rw [card_union_of_disjoint hKZDisj]
    omega
  have hXWidth : 9 ≤ X.card := by simp [X, hWidth]
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 hXWidth
  have hpNotX : p ∉ X := by
    intro hpX
    have hpSelected := hSelectedGrade p hpX
    omega
  have hpNoP : spokes G H p ≠ 5 := by
    intro hp5
    obtain ⟨q, hqH, hq10, hpq⟩ :=
      rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
        ctx hH hAlpha hSp hNoA hpH hp10 hp5
    exact rank_twelve_no_eight_noA_small_z_adjacent_grade_tens_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hpH hp10 hqH hq10 hpq hz
  have hpSp : spokes G H p ≤ 4 := by
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hpH hp10
    omega
  have hNpLower : 6 ≤ N.card := by
    have ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    have hRow : N.card = bareContacts G H p := rfl
    omega
  have hYCard : Y.card = 3 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hRCard : R.card = 2 := by rw [card_erase_of_mem hpY, hYCard]
  have hRSub : R ⊆ H \ I := by
    intro y hy
    have hyY := mem_of_mem_erase hy
    have hyH := (mem_sdiff.mp hyY).1
    have hyNotX := (mem_sdiff.mp hyY).2
    have hyNotI : y ∉ I := by
      intro hyI
      exact hyNotX (mem_inter.mpr ⟨hyI, hyH⟩)
    exact mem_sdiff.mpr ⟨hyH, hyNotI⟩
  have hNSub : N ⊆ E ∪ R := by
    intro w hw
    have hwH := (mem_filter.mp hw).1
    have hpw := (mem_filter.mp hw).2
    have hwNotP : w ≠ p := by
      intro hwp
      subst w
      exact G.irrefl hpw.1
    by_cases hwX : w ∈ X
    · by_cases hwK : w ∈ K
      · exact mem_union_left _ (mem_union_left _ hwK)
      · by_cases hwZ : w ∈ Z
        · exact mem_union_left _ (mem_union_right _ hwZ)
        · have hZero := rank_twelve_no_eight_noA_selected_regular_seven_has_no_high_contacts
            ctx hH hAlpha hSp hNoA hI hI12 hXWidth hwX hwK hwZ
          have hRow : p ∈ H.filter (Bare G w) :=
            mem_filter.mpr ⟨hpH, rank_twelve_no_eight_noA_bare_symm hpw⟩
          have hPos : 0 < bareContacts G H w := by
            change 0 < (H.filter (Bare G w)).card
            exact card_pos.mpr ⟨p, hRow⟩
          omega
    · have hwY : w ∈ Y := mem_sdiff.mpr ⟨hwH, hwX⟩
      exact mem_union_right _ (mem_erase.mpr ⟨hwNotP, hwY⟩)
  have hTSub : T ⊆ E := by
    intro x hx
    have hxN := (mem_inter.mp hx).1
    have hxX := (mem_inter.mp hx).2
    rcases mem_union.mp (hNSub hxN) with hxE | hxR
    · exact hxE
    · exact False.elim ((mem_sdiff.mp (mem_of_mem_erase hxR)).2 hxX)
  have hNInto : N ⊆ T ∪ R := by
    intro w hw
    by_cases hwX : w ∈ X
    · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwX⟩)
    · have hwY : w ∈ Y := mem_sdiff.mpr ⟨(mem_filter.mp hw).1, hwX⟩
      exact mem_union_right _ (mem_erase.mpr ⟨(by
        intro hwp
        subst w
        exact G.irrefl (mem_filter.mp hw).2.1), hwY⟩)
  have hR0Lower : 6 - T.card ≤ R0.card := by
    have hTSubN : T ⊆ N := inter_subset_left
    have hNPart : (N \ T).card + T.card = N.card := by
      exact card_sdiff_add_card_eq_card hTSubN
    have hSub : N \ T ⊆ R0 := by
      intro w hw
      have hwN := (mem_sdiff.mp hw).1
      have hwNotT := (mem_sdiff.mp hw).2
      have hwR : w ∈ R := by
        rcases mem_union.mp (hNInto hwN) with hwT | hwR
        · exact False.elim (hwNotT hwT)
        · exact hwR
      exact mem_inter.mpr ⟨hwN, hwR⟩
    have hCard := card_le_card hSub
    omega
  have hR0Upper : R0.card ≤ 2 := (card_le_card (show R0 ⊆ R from inter_subset_right)).trans (by simpa using hRCard.le)
  have hTLower : 4 ≤ T.card := by
    have hNUnion := card_le_card hNInto
    have hUnionCap := card_union_le T R
    omega
  have hTUpper : T.card ≤ 5 := by
    calc
      T.card ≤ E.card := card_le_card hTSub
      _ ≤ 5 := hECard
  have hR0NoShort (y : Fin 67) (hy : y ∈ R0) :
      T.card - 3 ≤ 2 - bareContacts G X y := by
    have hyR := (mem_inter.mp hy).2
    have hyP := (mem_filter.mp (mem_inter.mp hy).1).2
    have hCrossSub : X.filter (Bare G y) ⊆ E \ T := by
      intro x hx
      have hxX := (mem_filter.mp hx).1
      have hxy := (mem_filter.mp hx).2
      have hxE : x ∈ E := by
        by_contra hxNotE
        have hxK : x ∉ K := by intro h; exact hxNotE (mem_union_left _ h)
        have hxZ : x ∉ Z := by intro h; exact hxNotE (mem_union_right _ h)
        have hZero := rank_twelve_no_eight_noA_selected_regular_seven_has_no_high_contacts
          ctx hH hAlpha hSp hNoA hI hI12 hXWidth hxX hxK hxZ
        have hRow : y ∈ H.filter (Bare G x) :=
          mem_filter.mpr ⟨(mem_of_mem_erase hyR |> fun h => (mem_sdiff.mp h).1),
            rank_twelve_no_eight_noA_bare_symm hxy⟩
        have hPos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨y, hRow⟩
        omega
      have hxNotT : x ∉ T := by
        intro hxT
        have hxN := (mem_inter.mp hxT).1
        have hpx := (mem_filter.mp hxN).2
        exact (rank_twelve_no_eight_noA_bare_symm hxy).2 ⟨p, hpx.1, hyP.1⟩
      exact mem_sdiff.mpr ⟨hxE, hxNotT⟩
    have hContact := card_le_card hCrossSub
    change bareContacts G X y ≤ (E \ T).card at hContact
    have hET : (E \ T).card ≤ 5 - T.card := by
      have hTE : T ⊆ E := hTSub
      have hPart := card_sdiff_add_card_eq_card hTE
      omega
    omega
  have hMarkedShort : 2 ≤ ManyHigh.markedShortage G H I p := by
    unfold ManyHigh.markedShortage
    by_cases hT4 : T.card = 4
    · have hR0Card : R0.card = 2 := by omega
      have hEach (y : Fin 67) (hy : y ∈ R0) : 1 ≤ 2 - bareContacts G X y := by
        have h := hR0NoShort y hy
        rw [hT4] at h
        omega
      have hSum := sum_le_sum hEach
      have hLow : 2 ≤ ∑ y ∈ R0, (2 - bareContacts G X y) := by
        have hEq : (∑ y ∈ R0, (1 : ℕ)) = R0.card := by simp
        calc
          2 = R0.card := hR0Card.symm
          _ = ∑ y ∈ R0, (1 : ℕ) := hEq.symm
          _ ≤ ∑ y ∈ R0, (2 - bareContacts G X y) := hSum
      have hR0Dom : R0 ⊆ (H \ I).erase p := by
        intro y hy
        have hyR := (mem_inter.mp hy).2
        exact mem_erase.mpr ⟨ne_of_mem_erase hyR, hRSub hyR⟩
      have h := sum_le_sum_of_subset_of_nonneg (s := R0) (t := (H \ I).erase p)
        (f := fun y => 2 - bareContacts G X y) hR0Dom (by intros; omega)
      calc
        2 ≤ ∑ y ∈ R0, (2 - bareContacts G X y) := hLow
        _ ≤ ∑ y ∈ (H \ I).erase p, (2 - bareContacts G X y) := h
    · have hT5 : T.card = 5 := by omega
      have hR0Nonempty : R0.Nonempty := by
        have := hR0Lower
        simp only [hT5] at this
        exact card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := hR0Nonempty
      have hShort := hR0NoShort y hy
      rw [hT5] at hShort
      have hR0Dom : R0 ⊆ (H \ I).erase p := by
        intro z hz
        have hzR := (mem_inter.mp hz).2
        exact mem_erase.mpr ⟨ne_of_mem_erase hzR, hRSub hzR⟩
      have hTerm := single_le_sum (s := (H \ I).erase p)
        (f := fun z => 2 - bareContacts G X z) (fun _ _ => Nat.zero_le _)
        (hR0Dom hy)
      calc
        2 ≤ 2 - bareContacts G X y := hShort
        _ ≤ ∑ z ∈ (H \ I).erase p, (2 - bareContacts G X z) := hTerm
  have hELower : 4 ≤ E.card := by
    exact hTLower.trans (card_le_card hTSub)
  have hKLower : 1 ≤ K.card := by
    have hE' : E.card = K.card + Z.card := by
      change (K ∪ Z).card = K.card + Z.card
      exact card_union_of_disjoint hKZDisj
    omega
  have hSpokeDefLower : 11 ≤ ManyHigh.spokeDeficit G H I := by
    unfold ManyHigh.spokeDeficit
    change 11 ≤ ∑ x ∈ X, (8 - spokes G H x)
    have hEach (x : Fin 67) (hx : x ∈ X) :
        8 - spokes G H x = (7 - spokes G H x) + 1 := by
      have hs := hSp x (mem_inter.mp hx).2
      omega
    have hDeltaLower : 1 ≤ ∑ x ∈ X, (7 - spokes G H x) := by
      have hKSum : K.card ≤ ∑ x ∈ K, (7 - spokes G H x) := by
        calc
          K.card = ∑ x ∈ K, (1 : ℕ) := by simp
          _ ≤ ∑ x ∈ K, (7 - spokes G H x) := by
            apply sum_le_sum
            intro x hx
            have hlt := (mem_filter.mp hx).2
            omega
      have hSubSum : (∑ x ∈ K, (7 - spokes G H x)) ≤ ∑ x ∈ X, (7 - spokes G H x) := by
        have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hKSub
        omega
      omega
    calc
      _ = (∑ x ∈ X, (7 - spokes G H x)) + X.card := by
        calc
          (∑ x ∈ X, (8 - spokes G H x)) = ∑ x ∈ X, ((7 - spokes G H x) + 1) := by
            apply sum_congr rfl
            exact hEach
          _ = (∑ x ∈ X, (7 - spokes G H x)) + X.card := by simp [sum_add_distrib]
      _ ≥ 11 := by rw [hWidth]; omega
  have hpNotI : p ∉ I := by
    intro hpI
    exact hpNotX (mem_inter.mpr ⟨hpI, hpH⟩)
  have hMark := ctx.marked_budget hI (mem_sdiff.mpr ⟨hpH, hpNotI⟩)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  rw [hWidth] at hMark
  omega

#print axioms rank_twelve_no_eight_noA_width_ten_small_z_impossible

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_grade_ten_tight_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    let X := I ∩ H
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    Z.card = 3 ∧ (∑ v ∈ X, (7 - spokes G H v)) = 2 ∧ bareContacts G I p = 3 := by
  intro X Z
  let Y := H \ X
  let N := H.filter (Bare G p)
  let Cx := X.filter (Bare G p)
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hz3 : Z.card ≤ 3 := by simpa [X] using hz
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 := by
    simpa [X] using rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hSelectedGrade := hBudget.2.2 (by simpa [X, hWidth])
  have hpNotX : p ∉ X := by
    intro hpX
    have hpSel := hSelectedGrade p hpX
    omega
  have hpNoP : spokes G H p ≠ 5 := by
    intro hp5
    obtain ⟨q, hqH, hq10, hpq⟩ :=
      rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
        ctx hH hAlpha hSp hNoA hpH hp10 hp5
    exact rank_twelve_no_eight_noA_small_z_adjacent_grade_tens_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hpH hp10 hqH hq10 hpq hz
  have hpSp : spokes G H p ≤ 4 := by
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hpH hp10
    omega
  have hNLower : 6 ≤ N.card := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    have hN : N.card = bareContacts G H p := rfl
    omega
  have hYCard : Y.card = 4 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hRCard : (Y.erase p).card = 3 := by rw [card_erase_of_mem hpY, hYCard]
  have hNSub : N ⊆ Cx ∪ (Y.erase p) := by
    intro w hw
    have hwH := (mem_filter.mp hw).1
    have hpw := (mem_filter.mp hw).2
    have hwne : w ≠ p := by intro he; subst w; exact G.irrefl hpw.1
    by_cases hwX : w ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨hwX, hpw⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hwne, mem_sdiff.mpr ⟨hwH, hwX⟩⟩)
  have hCxLower : 3 ≤ Cx.card := by
    have hCap : N.card ≤ Cx.card + (Y.erase p).card := by
      calc
        N.card ≤ (Cx ∪ (Y.erase p)).card := card_le_card hNSub
        _ ≤ Cx.card + (Y.erase p).card := card_union_le _ _
    omega
  have hCxSub : Cx ⊆ I.filter (Bare G p) := by
    intro x hx
    change x ∈ X.filter (Bare G p) at hx
    obtain ⟨hxX, hxp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_inter.mp hxX).1, hxp⟩
  have hContactLower : 3 ≤ bareContacts G I p := by
    have h := card_le_card hCxSub
    change Cx.card ≤ bareContacts G I p at h
    omega
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
      (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hpNotI : p ∉ I := by
    intro hpI
    exact hpNotX (mem_inter.mpr ⟨hpI, hpH⟩)
  have hExLower : 1 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
    have hOne := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hpNotI⟩)
    omega
  have hRawLower : 85 ≤ ∑ x ∈ I, bareDegree G x := by omega
  have hEach (v : Fin 67) (hv : v ∈ X) :
      bareDegree G v ≤ 7 + (if v ∈ Z then 1 else 0) + 2 * (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hb := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hvH
    have hs := hSp v hvH
    by_cases hs7 : spokes G H v = 7
    · have hb9 : bareDegree G v ≠ 9 := fun he => hNoA v hvH he hs7
      have hb10 : bareDegree G v ≠ 10 := by
        intro he
        have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hvH he
        omega
      by_cases hb8 : bareDegree G v = 8
      · have hvZ : v ∈ Z := mem_filter.mpr ⟨hv, hb8, hs7⟩
        simp [hvZ, hb8]
      · have hvZ : v ∉ Z := by
          intro hzv
          have := (mem_filter.mp hzv).2.1
          omega
        simp [hvZ]
        omega
    · by_cases hs6 : spokes G H v = 6
      · have hb10 : bareDegree G v ≠ 10 := by
          intro he
          have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hvH he
          omega
        simp
        omega
      · simp
        omega
  have hZSub : Z ⊆ X := filter_subset _ _
  have hZSum : (∑ v ∈ X, if v ∈ Z then (1 : ℕ) else 0) = Z.card := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZSub, sum_const, smul_eq_mul, mul_one]
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hZSum] at hHigh
  have hXCard : X.card = 9 := by simpa [X] using hWidth
  have hLow : (∑ v ∈ I \ H, bareDegree G v) ≤ 15 := by
    have h := sum_le_sum (s := I \ H) (fun v hv => ctx.lowGrade v (mem_sdiff.mp hv).2)
    have hCard : (I \ H).card = 3 := by
      have h := card_sdiff_add_card_inter I H
      change (I \ H).card + (I ∩ H).card = I.card at h
      omega
    rw [sum_const, smul_eq_mul, hCard] at h
    omega
  have hSplit := sum_sdiff (f := bareDegree G) (show X ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ X, bareDegree G v) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hRawUpper : (∑ v ∈ I, bareDegree G v) ≤ 78 + Z.card +
      2 * (∑ v ∈ X, (7 - spokes G H v)) := by
    calc
      (∑ v ∈ I, bareDegree G v) =
          (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ X, bareDegree G v) := hSplit.symm
      _ ≤ 15 + (7 * X.card + Z.card + 2 * (∑ v ∈ X, (7 - spokes G H v))) := by omega
      _ = 78 + Z.card + 2 * (∑ v ∈ X, (7 - spokes G H v)) := by rw [hXCard]; omega
  have hTight : Z.card = 3 ∧ (∑ v ∈ X, (7 - spokes G H v)) = 2 := by omega
  have hRawEq : (∑ v ∈ I, bareDegree G v) = 85 := by omega
  have hContactEq : bareContacts G I p = 3 := by
    have hExUpper : bareContacts G I p - 2 ≤ 1 := by
      have hOne := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hpNotI⟩)
      omega
    omega
  exact ⟨hTight.1, hTight.2, hContactEq⟩

#print axioms rank_twelve_no_eight_noA_width_nine_grade_ten_tight_profile

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_exact_selected_types
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    let X := I ∩ H
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    Z.card = 3 ∧ (∑ v ∈ X, (7 - spokes G H v)) = 2 ∧
      (X.filter (fun v => spokes G H v = 6)).card = 2 ∧
      (∀ v ∈ X, v ∈ Z → bareDegree G v = 8) ∧
      (∀ v ∈ X, spokes G H v = 6 → bareDegree G v = 9) ∧
      (∀ v ∈ X, spokes G H v = 7 → v ∉ Z → bareDegree G v = 7) ∧
      (∀ v ∈ I \ H, bareDegree G v = 5) ∧
      (∀ v ∈ X, 6 ≤ spokes G H v) := by
  intro X Z
  obtain ⟨hzEq, hDef, hContact⟩ :=
    rank_twelve_no_eight_noA_width_nine_grade_ten_tight_profile
      ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  let Y := H \ X
  let N := H.filter (Bare G p)
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 (by simpa [X, hWidth])
  have hpNotX : p ∉ X := by
    intro hpX
    have := hSelectedGrade p hpX
    omega
  have hpNoP : spokes G H p ≠ 5 := by
    intro hp5
    obtain ⟨q, hqH, hq10, hpq⟩ :=
      rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
        ctx hH hAlpha hSp hNoA hpH hp10 hp5
    exact rank_twelve_no_eight_noA_small_z_adjacent_grade_tens_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hpH hp10 hqH hq10 hpq hz
  have hpSp : spokes G H p ≤ 4 := by
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hpH hp10
    omega
  have hpNotI : p ∉ I := by
    intro hpI
    exact hpNotX (mem_inter.mpr ⟨hpI, hpH⟩)
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
      (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hExLower : 1 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
    have hOne := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hpNotI⟩)
    omega
  have hRawLower : 85 ≤ ∑ x ∈ I, bareDegree G x := by omega
  have hEach (v : Fin 67) (hv : v ∈ X) :
      bareDegree G v ≤ 7 + (if v ∈ Z then 1 else 0) + 2 * (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hb := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hvH
    have hs := hSp v hvH
    by_cases hs7 : spokes G H v = 7
    · have hb9 : bareDegree G v ≠ 9 := fun he => hNoA v hvH he hs7
      have hb10 : bareDegree G v ≠ 10 := by
        intro he
        have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hvH he
        omega
      by_cases hb8 : bareDegree G v = 8
      · have hvZ : v ∈ Z := mem_filter.mpr ⟨hv, hb8, hs7⟩
        simp [hvZ, hb8]
      · have hvZ : v ∉ Z := by
          intro hzv
          have := (mem_filter.mp hzv).2.1
          omega
        simp [hvZ]
        omega
    · by_cases hs6 : spokes G H v = 6
      · have hb10 : bareDegree G v ≠ 10 := by
          intro he
          have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hvH he
          omega
        simp
        omega
      · simp
        omega
  have hZSub : Z ⊆ X := filter_subset _ _
  have hZSum : (∑ v ∈ X, if v ∈ Z then (1 : ℕ) else 0) = Z.card := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZSub, sum_const, smul_eq_mul, mul_one]
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hZSum] at hHigh
  have hLow : (∑ v ∈ I \ H, bareDegree G v) ≤ 15 := by
    have h := sum_le_sum (s := I \ H) (fun v hv => ctx.lowGrade v (mem_sdiff.mp hv).2)
    have hCard : (I \ H).card = 3 := by
      have h := card_sdiff_add_card_inter I H
      change (I \ H).card + (I ∩ H).card = I.card at h
      omega
    rw [sum_const, smul_eq_mul, hCard] at h
    omega
  have hSplit := sum_sdiff (f := bareDegree G) (show X ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ X, bareDegree G v) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hDefX : (∑ v ∈ X, (7 - spokes G H v)) = 2 := by simpa [X] using hDef
  have hZCard : Z.card = 3 := by simpa [X] using hzEq
  have hXCard : X.card = 9 := by simpa [X] using hWidth
  have hHighUpper : (∑ v ∈ X, bareDegree G v) ≤ 70 := by
    rw [hZCard, hDefX, hXCard] at hHigh
    omega
  have hRawEq : (∑ v ∈ I, bareDegree G v) = 85 := by omega
  have hLowEq : (∑ v ∈ I \ H, bareDegree G v) = 15 := by omega
  have hHighEq : (∑ v ∈ X, bareDegree G v) = 70 := by omega
  have hCapEq : Finset.sum X (fun v =>
      7 + (if v ∈ Z then 1 else 0) + 2 * (7 - spokes G H v)) = 70 := by
    have hCapSum : Finset.sum X (fun v =>
        7 + (if v ∈ Z then 1 else 0) + 2 * (7 - spokes G H v)) =
        X.card * 7 + Z.card + 2 * (∑ v ∈ X, (7 - spokes G H v)) := by
      calc
        Finset.sum X (fun v => 7 + (if v ∈ Z then 1 else 0) +
            2 * (7 - spokes G H v)) =
            Finset.sum X (fun v => (7 : ℕ)) +
              Finset.sum X (fun v => if v ∈ Z then 1 else 0) +
              2 * Finset.sum X (fun v => 7 - spokes G H v) := by
                simp only [Nat.add_assoc]
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = X.card * 7 + Z.card + 2 * (∑ v ∈ X, (7 - spokes G H v)) := by
              rw [sum_const, smul_eq_mul, hZSum]
    rw [hCapSum, hXCard, hZCard, hDefX]
  have hPoint (v : Fin 67) (hv : v ∈ X) :
      bareDegree G v = 7 + (if v ∈ Z then 1 else 0) + 2 * (7 - spokes G H v) := by
    exact (Finset.sum_eq_sum_iff_of_le hEach).mp (hHighEq.trans hCapEq.symm) v hv
  have hSp6 (v : Fin 67) (hv : v ∈ X) : spokes G H v = 6 → bareDegree G v = 9 := by
    intro h6
    have hnz : v ∉ Z := by
      intro hzv
      have := (mem_filter.mp hzv).2.2
      omega
    have hp := hPoint v hv
    simp [hnz, h6] at hp
    omega
  have hSp7 (v : Fin 67) (hv : v ∈ X) (h7 : spokes G H v = 7) :
      v ∈ Z → bareDegree G v = 8 := by
    intro hvZ
    have := hPoint v hv
    have h7z : v ∈ Z := hvZ
    simp [h7z, h7] at this
    omega
  have hSp7not (v : Fin 67) (hv : v ∈ X) (h7 : spokes G H v = 7) (hnz : v ∉ Z) :
      bareDegree G v = 7 := by
    have := hPoint v hv
    simp [hnz, h7] at this
    omega
  have hCge6 (v : Fin 67) (hv : v ∈ X) : spokes G H v ≥ 6 := by
    have hb := hSelectedGrade v hv
    by_contra h
    have hle : spokes G H v ≤ 5 := by omega
    have hnz : v ∉ Z := by
      intro hzv
      have := (mem_filter.mp hzv).2.2
      omega
    have hp := hPoint v hv
    simp [hnz] at hp
    omega
  have hDefCard : (X.filter (fun v => spokes G H v = 6)).card = 2 := by
    have hSumFilter : (∑ v ∈ X, (7 - spokes G H v)) =
        (X.filter (fun v => spokes G H v = 6)).card := by
      have hSumEq : (∑ v ∈ X, (7 - spokes G H v)) =
          (∑ v ∈ X, if spokes G H v = 6 then 1 else 0) := by
        apply sum_congr rfl
        intro v hv
        have hc := hCge6 v hv
        have hs := hSp v ((mem_inter.mp hv).2)
        by_cases h6 : spokes G H v = 6
        · simp [h6]
        · simp [h6]
          omega
      rw [hSumEq, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    omega
  have hLowPoint (v : Fin 67) (hv : v ∈ I \ H) : bareDegree G v = 5 := by
    have hle := ctx.lowGrade v (mem_sdiff.mp hv).2
    have hSumFive : (∑ v ∈ I \ H, (5 : ℕ)) = 15 := by
      rw [sum_const, smul_eq_mul]
      have hCard : (I \ H).card = 3 := by
        have h := card_sdiff_add_card_inter I H
        change (I \ H).card + (I ∩ H).card = I.card at h
        omega
      omega
    have hleSum := sum_le_sum (s := I \ H) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    have hEq := (Finset.sum_eq_sum_iff_of_le (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)).mp
      (hLowEq.trans hSumFive.symm) v hv
    omega
  exact ⟨hzEq, hDef, hDefCard,
    (fun v hv hvZ => hSp7 v hv ((mem_filter.mp hvZ).2.2) hvZ),
    hSp6, hSp7not, hLowPoint, hCge6⟩

#print axioms rank_twelve_no_eight_noA_width_nine_exact_selected_types

open Classical in
theorem rank_twelve_no_eight_noA_small_z_grade_ten_forces_tight_width_nine_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3)
    (hWidth : 9 ≤ (I ∩ H).card) (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    ∃ hw : (I ∩ H).card = 9,
      let X := I ∩ H
      let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
      Z.card = 3 ∧ (∑ v ∈ X, (7 - spokes G H v)) = 2 ∧
        (X.filter (fun v => spokes G H v = 6)).card = 2 ∧
        (∀ v ∈ X, v ∈ Z → bareDegree G v = 8) ∧
        (∀ v ∈ X, spokes G H v = 6 → bareDegree G v = 9) ∧
        (∀ v ∈ X, spokes G H v = 7 → v ∉ Z → bareDegree G v = 7) ∧
        (∀ v ∈ I \ H, bareDegree G v = 5) ∧
        (∀ v ∈ X, 6 ≤ spokes G H v) := by
  have hUpper : (I ∩ H).card ≤ 12 := by
    have := card_le_card (show I ∩ H ⊆ I from inter_subset_left)
    omega
  have hCases : (I ∩ H).card = 9 ∨ (I ∩ H).card = 10 ∨
      (I ∩ H).card = 11 ∨ (I ∩ H).card = 12 := by omega
  rcases hCases with h9 | h10 | h11 | h12
  · exact ⟨h9, rank_twelve_no_eight_noA_width_nine_exact_selected_types
      ctx hH hAlpha hSp hNoA hI hI12 hz h9 hpH hp10⟩
  · exact False.elim (rank_twelve_no_eight_noA_width_ten_small_z_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hz h10 hpH hp10)
  · exact False.elim (rank_twelve_no_eight_noA_width_eleven_small_z_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hz h11 hpH hp10)
  · have hNoTen := rank_twelve_no_eight_noA_full_width_small_z_excludes_grade_ten
      ctx hH hAlpha hSp hNoA hI hI12 hz h12 p hpH
    exact False.elim (hNoTen hp10)

#print axioms rank_twelve_no_eight_noA_small_z_grade_ten_forces_tight_width_nine_profile

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_grade_ten_exact_hub_neighbors
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    let X := I ∩ H
    let Y := H \ X
    spokes G H p = 4 ∧ (X.filter (Bare G p)).card = 3 ∧
      ∀ q ∈ Y.erase p, Bare G p q := by
  intro X Y
  have hTypes := rank_twelve_no_eight_noA_width_nine_exact_selected_types
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hContact := (rank_twelve_no_eight_noA_width_nine_grade_ten_tight_profile
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10).2.2
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 (by simpa [X, hWidth])
  have hpNotX : p ∉ X := by
    intro hpX
    have := hSelectedGrade p hpX
    omega
  have hpNoP : spokes G H p ≠ 5 := by
    intro hp5
    obtain ⟨q, hqH, hq10, hpq⟩ :=
      rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
        ctx hH hAlpha hSp hNoA hpH hp10 hp5
    exact rank_twelve_no_eight_noA_small_z_adjacent_grade_tens_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hpH hp10 hqH hq10 hpq hz
  have hpSp : spokes G H p ≤ 4 := by
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hpH hp10
    omega
  let N := H.filter (Bare G p)
  let C := X.filter (Bare G p)
  have hYCard : Y.card = 4 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hRCard : (Y.erase p).card = 3 := by rw [card_erase_of_mem hpY, hYCard]
  have hNSub : N ⊆ C ∪ (Y.erase p) := by
    intro w hw
    have hwH := (mem_filter.mp hw).1
    have hpw := (mem_filter.mp hw).2
    have hwne : w ≠ p := by intro he; subst w; exact G.irrefl hpw.1
    by_cases hwX : w ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨hwX, hpw⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hwne, mem_sdiff.mpr ⟨hwH, hwX⟩⟩)
  have hNLower : 6 ≤ N.card := by
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) p
    rw [hEq] at hCut
    have hN : N.card = bareContacts G H p := rfl
    omega
  have hCLower : 3 ≤ C.card := by
    have hCap : N.card ≤ C.card + (Y.erase p).card := by
      calc
        N.card ≤ (C ∪ (Y.erase p)).card := card_le_card hNSub
        _ ≤ C.card + (Y.erase p).card := card_union_le _ _
    omega
  have hCSub : C ⊆ I.filter (Bare G p) := by
    intro x hx
    change x ∈ X.filter (Bare G p) at hx
    obtain ⟨hxX, hxp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_inter.mp hxX).1, hxp⟩
  have hCUpper : C.card ≤ 3 := by
    have h := card_le_card hCSub
    change C.card ≤ bareContacts G I p at h
    omega
  have hCEq : C.card = 3 := by omega
  have hRSub : Y.erase p ⊆ N := by
    intro q hq
    by_contra hqN
    have hNsmall : N ⊆ C ∪ ((Y.erase p).erase q) := by
      intro w hw
      have hwUnion := hNSub hw
      rcases mem_union.mp hwUnion with hwC | hwR
      · exact mem_union_left _ hwC
      · exact mem_union_right _ (mem_erase.mpr ⟨fun he => hqN (he ▸ hw), hwR⟩)
    have hCardR : ((Y.erase p).erase q).card = 2 := by
      rw [card_erase_of_mem hq, hRCard]
    have hSmall : N.card ≤ 5 := by
      calc
        N.card ≤ (C ∪ ((Y.erase p).erase q)).card := card_le_card hNsmall
        _ ≤ C.card + ((Y.erase p).erase q).card := card_union_le _ _
      omega
    omega
  have hNCard : N.card = 6 := by
    have hUpper : N.card ≤ 6 := by
      calc
        N.card ≤ (C ∪ (Y.erase p)).card := card_le_card hNSub
        _ ≤ C.card + (Y.erase p).card := card_union_le _ _
      omega
    omega
  have hRow : N.card = bareDegree G p - spokes G H p := by
    obtain ⟨hCut, _⟩ := bare_row_cut (G := G) (H := H) p
    have hSet : N = ManyHigh.bareRow G p ∩ H := by
      ext x
      simp [N, ManyHigh.bareRow, and_comm]
    rw [hSet]
    omega
  constructor
  · omega
  constructor
  · exact hCEq
  · intro q hq
    have hqN := hRSub hq
    exact (mem_filter.mp hqN).2

#print axioms rank_twelve_no_eight_noA_width_nine_grade_ten_exact_hub_neighbors

#print axioms rank_twelve_no_eight_noA_width_nine_grade_ten_exact_hub_neighbors

open Classical in
theorem rank_twelve_no_eight_noA_eight_spoke_bare_row_not_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hv8 : bareDegree G v = 8) :
    ¬ OrdinaryLocal G (ManyHigh.bareRow G v) := by
  let B := ManyHigh.bareRow G v
  have hBInd : G.IsIndepSet B := TwelveHighUpper.bare_row_independent v
  have hBCard : B.card = 8 :=
    (TwelveHighUpper.bare_row_card (G := G) v).trans hv8
  have hvNotB : v ∉ B := by
    intro hvB
    exact (mem_filter.mp hvB).2.1.ne rfl
  have hCenter : ∀ a ∈ B, G.Adj v a := by
    intro a ha
    exact (mem_filter.mp ha).2.1
  have hDegree : ∀ a ∈ B, G.degree a ≤ 13 := by
    intro a ha
    simpa using ctx.no14 (G.neighborFinset a)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree a)
  exact common_neighbor_eight_not_ordinary_local
    ctx.fourFree hBCard hBInd hvNotB hCenter hDegree

#print axioms rank_twelve_no_eight_noA_eight_spoke_bare_row_not_local

end Erdos151.Order67
