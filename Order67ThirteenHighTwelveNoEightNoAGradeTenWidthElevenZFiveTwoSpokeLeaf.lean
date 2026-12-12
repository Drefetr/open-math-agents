import Order67ThirteenHighTwelveNoEightNoAGradeTenWidthElevenZFiveSmallSpokes

namespace Erdos151.Order67

open Finset SimpleGraph Classical
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

private theorem z5_two_bare_symm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzx, hzy⟩
  exact h.2 ⟨z, hzy, hzx⟩

/-- In the width-eleven, five-V profile, a two-spoke grade-ten point saturates
all five V crossings. The other omitted high is its bare mate and has no high
bare neighbor except the selected grade-ten point. -/
theorem rank_twelve_no_eight_noA_width_eleven_z_five_two_spoke_low_fiber
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11) (hpH : p ∈ H)
    (hp10 : bareDegree G p = 10) (hc : spokes G H p = 2)
    (hz5 : 5 ≤ ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card)
    (hzTop : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 5) :
    ∃ q ∈ (H \ (I ∩ H)).erase p,
      Bare G p q ∧
      bareContacts G ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)) p = 5 ∧
      bareContacts G (I ∩ H) p = 7 ∧
      bareContacts G ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)) q = 0 ∧
      H.filter (Bare G q) = {p} := by
  let X := I ∩ H
  let Y := H \ X
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let R := X.filter (Bare G p)
  have hProfile := rank_twelve_no_eight_noA_width_eleven_z_five_small_spokes_other_omitted_grade_le_nine
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hpH hp10 (by omega) hz5 hzTop
  rcases hProfile with ⟨_, hZlo, ⟨hXlo, hXhi⟩, hQ⟩
  have hYCard : Y.card = 2 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hWidth] at h
    simpa [Y, X, hH] using h
  have hpNotX : p ∉ X := by
    intro hpX
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hGrade := hBudget.2.2 (by simpa [X, hWidth])
    have hpGrade := hGrade p hpX
    omega
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hYerase : (Y.erase p).card = 1 := by simp [hpY, hYCard]
  obtain ⟨q, hqEraseSet⟩ := Finset.card_eq_one.mp hYerase
  have hqE : q ∈ Y.erase p := by rw [hqEraseSet]; simp
  have hqY : q ∈ Y := (mem_erase.mp hqE).2
  have hqNeP : q ≠ p := (mem_erase.mp hqE).1
  have hZCard : Z.card = 5 := by
    have hlo : 5 ≤ Z.card := by simpa [Z, X] using hz5
    have hhi : Z.card ≤ 5 := by simpa [Z, X] using hzTop
    omega
  have hZpLower : 5 ≤ bareContacts G Z p := by simpa [hc] using hZlo
  have hZpUpper : bareContacts G Z p ≤ Z.card := by
    change (Z.filter (Bare G p)).card ≤ Z.card
    exact card_le_card (filter_subset _ _)
  have hZp : bareContacts G Z p = 5 := by omega
  have hZpProfile : bareContacts G ((I ∩ H).filter
      (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)) p = 5 := by
    simpa [X, Z] using hZp
  have hXupperProfile : bareContacts G (I ∩ H) p ≤ 7 := by
    rw [hZpProfile] at hXhi
    omega
  have hXlowerProfile : 7 ≤ bareContacts G (I ∩ H) p := by
    simpa [hc] using hXlo
  have hXp : bareContacts G X p = 7 := by
    have hEq : bareContacts G (I ∩ H) p = 7 := by omega
    simpa [X] using hEq
  have hProw : bareContacts G H p + spokes G H p = 10 := by
    obtain ⟨hcut, hrow⟩ := bare_row_cut (G := G) (H := H) p
    rw [hrow] at hcut
    omega
  have hPartP : bareContacts G X p + bareContacts G Y p = bareContacts G H p := by
    have h := bareContacts_partition (G := G) (I := H) (H := X) p
    rw [inter_eq_right.mpr (show X ⊆ H from inter_subset_right)] at h
    simpa [Y, X, Nat.add_comm] using h
  have hYp : bareContacts G Y p = 1 := by omega
  have hYeq : Y = {p, q} := by
    have hdecomp : Y = insert p (Y.erase p) := by simp [hpY]
    rw [hdecomp, hqEraseSet]
  have hpq : Bare G p q := by
    by_contra hnot
    have hzero : Y.filter (Bare G p) = ∅ := by
      ext x
      constructor
      · intro hx
        rcases mem_filter.mp hx with ⟨hxY, hpx⟩
        rw [hYeq] at hxY
        simp only [mem_insert, mem_singleton] at hxY
        rcases hxY with hxp | hxq
        · subst x
          exfalso
          exact G.irrefl hpx.1
        · subst x
          exfalso
          exact hnot hpx
      · intro hx
        simp at hx
    have : bareContacts G Y p = 0 := by simpa [bareContacts, hzero]
    omega
  have hRsub : R ⊆ K ∪ Z.filter (Bare G p) := by
    intro x hx
    have hxX := (mem_filter.mp hx).1
    have hpx := (mem_filter.mp hx).2
    by_cases hxK : x ∈ K
    · exact mem_union_left _ hxK
    · by_cases hxZ : x ∈ Z
      · exact mem_union_right _ (mem_filter.mpr ⟨hxZ, hpx⟩)
      · have hxH := (mem_inter.mp hxX).2
        have hSpoke : spokes G H x = 7 := by
          have hlt : ¬ spokes G H x < 7 := by
            intro hlt
            exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
          have hs := hSp x hxH
          omega
        have hGradeBound := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
        have hGrade : bareDegree G x ≤ 7 := by
          by_contra! hgt
          have cases : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
          rcases cases with h8 | h9 | h10
          · exact hxZ (mem_filter.mpr ⟨hxX, h8, hSpoke⟩)
          · exact hNoA x hxH h9 hSpoke
          · have hs5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hxH h10
            omega
        obtain ⟨hcut, hrow⟩ := bare_row_cut (G := G) (H := H) x
        rw [hrow] at hcut
        have hzero : bareContacts G H x = 0 := by omega
        have hpos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hpH, z5_two_bare_symm hpx⟩⟩
        omega
  have hRcard : R.card = 7 := by
    have : R.card = bareContacts G X p := rfl
    rw [this]
    exact hXp
  have hZfilterCard : (Z.filter (Bare G p)).card = 5 := by simpa [bareContacts] using hZp
  have hKcard : K.card = 2 := by
    have hKupper : K.card ≤ 2 := by
      have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 := by
        simpa [X] using rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
      have hEach : K.card ≤ ∑ v ∈ X, (7 - spokes G H v) := by
        have hSub : K ⊆ X := filter_subset _ _
        have hSum := sum_sdiff (f := fun v => 7 - spokes G H v) hSub
        have hPart : (∑ v ∈ X, (7 - spokes G H v)) =
            (∑ v ∈ K, (7 - spokes G H v)) + (∑ v ∈ X \ K, (7 - spokes G H v)) := by
          simpa [add_comm] using hSum.symm
        calc
          _ = ∑ v ∈ K, (1 : ℕ) := by simp
          _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
            apply sum_le_sum
            intro v hv
            have hlt := (mem_filter.mp hv).2
            have hs := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
            omega
          _ ≤ ∑ v ∈ X, (7 - spokes G H v) := by rw [hPart]; omega
      exact hEach.trans hDef
    have hKlower : 2 ≤ K.card := by
      by_contra! hlt
      have hSub : R ⊆ (K.filter (Bare G p)) ∪ Z.filter (Bare G p) := by
        intro x hx
        rcases mem_union.mp (hRsub hx) with hxK | hxZ
        · exact mem_union_left _ (mem_filter.mpr ⟨hxK, (mem_filter.mp hx).2⟩)
        · exact mem_union_right _ hxZ
      have hKbare : (K.filter (Bare G p)).card ≤ 1 := by
        have hlt' : K.card ≤ 1 := by omega
        calc
          (K.filter (Bare G p)).card ≤ K.card := card_le_card (filter_subset _ _)
          _ ≤ 1 := hlt'
      have hBound : R.card ≤ 1 + 5 := by
        calc
          R.card ≤ ((K.filter (Bare G p)) ∪ Z.filter (Bare G p)).card := card_le_card hSub
          _ ≤ (K.filter (Bare G p)).card + (Z.filter (Bare G p)).card := card_union_le _ _
          _ ≤ 1 + 5 := Nat.add_le_add hKbare (by rw [hZfilterCard])
      omega
    omega
  have hKbareAll : ∀ x ∈ K, Bare G p x := by
    intro x hxK
    by_contra hnot
    have hSub : R ⊆ (K.erase x) ∪ Z.filter (Bare G p) := by
      intro y hy
      rcases mem_union.mp (hRsub hy) with hyK | hyZ
      · have hyNe : y ≠ x := by
          intro he
          subst y
          exact hnot (mem_filter.mp hy).2
        exact mem_union_left _ (mem_erase.mpr ⟨hyNe, hyK⟩)
      · exact mem_union_right _ hyZ
    have hKminus : (K.erase x).card = 1 := by
      rw [card_erase_of_mem hxK, hKcard]
    have hBound : R.card ≤ 1 + 5 := by
      calc
        R.card ≤ ((K.erase x) ∪ Z.filter (Bare G p)).card := card_le_card hSub
        _ ≤ (K.erase x).card + (Z.filter (Bare G p)).card := card_union_le _ _
        _ = 1 + 5 := by rw [hKminus, hZfilterCard]
    omega
  have hKnotQ : ∀ x ∈ K, ¬ Bare G q x := by
    intro x hxK hqx
    have hpx := hKbareAll x hxK
    exact hpq.2 ⟨x, hpx.1.symm, hqx.1.symm⟩
  have hQZ : bareContacts G Z q = 0 := by
    have hqProfile := hQ q hqE
    have hqBound : bareContacts G Z q ≤ 0 := by
      simpa [hc, Z, X] using hqProfile.1
    have hqNonneg : 0 ≤ bareContacts G Z q := Nat.zero_le _
    omega
  have hQrow : H.filter (Bare G q) = {p} := by
    ext x
    constructor
    · intro hx
      have hxH := (mem_filter.mp hx).1
      have hqx := (mem_filter.mp hx).2
      by_cases hxX : x ∈ X
      · by_cases hxK : x ∈ K
        · exact False.elim (hKnotQ x hxK hqx)
        · by_cases hxZ : x ∈ Z
          · have hqZpos : 0 < bareContacts G Z q := by
              change 0 < (Z.filter (Bare G q)).card
              exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hxZ, hqx⟩⟩
            omega
          · have hSpoke : spokes G H x = 7 := by
              have hlt : ¬ spokes G H x < 7 := by
                intro hlt
                exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
              have hs := hSp x hxH
              omega
            have hGradeBound := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
            have hGrade : bareDegree G x ≤ 7 := by
              by_contra! hgt
              have cases : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
              rcases cases with h8 | h9 | h10
              · exact hxZ (mem_filter.mpr ⟨hxX, h8, hSpoke⟩)
              · exact hNoA x hxH h9 hSpoke
              · have hs5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hxH h10
                omega
            have hcut := (bare_row_cut (G := G) (H := H) x).1
            rw [(bare_row_cut (G := G) (H := H) x).2] at hcut
            have hzero : bareContacts G H x = 0 := by omega
            have hpos : 0 < bareContacts G H x := by
              change 0 < (H.filter (Bare G x)).card
              exact card_pos.mpr ⟨q, mem_filter.mpr ⟨(mem_sdiff.mp hqY).1, z5_two_bare_symm hqx⟩⟩
            omega
      · have hxY : x ∈ Y := mem_sdiff.mpr ⟨hxH, hxX⟩
        have hxPq : x = p ∨ x = q := by
          rw [hYeq] at hxY
          simpa using hxY
        rcases hxPq with rfl | rfl
        · exact mem_singleton.mpr rfl
        · exact False.elim (G.irrefl hqx.1)
    · intro hx
      have : x = p := by simpa using hx
      subst x
      exact mem_filter.mpr ⟨hpH, z5_two_bare_symm hpq⟩
  refine ⟨q, hqE, hpq, hZp, hXp, hQZ, hQrow⟩

#print axioms rank_twelve_no_eight_noA_width_eleven_z_five_two_spoke_low_fiber

end Erdos151.Order67
