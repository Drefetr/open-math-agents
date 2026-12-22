import Order67ThirteenHighTwelveNoEightNoAGradeTenWidthElevenZFiveNoP
import Order67ThirteenHighTwelveNoEightNoAGradeTenWidthElevenZFiveGenericSplit

/-! In the five-V, four-spoke profile, the other omitted high cannot itself
have degree ten. Its selected high neighbors are confined to the deficient
set and to its own V-crossings; the exact crossing split caps its high degree
at five, forcing a degree-ten point to have five spokes and hence a forbidden
degree-ten mate. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open Classical
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

private theorem z_five_other_bare_symm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzx, hzy⟩
  exact h.2 ⟨z, hzy, hzx⟩

theorem rank_twelve_no_eight_noA_width_eleven_z_five_small_spokes_other_omitted_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11) (hpH : p ∈ H)
    (hp10 : bareDegree G p = 10) (hcSmall : spokes G H p ≤ 4)
    (hz5 : 5 ≤ ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card)
    (hzTop : ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card ≤ 5) :
    2 ≤ spokes G H p ∧
      7 - spokes G H p ≤ bareContacts G ((I ∩ H).filter
        (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)) p ∧
      (9 - spokes G H p ≤ bareContacts G (I ∩ H) p ∧
        bareContacts G (I ∩ H) p ≤ 2 + bareContacts G
          ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)) p) ∧
      ∀ q ∈ (H \ (I ∩ H)).erase p,
        bareContacts G ((I ∩ H).filter
          (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)) q ≤ spokes G H p - 2 ∧
        bareContacts G H q ≤ spokes G H p + 1 ∧ bareDegree G q ≤ 9 := by
  let X := I ∩ H
  let Y := H \ X
  let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  let K := X.filter (fun v => spokes G H v < 7)
  let R := X.filter (Bare G p)
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hSelectedGrade := hBudget.2.2 (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega))
  have hYCard : Y.card = 2 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hWidth] at h
    simpa [Y, X, hH] using h
  have hpNotX : p ∉ X := by
    intro hpX
    have hsel := hSelectedGrade p hpX
    have h := (mem_inter.mp hpX).2
    have hh := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp h
    omega
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hYeraseP : (Y.erase p).card = 1 := by simp [hpY, hYCard]
  obtain ⟨q, hqEraseSet⟩ := Finset.card_eq_one.mp hYeraseP
  have hqErase : q ∈ Y.erase p := by rw [hqEraseSet]; simp
  have hqY : q ∈ Y := (mem_erase.mp hqErase).2
  have hZCard : Z.card = 5 := by
    have hlo : 5 ≤ Z.card := by simpa [Z, X] using hz5
    have hhi : Z.card ≤ 5 := by simpa [Z, X] using hzTop
    omega
  have hKCard : K.card ≤ 2 := by
    have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 := by
      simpa [X] using
        (rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12)
    have hEach : K.card ≤ ∑ v ∈ X, (7 - spokes G H v) := by
      have hsum : (∑ v ∈ K, (1 : ℕ)) ≤ ∑ v ∈ X, (7 - spokes G H v) := by
        have hSub : K ⊆ X := filter_subset _ _
        have hPart := sum_sdiff (f := fun v => 7 - spokes G H v) hSub
        have hPart' : (∑ v ∈ X, (7 - spokes G H v)) =
            (∑ v ∈ K, (7 - spokes G H v)) + (∑ v ∈ X \ K, (7 - spokes G H v)) := by
          simpa [add_comm] using hPart.symm
        calc
          _ ≤ ∑ v ∈ K, (7 - spokes G H v) := by
            apply sum_le_sum
            intro v hv
            have hlt := (mem_filter.mp hv).2
            have hs := hSp v (mem_inter.mp (mem_filter.mp hv).1).2
            omega
          _ ≤ ∑ v ∈ X, (7 - spokes G H v) := by rw [hPart']; omega
      simpa using hsum
    omega
  have hRegular (x : Fin 67) (hxX : x ∈ X) (hxK : x ∉ K) (hxZ : x ∉ Z) :
      bareContacts G H x = 0 := by
    have hxH := (mem_inter.mp hxX).2
    have hsp7 : spokes G H x = 7 := by
      have hnlt : ¬ spokes G H x < 7 := by
        intro hlt
        exact hxK (mem_filter.mpr ⟨hxX, hlt⟩)
      have hs := hSp x hxH
      omega
    have hxgrade : bareDegree G x ≤ 10 :=
      rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
    have hlow : bareDegree G x ≤ 7 := by
      by_contra! hgt
      have hc : bareDegree G x = 8 ∨ bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hc with h8 | h9 | h10
      · exact hxZ (mem_filter.mpr ⟨hxX, h8, hsp7⟩)
      · exact hNoA x hxH h9 hsp7
      · have hs5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hxH h10
        omega
    obtain ⟨hcut, hrow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hrow] at hcut
    omega
  have hRsub : R ⊆ K ∪ Z.filter (Bare G p) := by
    intro x hxR
    have hxX := (mem_filter.mp hxR).1
    have hpx := (mem_filter.mp hxR).2
    by_cases hxK : x ∈ K
    · exact mem_union_left _ hxK
    · by_cases hxZ : x ∈ Z
      · exact mem_union_right _ (mem_filter.mpr ⟨hxZ, hpx⟩)
      · have hzrow := hRegular x hxX hxK hxZ
        have hpRow : p ∈ H.filter (Bare G x) :=
          mem_filter.mpr ⟨hpH, z_five_other_bare_symm hpx⟩
        have hpos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨p, hpRow⟩
        omega
  have hProw : bareContacts G H p + spokes G H p = 10 := by
    obtain ⟨hcut, hrow⟩ := bare_row_cut (G := G) (H := H) p
    rw [hrow] at hcut
    omega
  have hYContact : bareContacts G Y p ≤ 1 := by
    have hsub : Y.filter (Bare G p) ⊆ Y.erase p := by
      intro y hy
      have hyY := (mem_filter.mp hy).1
      have hpy := (mem_filter.mp hy).2
      have hyne : y ≠ p := by intro heq; subst y; exact G.irrefl hpy.1
      exact mem_erase.mpr ⟨hyne, hyY⟩
    have hErase : (Y.erase p).card = 1 := by simp [hpY, hYCard]
    change (Y.filter (Bare G p)).card ≤ 1
    exact (card_le_card hsub).trans_eq hErase
  have hPartitionP : bareContacts G X p + bareContacts G Y p = bareContacts G H p := by
    have h := bareContacts_partition (G := G) (I := H) (H := X) p
    rw [inter_eq_right.mpr (show X ⊆ H from inter_subset_right)] at h
    simpa [Y, X, Nat.add_comm] using h
  have hRCount : R.card = bareContacts G X p := rfl
  have hRlo : 9 - spokes G H p ≤ R.card := by
    have hRCount : R.card = bareContacts G X p := rfl
    rw [← hPartitionP] at hProw
    rw [← hRCount] at hProw
    omega
  have hRloX : 9 - spokes G H p ≤ bareContacts G X p := by
    rw [← hRCount]
    exact hRlo
  have hpZ : bareContacts G Z p = (Z.filter (Bare G p)).card := rfl
  have hRUpper : R.card ≤ K.card + bareContacts G Z p := by
    calc
      R.card ≤ (K ∪ Z.filter (Bare G p)).card := card_le_card hRsub
      _ ≤ K.card + (Z.filter (Bare G p)).card := card_union_le _ _
      _ = K.card + bareContacts G Z p := by rw [hpZ]
  have hRUpperX : bareContacts G X p ≤ K.card + bareContacts G Z p := by
    rw [← hRCount]
    exact hRUpper
  have hPZLower : 7 - spokes G H p ≤ bareContacts G Z p := by omega
  have hcLower : 2 ≤ spokes G H p := by
    have hpZle : bareContacts G Z p ≤ Z.card := by
      change (Z.filter (Bare G p)).card ≤ Z.card
      exact card_le_card (filter_subset _ _)
    omega
  have hSplit : Z.card = bareContacts G Z p + bareContacts G Z q := by
    obtain ⟨q', hq', heq⟩ :=
      rank_twelve_no_eight_noA_width_eleven_z_five_exact_V_split
        ctx hH hAlpha hSp hNoA hI hI12 hWidth hpH hp10
    have hqEq : q' = q := by
      have hq'Y : q' ∈ Y.erase p := by simpa [Y, X] using hq'
      rw [hqEraseSet] at hq'Y
      exact mem_singleton.mp hq'Y
    subst q'
    simpa [X, Z] using heq
  have hZSplit : bareContacts G Z p + bareContacts G Z q = 5 := by
    rw [← hSplit]
    exact hZCard
  have hQZUpper : bareContacts G Z q ≤ spokes G H p - 2 := by omega
  have hQXSub : X.filter (Bare G q) ⊆ K ∪ Z.filter (Bare G q) := by
    intro x hx
    have hxX := (mem_filter.mp hx).1
    have hqx := (mem_filter.mp hx).2
    by_cases hxK : x ∈ K
    · exact mem_union_left _ hxK
    · by_cases hxZ : x ∈ Z
      · exact mem_union_right _ (mem_filter.mpr ⟨hxZ, hqx⟩)
      · have hzrow := hRegular x hxX hxK hxZ
        have hqRow : q ∈ H.filter (Bare G x) :=
          mem_filter.mpr ⟨(mem_sdiff.mp hqY).1, z_five_other_bare_symm hqx⟩
        have hpos : 0 < bareContacts G H x := by
          change 0 < (H.filter (Bare G x)).card
          exact card_pos.mpr ⟨q, hqRow⟩
        omega
  have hQXcardBound : (X.filter (Bare G q)).card ≤ spokes G H p := by
    have hQXcard : (X.filter (Bare G q)).card ≤ K.card + bareContacts G Z q := by
      calc
        _ ≤ (K ∪ Z.filter (Bare G q)).card := card_le_card hQXSub
        _ ≤ K.card + (Z.filter (Bare G q)).card := card_union_le _ _
        _ = K.card + bareContacts G Z q := by rfl
    exact le_trans hQXcard (by omega : K.card + bareContacts G Z q ≤ spokes G H p)
  have hQX : bareContacts G X q ≤ spokes G H p := by
    change (X.filter (Bare G q)).card ≤ spokes G H p
    exact hQXcardBound
  have hQY : bareContacts G Y q ≤ 1 := by
    have hsub : Y.filter (Bare G q) ⊆ Y.erase q := by
      intro x hx
      have hxY := (mem_filter.mp hx).1
      have hqx := (mem_filter.mp hx).2
      have hxne : x ≠ q := by intro heq; subst x; exact G.irrefl hqx.1
      exact mem_erase.mpr ⟨hxne, hxY⟩
    have hErase : (Y.erase q).card = 1 := by simp [hqY, hYCard]
    change (Y.filter (Bare G q)).card ≤ 1
    exact (card_le_card hsub).trans_eq hErase
  have hPartition : bareContacts G X q + bareContacts G Y q = bareContacts G H q := by
    have h := bareContacts_partition (G := G) (I := H) (H := X) q
    rw [inter_eq_right.mpr (show X ⊆ H from inter_subset_right)] at h
    simpa [Y, X, Nat.add_comm] using h
  have hQH : bareContacts G H q ≤ spokes G H p + 1 := by omega
  constructor
  · exact hcLower
  · constructor
    · simpa [Z, X] using hPZLower
    · constructor
      · constructor
        · exact hRloX
        · have h := le_trans hRUpperX (Nat.add_le_add_right hKCard _)
          simpa [X, Z] using h
      · intro q' hq'Erase
        have hqEq : q' = q := by
          rw [hqEraseSet] at hq'Erase
          exact mem_singleton.mp hq'Erase
        subst q'
        constructor
        · exact hQZUpper
        · constructor
          · exact hQH
          · by_contra! hgt
            have hq10 : bareDegree G q = 10 := by
              have hqGrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp (mem_sdiff.mp hqY).1
              omega
            have hqSp5 : spokes G H q = 5 := by
              have hrow : bareContacts G H q + spokes G H q = bareDegree G q := by
                obtain ⟨hcut, hEq⟩ := bare_row_cut (G := G) (H := H) q
                rw [hEq] at hcut
                omega
              have hsp5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp (mem_sdiff.mp hqY).1 hq10
              omega
            obtain ⟨r, hrH, hr10, hqr⟩ :=
              rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
                ctx hH hAlpha hSp hNoA (mem_sdiff.mp hqY).1 hq10 hqSp5
            have hrNotX : r ∉ X := by
              intro hrX
              have hrSelected := hSelectedGrade r hrX
              omega
            have hrY : r ∈ Y := mem_sdiff.mpr ⟨hrH, hrNotX⟩
            have hrNeqQ : r ≠ q := by intro heq; subst r; exact G.irrefl hqr.1
            have hYeraseQ : (Y.erase q).card = 1 := by simp [hqY, hYCard]
            have hpInEraseQ : p ∈ Y.erase q := mem_erase.mpr ⟨(mem_erase.mp hqErase).1.symm, hpY⟩
            obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hYeraseQ
            have hsP : s = p := by
              have : p ∈ ({s} : Finset (Fin 67)) := by simpa [hs] using hpInEraseQ
              exact (mem_singleton.mp this).symm
            have hrEraseQ : r ∈ Y.erase q := mem_erase.mpr ⟨hrNeqQ, hrY⟩
            have hrp : r = p := by
              have : r ∈ ({s} : Finset (Fin 67)) := by simpa [hs] using hrEraseQ
              simpa [hsP] using (mem_singleton.mp this)
            subst r
            have hpq : Bare G p q := z_five_other_bare_symm hqr
            exact rank_twelve_no_eight_noA_width_eleven_z_five_adjacent_grade_tens_impossible
              ctx hH hAlpha hSp hNoA hI hI12 hWidth hzTop hpH hp10 (mem_sdiff.mp hqY).1 hq10 hpq

#print axioms rank_twelve_no_eight_noA_width_eleven_z_five_small_spokes_other_omitted_grade_le_nine

end Erdos151.Order67
