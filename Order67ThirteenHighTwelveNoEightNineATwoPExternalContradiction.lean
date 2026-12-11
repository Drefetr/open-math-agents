import Order67ThirteenHighTwelveNoEightNineATwoPMissedExteriorRemainder
import Order67ThirteenHighTwelveNoEightLowHighDegreeMissesP
import Order67ThirteenHighTwelveNoEightATerminalTenEightNoExcess
import Order67ThirteenHighTwelveNoEightATerminalTenTwoEightsImpossible
import Order67ThirteenHighTwelveNoEightTwoExteriorTerminalSupportGeneralCap

/-! Two P at nine A force an exterior seven-spoke high of grade at most eight. -/
namespace Erdos151.Order67
open Finset SimpleGraph
set_option maxHeartbeats 500000
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_external_contradiction
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hqp : q ≠ p) (hqr : q ≠ r)
    (hqA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hsH : s ∈ H) (hsp : s ≠ p) (hsr : s ≠ r) (hsq : s ≠ q)
    (hsA : s ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) :
    False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hA9' : A.card = 9 := hA9
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hSym : ∀ z w, Bare G z w → Bare G w z := by
    intro z w h; exact ⟨h.1.symm, fun ⟨t, hwt, hzt⟩ => h.2 ⟨t, hzt, hwt⟩⟩
  have hOtherGlobal (z : Fin 67) (hzH : z ∈ H) (hzp : z ≠ p) (hzr : z ≠ r) : bareDegree G z ≤ 9 := by
    have hc := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
    by_contra hn
    have hz10 : bareDegree G z = 10 := by omega
    exact rank_twelve_no_eight_nine_a_no_three_grade_tens c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hzH hz10 hpr hzp.symm hzr.symm hvH hvType.1 hvType.2
  have hq9 := hOtherGlobal q hqH hqp hqr
  have hs9 := hOtherGlobal s hsH hsp hsr
  have hP2 := rank_twelve_no_eight_nine_a_grade_ten_two_a_neighbors c hH hAlpha hSpokes hA9 hpH hp10 hvH hvType.1 hvType.2
  have hR2 := rank_twelve_no_eight_nine_a_grade_ten_two_a_neighbors c hH hAlpha hSpokes hA9 hrH hr10 hvH hvType.1 hvType.2
  let Np := A.filter (Bare G p)
  let Nr := A.filter (Bare G r)
  change 2 ≤ Np.card at hP2
  change 2 ≤ Nr.card at hR2
  obtain ⟨a, haNp⟩ := card_pos.mp (by omega : 0 < Np.card)
  obtain ⟨b, hbNr⟩ := card_pos.mp (by omega : 0 < Nr.card)
  have haA := (mem_filter.mp haNp).1
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  have hap := hSym p a (mem_filter.mp haNp).2
  have hbA := (mem_filter.mp hbNr).1
  have hbH := (mem_filter.mp hbA).1
  have hbType := (mem_filter.mp hbA).2
  have hbr := hSym r b (mem_filter.mp hbNr).2
  have hpA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hAsub : A ⊆ H := filter_subset _ _
  have hOut4 : (H \ A).card = 4 := by rw [card_sdiff_of_subset hAsub, hH, hA9']
  have hPairSub : ({p,r,q,s} : Finset (Fin 67)) ⊆ H \ A := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    . exact mem_sdiff.mpr ⟨hpH,hpA⟩
    . exact mem_sdiff.mpr ⟨hrH,hrA⟩
    . exact mem_sdiff.mpr ⟨hqH,hqA⟩
    . exact mem_sdiff.mpr ⟨hsH,hsA⟩
  have hPair4 : ({p,r,q,s} : Finset (Fin 67)).card = 4 := by
    simp [hpr, Ne.symm hqp, Ne.symm hsp, Ne.symm hqr, Ne.symm hsr, Ne.symm hsq]
  have hOut : H \ A = {p,r,q,s} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 haH haType.1 haType.2).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 haH haType.1 haType.2).2
  have hMain (x y : Fin 67) (hxH : x ∈ H) (hxp : x ≠ p) (hxr : x ≠ r) (hxA : x ∉ A)
      (hyH : y ∈ H) (hyp : y ≠ p) (hyr : y ≠ r) (hyx : y ≠ x) (hyA : y ∉ A)
      (hxyOut : H \ A = {p,r,x,y})
      (hx7 : spokes G H x = 7) (hx8 : bareDegree G x ≤ 8) (hxOne : bareContacts G H x ≤ 1)
      (hy9 : bareDegree G y ≤ 9) : False := by
    have hxa : x ≠ a := by intro he; subst x; omega
    have hxb : x ≠ b := by intro he; subst x; omega
    have hpx := rank_twelve_no_eight_low_high_degree_misses_p_with_a_neighbor c hH hAlpha hSpokes
      hpH hp10 haH haType.1 haType.2 hap hxH hxa hxOne
    have hrx := rank_twelve_no_eight_low_high_degree_misses_p_with_a_neighbor c hH hAlpha hSpokes
      hrH hr10 hbH hbType.1 hbType.2 hbr hxH hxb hxOne
    have hRem := rank_twelve_no_eight_nine_a_two_p_missed_exterior_remainder c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hpr hxH hxp hxr hxA hyH hyp hyr hyx hyA hpx hrx hvH hvType.1 hvType.2
    obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
      rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH haType.1 haType.2
    have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hap⟩,hpH⟩)
    have hxJ := rank_twelve_no_eight_p_a_terminal_selects_low_high_degree c hH hAlpha hSpokes
      hpH hp10 haH haType.1 haType.2 hap hJ hLocal hJ11 hWidth hKeep hRet hxH hxa hxOne
    have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes haH hJ hJ11 hRet
    have hForbid (z : Fin 67) (hzH : z ∈ H) (hzp : z ≠ p) (hz6 : spokes G H z ≤ 6) : z ∉ J := by
      intro hzJ
      have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,z} : Finset (Fin 67))) (t := J ∩ H)
        (f := fun t => 7 - spokes G H t)
        (by intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
            . exact mem_inter.mpr ⟨hpJ,hpH⟩
            . exact mem_inter.mpr ⟨hzJ,hzH⟩)
        (by intros; omega)
      simp [Ne.symm hzp, hp5] at hPair
      omega
    have hrJ : r ∉ J := hForbid r hrH hpr.symm (by omega)
    have hOther : ∀ z ∈ (J ∩ H).erase p, bareDegree G z ≤ 9 := by
      intro z hz
      have hzT := mem_of_mem_erase hz
      have hzp := (mem_erase.mp hz).1
      have hzr : z ≠ r := fun he => hrJ (he ▸ (mem_inter.mp hzT).1)
      exact hOtherGlobal z (mem_inter.mp hzT).2 hzp hzr
    have hyJ : y ∉ J := by
      by_cases hy6 : spokes G H y ≤ 6
      . exact hForbid y hyH hyp hy6
      . have hy7 : spokes G H y = 7 := by have := hSpokes y hyH; omega
        have hyNot9 : bareDegree G y ≠ 9 := by
          intro he; exact hyA (mem_filter.mpr ⟨hyH,he,hy7⟩)
        have hy8 : bareDegree G y ≤ 8 := by omega
        intro hyJ
        exact rank_twelve_no_eight_a_terminal_ten_and_two_eights_impossible c hJ hLocal hJ11 hWidth hRet hTotal
          hpH hpJ hp10 hxH hxJ hx8 hxp hyH hyJ hy8 hyp hyx hOther
    let C := J ∩ H
    let B := A \ (Np ∪ Nr)
    have hSupport : C ⊆ insert p (insert x A) := by
      intro z hz
      have hzJ := (mem_inter.mp hz).1
      have hzH := (mem_inter.mp hz).2
      by_cases hzA : z ∈ A
      . exact mem_insert_of_mem (mem_insert_of_mem hzA)
      . have hzOut : z ∈ H \ A := mem_sdiff.mpr ⟨hzH,hzA⟩
        rw [hxyOut] at hzOut
        simp only [mem_insert, mem_singleton] at hzOut
        rcases hzOut with rfl | rfl | rfl | rfl
        . simp
        . exact False.elim (hrJ hzJ)
        . simp
        . exact False.elim (hyJ hzJ)
    have hra : r ≠ a := by intro he; subst a; omega
    have hrCapJ := rank_twelve_no_eight_a_terminal_ten_and_eight_no_extra_excess c hJ hLocal hJ11 hWidth hRet hTotal
      hpH hpJ hp10 hxH hxJ hx8 hxp hOther hrJ hra
    have hrCap : bareContacts G C r ≤ 2 := (card_le_card (filter_subset_filter (Bare G r) inter_subset_left)).trans hrCapJ
    have hpZero : (C ∩ Np).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hzC := (mem_inter.mp hz).1
      have hzNp := (mem_inter.mp hz).2
      have hzJ := (mem_inter.mp hzC).1
      have hpz := (mem_filter.mp hzNp).2
      exact (hJ hpJ hzJ hpz.1.ne) hpz.1
    have hrGeneral : (C ∩ Nr).card ≤ 2 := by
      have hSub : C ∩ Nr ⊆ C.filter (Bare G r) := by
        intro z hz
        exact mem_filter.mpr ⟨(mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).2⟩
      have hc := card_le_card hSub
      change (C.filter (Bare G r)).card ≤ 2 at hrCap
      omega
    have hrAdj (hprBare : Bare G p r) : (C ∩ Nr).card ≤ 1 := by
      have hpNr : p ∉ Nr := by intro h; exact hpA (mem_filter.mp h).1
      have hpNot : p ∉ C ∩ Nr := by simp [hpNr]
      have hSub : insert p (C ∩ Nr) ⊆ C.filter (Bare G r) := by
        apply insert_subset (mem_filter.mpr ⟨mem_inter.mpr ⟨hpJ,hpH⟩,hSym p r hprBare⟩)
        intro z hz
        exact mem_filter.mpr ⟨(mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).2⟩
      have hc := card_le_card hSub
      rw [card_insert_of_notMem hpNot] at hc
      change (C.filter (Bare G r)).card ≤ 2 at hrCap
      omega
    have hCombined : (C ∩ B).card + (C ∩ Np).card + (C ∩ Nr).card ≤ 3 := by
      have hBC : (C ∩ B).card ≤ B.card := card_le_card inter_subset_right
      by_cases hprBare : Bare G p r
      . have hB2 : B.card ≤ 2 := hRem.1 hprBare
        have hr1 := hrAdj hprBare
        omega
      . have hB1 : B.card ≤ 1 := hRem.2 hprBare
        omega
    have hCap := two_exterior_terminal_support_general_cap A Np Nr C p x hSupport hCombined
    change C.card = 6 at hWidth
    omega
  have hLow := rank_twelve_no_eight_nine_a_two_p_forces_low_seven_spoke c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hqp hqr hqA hsH hsp hsr hsq hsA
  obtain ⟨x, hxSet, hx7, hx8, hxOne⟩ := hLow
  simp only [mem_insert, mem_singleton] at hxSet
  rcases hxSet with hEq | hEq
  . subst x
    exact hMain q s hqH hqp hqr hqA hsH hsp hsr hsq hsA hOut hx7 hx8 hxOne hs9
  . subst x
    have hOut' : H \ A = {p,r,s,q} := by
      rw [hOut]
      ext z
      simp only [mem_insert, mem_singleton]
      tauto
    exact hMain s q hsH hsp hsr hsA hqH hqp hqr hsq.symm hqA hOut' hx7 hx8 hxOne hq9

#print axioms rank_twelve_no_eight_nine_a_two_p_external_contradiction
end Erdos151.Order67
