import Order67ThirteenHighTwelveNoEightATerminalPureNoLowGrade

/-! The exterior square with two P and two D cannot occur at nine A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_deficient_grade_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q ≤ 9) (hq6 : spokes G H q ≤ 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s ≤ 9) (hs6 : spokes G H s ≤ 6) (hqs : q ≠ s)
    : bareDegree G q = 9 ∧ bareDegree G s = 9 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Np := A.filter (Bare G p)
  let Nr := A.filter (Bare G r)
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hpqNe : p ≠ q := by intro he; subst q; omega
  have hpsNe : p ≠ s := by intro he; subst s; omega
  have hrqNe : r ≠ q := by intro he; subst q; omega
  have hrsNe : r ≠ s := by intro he; subst s; omega
  have hpA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hqA : q ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hsA : s ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hAsub : A ⊆ H := filter_subset _ _
  have hA9' : A.card = 9 := hA9
  have hOut4 : (H \ A).card = 4 := by rw [card_sdiff_of_subset hAsub, hH, hA9']
  have hPairSub : ({p,r,q,s} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    . exact mem_sdiff.mpr ⟨hpH, hpA⟩
    . exact mem_sdiff.mpr ⟨hrH, hrA⟩
    . exact mem_sdiff.mpr ⟨hqH, hqA⟩
    . exact mem_sdiff.mpr ⟨hsH, hsA⟩
  have hPair4 : ({p,r,q,s} : Finset (Fin 67)).card = 4 := by
    simp [hpr, hpqNe, hpsNe, hrqNe, hrsNe, hqs]
  have hOut : H \ A = {p,r,q,s} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  have hContacts := rank_twelve_no_eight_nine_a_two_p_deficient_a_contact_lower c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs
  have hGrade (x : Fin 67) (hx : x ∈ ({q,s} : Finset (Fin 67)))
      (hxH : x ∈ H) (hx9 : bareDegree G x ≤ 9) (hx6 : spokes G H x ≤ 6) : bareDegree G x = 9 := by
    by_contra hn
    have hx8 : bareDegree G x ≤ 8 := by omega
    have hAx := (hContacts x hx).1
    change 1 ≤ (A.filter (Bare G x)).card at hAx
    obtain ⟨a, haN⟩ := card_pos.mp (by omega : 0 < (A.filter (Bare G x)).card)
    have haA := (mem_filter.mp haN).1
    have haH := (mem_filter.mp haA).1
    have haType := (mem_filter.mp haA).2
    have hax := hSym x a (mem_filter.mp haN).2
    obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
      rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH haType.1 haType.2
    have hxJ : x ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hax⟩, hxH⟩)
    have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes haH hJ hJ11 hRet
    have hForbid (u : Fin 67) (huH : u ∈ H) (hu10 : bareDegree G u = 10) : u ∉ J := by
      intro huJ
      have hux : u ≠ x := by intro he; subst x; omega
      have hu5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes huH hu10 haH haType.1 haType.2).2
      have hPair := sum_le_sum_of_subset_of_nonneg (s := ({u,x} : Finset (Fin 67))) (t := J ∩ H)
        (f := fun z => 7 - spokes G H z)
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
            . exact mem_inter.mpr ⟨huJ, huH⟩
            . exact mem_inter.mpr ⟨hxJ, hxH⟩)
        (by intros; omega)
      simp [hux, hu5] at hPair
      omega
    have hpJ := hForbid p hpH hp10
    have hrJ := hForbid r hrH hr10
    have hPure : ∀ z ∈ J ∩ H, bareDegree G z ≤ 9 := by
      intro z hz
      have hzJ := (mem_inter.mp hz).1
      have hzH := (mem_inter.mp hz).2
      by_cases hzA : z ∈ A
      . have ht := (mem_filter.mp hzA).2.1; omega
      . have hzOut : z ∈ H \ A := mem_sdiff.mpr ⟨hzH, hzA⟩
        rw [hOut] at hzOut
        simp only [mem_insert, mem_singleton] at hzOut
        rcases hzOut with rfl | rfl | rfl | rfl
        . exact False.elim (hpJ hzJ)
        . exact False.elim (hrJ hzJ)
        . exact hq9
        . exact hs9
    exact rank_twelve_no_eight_a_terminal_pure_no_low_grade c haH hJ hLocal hJ11 hWidth hRet hTotal hPure hxH hxJ hx8
  exact ⟨hGrade q (by simp) hqH hq9 hq6, hGrade s (by simp) hsH hs9 hs6⟩

#print axioms rank_twelve_no_eight_nine_a_two_p_deficient_grade_nine
end Erdos151.Order67
