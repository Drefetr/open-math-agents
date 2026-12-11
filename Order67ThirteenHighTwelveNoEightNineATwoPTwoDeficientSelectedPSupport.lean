import Order67ThirteenHighTwelveNoEightNineATwoPTwoDSquare

/-! A terminal selecting P uses its five remaining high slots on A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_two_deficient_selected_p_support
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p r q s a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q ≤ 9) (hq6 : spokes G H q ≤ 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s ≤ 9) (hs6 : spokes G H s ≤ 6) (hqs : q ≠ s)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11) (hWidth : (J ∩ H).card = 6)
    (hRet : 5 ≤ bareContacts G (J \ H) a) (hpJ : p ∈ J) :
    (J ∩ H) \ {p} ⊆ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7) ∧
      (J ∩ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))).card = 5 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hpA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hqA : q ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hsA : s ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hpq : p ≠ q := by intro he; subst q; omega
  have hps : p ≠ s := by intro he; subst s; omega
  have hrq : r ≠ q := by intro he; subst q; omega
  have hrs : r ≠ s := by intro he; subst s; omega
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
  have hPair4 : ({p,r,q,s} : Finset (Fin 67)).card = 4 := by simp [hpr, hpq, hps, hrq, hrs, hqs]
  have hOut : H \ A = {p,r,q,s} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 haH ha9 ha7).2
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes haH hJ hJ11 hRet
  have hForbid (x : Fin 67) (hxH : x ∈ H) (hxp : x ≠ p) (hx6 : spokes G H x ≤ 6) : x ∉ J := by
    intro hxJ
    have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,x} : Finset (Fin 67))) (t := J ∩ H)
      (f := fun z => 7 - spokes G H z)
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
          . exact mem_inter.mpr ⟨hpJ, hpH⟩
          . exact mem_inter.mpr ⟨hxJ, hxH⟩)
      (by intros; omega)
    simp [Ne.symm hxp, hp5] at hPair
    omega
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 haH ha9 ha7).2
  have hrJ := hForbid r hrH hpr.symm (by omega)
  have hqJ := hForbid q hqH hpq.symm (by omega)
  have hsJ := hForbid s hsH hps.symm (by omega)
  have hSupport : (J ∩ H) \ {p} ⊆ A := by
    intro x hx
    have hxJ := (mem_inter.mp (mem_sdiff.mp hx).1).1
    have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
    by_contra hxA
    have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
    rw [hOut] at hxOut
    simp only [mem_insert, mem_singleton] at hxOut
    rcases hxOut with rfl | rfl | rfl | rfl
    . exact (mem_sdiff.mp hx).2 (mem_singleton_self _)
    . exact hrJ hxJ
    . exact hqJ hxJ
    . exact hsJ hxJ
  have hpT : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ, hpH⟩
  have hEq : J ∩ A = (J ∩ H) \ {p} := by
    ext x
    constructor
    . intro hx
      have hxA := (mem_inter.mp hx).2
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hx).1, hAsub hxA⟩,
        by intro he; have hxp := mem_singleton.mp he; subst x; exact hpA hxA⟩
    . intro hx
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, hSupport hx⟩
  constructor
  . exact hSupport
  . rw [hEq, sdiff_singleton_eq_erase, card_erase_of_mem hpT, hWidth]

#print axioms rank_twelve_no_eight_nine_a_two_p_two_deficient_selected_p_support
end Erdos151.Order67
