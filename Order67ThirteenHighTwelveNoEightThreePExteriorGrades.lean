import Order67ThirteenHighTwelveNoEightThreePMaximumOmitted

/-! A maximum twelve forces the entire three-P exterior to grade at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_exterior_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {u x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (huT : u ∈ T) (huI : u ∉ I)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hSelected : I ∩ T = ∅)
    (hxU : x ∈ H \ T) : bareDegree G x ≤ 9 := by
  let U := H \ T
  let O := U \ I
  let N := U.filter (Bare G x)
  let S := I ∩ H
  have hxH := (mem_sdiff.mp hxU).1
  have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hxH
  by_contra! hLarge
  have hx10 : bareDegree G x = 10 := by omega
  have hx5 := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hxH hx10
  have hxI : x ∉ I := rank_twelve_three_p_no_selected_exterior_ten c hH hAlpha hSpokes
    hTH huT huI hCross hI hI12 hSelected hxU hx10
  have hO1 := rank_twelve_three_p_maximum_omitted_at_most_one c hH hAlpha hSpokes
    hTH huT huI hI hI12 hSelected hCross
  change O.card ≤ 1 at hO1
  have hxO : x ∈ O := mem_sdiff.mpr ⟨ hxU, hxI ⟩
  have hEq : ({x} : Finset (Fin 67)) = O :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hxO) (by simp; omega)
  have hNselected : N ⊆ I := by
    intro y hyN
    have hyU := (mem_filter.mp hyN).1
    have hxy := (mem_filter.mp hyN).2
    by_contra hyI
    have hyO : y ∈ O := mem_sdiff.mpr ⟨ hyU, hyI ⟩
    have hyMem : y ∈ ({x} : Finset (Fin 67)) := hEq.symm ▸ hyO
    have hyx : y = x := by simpa using hyMem
    exact hxy.1.ne hyx.symm
  have hPart := bareContacts_partition (G := G) (I := H) (H := T) x
  rw [inter_eq_right.mpr hTH] at hPart
  change bareContacts G U x + bareContacts G T x = bareContacts G H x at hPart
  have hCrossX := hCross x hxU
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hHigh : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext z
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hN3 : 3 ≤ N.card := by change 3 ≤ bareContacts G U x; omega
  have hNsub : N ⊆ S := by
    intro y hy
    exact mem_inter.mpr ⟨ hNselected hy, (mem_sdiff.mp (mem_filter.mp hy).1).1 ⟩
  have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 2 at hDelta
  have hNsum := sum_le_sum_of_subset_of_nonneg (s := N) (t := S)
    (f := fun z => 7 - spokes G H z) hNsub (by intros; omega)
  have hSym : ∀ z w, Bare G z w → Bare G w z := by
    intro z w h
    exact ⟨ h.1.symm, fun ⟨ t, hwt, hzt ⟩ => h.2 ⟨ t, hzt, hwt ⟩ ⟩
  have hEach : ∀ y ∈ N, 1 ≤ 7 - spokes G H y := by
    intro y hy
    have hyU := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2
    have hyI := hNselected hy
    have hyH := (mem_sdiff.mp hyU).1
    have hyCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hyH
    have hy9 : bareDegree G y ≤ 9 := by
      by_contra! hn
      have he : bareDegree G y = 10 := by omega
      exact (rank_twelve_three_p_no_selected_exterior_ten c hH hAlpha hSpokes
        hTH huT huI hCross hI hI12 hSelected hyU he) hyI
    have hxCont : 1 ≤ bareContacts G U y := by
      have hm : x ∈ U.filter (Bare G y) := mem_filter.mpr ⟨ hxU, hSym x y hxy ⟩
      exact card_pos.mpr ⟨ x, hm ⟩
    have hp := bareContacts_partition (G := G) (I := H) (H := T) y
    rw [inter_eq_right.mpr hTH] at hp
    change bareContacts G U y + bareContacts G T y = bareContacts G H y at hp
    have hc := hCross y hyU
    have hcy := (bare_row_cut (G := G) (H := H) y).1
    have he : bareContacts G H y = (bareRow G y ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext z
      simp only [mem_filter, mem_inter, mem_univ, true_and]
      tauto
    have hs := hSpokes y hyH
    omega
  have hNlower := sum_le_sum hEach
  simp only [sum_const, smul_eq_mul, mul_one] at hNlower
  omega

#print axioms rank_twelve_three_p_exterior_grade_le_nine
end Erdos151.Order67
