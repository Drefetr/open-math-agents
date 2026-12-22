import Order67ThirteenHighTwelveElevenThreeTwoHighTwoLargeMisses

/-! Two large omissions leave each selected new high with grade seven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_two_high_two_large_new_high_grade_seven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwGrade : 10 ≤ bareDegree G w)
    (hxW : x ∈ (H \ bareRow G u).erase u) (hxGrade : 10 ≤ bareDegree G x)
    (hwx : w ≠ x) : bareDegree G q = 7 := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let O := W \ J
  let N := (J ∩ H) \ B
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have huJ := omitted_of_positive_low_contacts (H := H) hJ (by
    have hh := hSat.2.2.1
    omega : 0 < bareContacts G (J \ H) u)
  have hN2 : N.card = 2 := rank_twelve_eleven_three_successor_selects_exactly_two_new_highs c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : (B ∩ H).card = 8 := hSat.1
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hWN : W ∩ J = N := by
    ext y
    simp only [W, N, mem_inter, mem_erase, mem_sdiff]
    constructor
    · rintro ⟨⟨_, hyH, hyB⟩, hyJ⟩
      exact ⟨⟨hyJ, hyH⟩, hyB⟩
    · rintro ⟨⟨hyJ, hyH⟩, hyB⟩
      exact ⟨⟨fun he => huJ (he ▸ hyJ), hyH, hyB⟩, hyJ⟩
  have hO2 : O.card = 2 := by
    have hc := card_sdiff_add_card_inter W J
    change O.card + (W ∩ J).card = W.card at hc
    rw [hWN, hN2, hW4] at hc
    omega
  have hLargeNotJ (v : Fin 67) (hvW : v ∈ W) (hvGrade : 10 ≤ bareDegree G v) : v ∉ J := by
    intro hvJ
    have hvH := (mem_sdiff.mp (mem_of_mem_erase hvW)).1
    have hv7 := hSat.2.2.2 v (mem_inter.mpr ⟨hvJ, hvH⟩)
    have hvCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hvH
    by_cases he : bareDegree G v = 11
    · have hh := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hvH he
      omega
    · have he10 : bareDegree G v = 10 := by omega
      have hh := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hvH he10
      omega
  have hwO : w ∈ O := mem_sdiff.mpr ⟨hwW, hLargeNotJ w hwW hwGrade⟩
  have hxO : x ∈ O := mem_sdiff.mpr ⟨hxW, hLargeNotJ x hxW hxGrade⟩
  have hPairSub : ({w,x} : Finset (Fin 67)) ⊆ O := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hPair : O = {w,x} := by
    apply (eq_of_subset_of_card_le hPairSub ?_).symm
    simp [hwx, hO2]
  have hMissW := rank_twelve_eleven_three_two_high_two_large_new_high_misses_first c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hqJ hqH hqB hwW hwGrade hxW hxGrade hwx
  have hMissX := rank_twelve_eleven_three_two_high_two_large_new_high_misses_first c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hqJ hqH hqB hxW hxGrade hwW hwGrade hwx.symm
  have hNoHigh : bareContacts G H q = 0 := by
    change (H.filter (Bare G q)).card = 0
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hyH hqy
    by_cases hyB : y ∈ B
    · have hyS : y ∈ B ∩ H := mem_inter.mpr ⟨hyB, hyH⟩
      exact hJ hqJ (hSat.2.1 hyS) hqy.1.ne hqy.1
    · by_cases hyJ : y ∈ J
      · exact hJ hqJ hyJ hqy.1.ne hqy.1
      · have hyu : y ≠ u := fun he => by
          subst y
          exact hqB (mem_filter.mpr ⟨mem_univ _, ⟨hqy.1.symm, fun ⟨a, hua, hqa⟩ => hqy.2 ⟨a, hqa, hua⟩⟩⟩)
        have hyO : y ∈ O := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyB⟩⟩, hyJ⟩
        rw [hPair] at hyO
        simp only [mem_insert, mem_singleton] at hyO
        rcases hyO with rfl | rfl
        · exact hMissW hqy.1.symm
        · exact hMissX hqy.1.symm
  have hq7 := hSat.2.2.2 q (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  have hCut2 := (bare_row_cut (G := G) (H := H) q).2
  change (bareRow G q ∩ H).card + spokes G H q = bareDegree G q at hCut
  change (bareRow G q ∩ H).card = bareContacts G H q at hCut2
  omega

#print axioms rank_twelve_eleven_three_two_high_two_large_new_high_grade_seven
end Erdos151.Order67
