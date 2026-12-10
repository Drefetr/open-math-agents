import Order67ThirteenHighTwelveElevenThreeTwoHighLargeGradeEleven

/-! Grade-eight selected highs are bare to the other omitted external. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_two_high_new_grade_eight_bare_other_omission
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u) (hq8 : bareDegree G q = 8)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwGrade : 10 ≤ bareDegree G w)
    (hxW : x ∈ (H \ bareRow G u).erase u) (hxJ : x ∉ J) (hxw : x ≠ w) :
    Bare G q x := by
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
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwJ : w ∉ J := by
    intro hwJ
    have hw7 := hSat.2.2.2 w (mem_inter.mpr ⟨hwJ, hwH⟩)
    have hwCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
    by_cases he : bareDegree G w = 11
    · have hh := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hwH he
      omega
    · have he10 : bareDegree G w = 10 := by omega
      have hh := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hwH he10
      omega
  have hwO : w ∈ O := mem_sdiff.mpr ⟨hwW, hwJ⟩
  have hOErase : (O.erase w).card = 1 := by rw [card_erase_of_mem hwO, hO2]
  have hwNot := rank_twelve_eleven_three_two_high_large_omission_misses_new_high_bare c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hqJ hqH hqB hwW hwGrade
  have hSub : H.filter (Bare G q) ⊆ O.erase w := by
    intro y hy
    have hyH := (mem_filter.mp hy).1
    have hqy := (mem_filter.mp hy).2
    have hyw : y ≠ w := by
      intro he
      subst y
      exact hwNot ⟨hqy.1.symm, fun ⟨a, hwa, hqa⟩ => hqy.2 ⟨a, hqa, hwa⟩⟩
    have hyB : y ∉ B := by
      intro hyB
      exact hJ hqJ (hSat.2.1 (mem_inter.mpr ⟨hyB, hyH⟩)) hqy.1.ne hqy.1
    have hyJ : y ∉ J := fun hyJ => hJ hqJ hyJ hqy.1.ne hqy.1
    have hyu : y ≠ u := by
      intro he
      subst y
      exact hqB (mem_filter.mpr ⟨mem_univ _, ⟨hqy.1.symm, fun ⟨a, hua, hqa⟩ => hqy.2 ⟨a, hqa, hua⟩⟩⟩)
    exact mem_erase.mpr ⟨hyw, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyB⟩⟩, hyJ⟩⟩
  have hq7 := hSat.2.2.2 q (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  have hCut2 := (bare_row_cut (G := G) (H := H) q).2
  change (bareRow G q ∩ H).card + spokes G H q = bareDegree G q at hCut
  change (bareRow G q ∩ H).card = bareContacts G H q at hCut2
  have hOne : (H.filter (Bare G q)).card = 1 := by
    change bareContacts G H q = 1
    omega
  have heq : H.filter (Bare G q) = O.erase w := eq_of_subset_of_card_le hSub (by omega)
  have hxO : x ∈ O.erase w := mem_erase.mpr ⟨hxw, mem_sdiff.mpr ⟨hxW, hxJ⟩⟩
  exact (mem_filter.mp (heq.symm ▸ hxO)).2

#print axioms rank_twelve_eleven_three_two_high_new_grade_eight_bare_other_omission
end Erdos151.Order67