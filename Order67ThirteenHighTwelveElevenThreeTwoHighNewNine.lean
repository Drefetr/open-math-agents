import Order67ThirteenHighTwelveElevenThreeTwoHighNewSeesOmitted

/-! The two new highs both have profile (9,7). -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_two_high_new_highs_are_nine_seven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u) :
    bareDegree G q = 9 ∧ spokes G H q = 7 := by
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
  have hSub : O ⊆ H.filter (Bare G q) := by
    intro y hyO
    have hyW := (mem_sdiff.mp hyO).1
    have hyJ := (mem_sdiff.mp hyO).2
    have hyH := (mem_sdiff.mp (mem_of_mem_erase hyW)).1
    have hqy := rank_twelve_eleven_three_two_high_new_high_sees_omitted c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hqJ hqH hqB hyW hyJ
    exact mem_filter.mpr ⟨hyH, hqy⟩
  have hTwo := card_le_card hSub
  rw [hO2] at hTwo
  change 2 ≤ bareContacts G H q at hTwo
  have hq7 := hSat.2.2.2 q (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hqH
  have hq9 : bareDegree G q ≤ 9 := by
    by_contra! hn
    by_cases he : bareDegree G q = 11
    · have hh := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hqH he
      omega
    · have he10 : bareDegree G q = 10 := by omega
      have hh := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hqH he10
      omega
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  have hCut2 := (bare_row_cut (G := G) (H := H) q).2
  change (bareRow G q ∩ H).card + spokes G H q = bareDegree G q at hCut
  change (bareRow G q ∩ H).card = bareContacts G H q at hCut2
  constructor <;> omega

#print axioms rank_twelve_eleven_three_two_high_new_highs_are_nine_seven
end Erdos151.Order67