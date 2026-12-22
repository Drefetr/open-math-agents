import Order67ThirteenHighTwelveElevenThreeTwoHighOldEight

/-! Both new highs see both omitted external highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_two_high_new_high_sees_omitted
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hyW : y ∈ (H \ bareRow G u).erase u) (hyJ : y ∉ J) : Bare G q y := by
  let B := bareRow G u
  let S := B ∩ H
  let N := (J ∩ H) \ B
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hN2 : N.card = 2 := rank_twelve_eleven_three_successor_selects_exactly_two_new_highs c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hqN : q ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ, hqH⟩, hqB⟩
  have hyH := (mem_sdiff.mp (mem_of_mem_erase hyW)).1
  have hyu := ne_of_mem_erase hyW
  have hSelected := rank_twelve_eleven_three_omitted_external_two_selected_contacts c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hyH hyu hyJ
  have hSub : (J ∩ H).filter (Bare G y) ⊆ N := by
    intro z hz
    have hzJH := (mem_filter.mp hz).1
    have hyz := (mem_filter.mp hz).2
    by_contra hn
    have hzB : z ∈ B := by
      by_contra hzB
      exact hn (mem_sdiff.mpr ⟨hzJH, hzB⟩)
    have hzS : z ∈ S := mem_inter.mpr ⟨hzB, (mem_inter.mp hzJH).2⟩
    have hzProfile := rank_twelve_eleven_three_two_high_old_highs_are_eight_seven c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hzS
    have huz := (mem_filter.mp hzB).2
    have hzu : Bare G z u := ⟨huz.1.symm, fun ⟨a, hza, hua⟩ => huz.2 ⟨a, hua, hza⟩⟩
    have hzy : Bare G z y := ⟨hyz.1.symm, fun ⟨a, hza, hya⟩ => hyz.2 ⟨a, hya, hza⟩⟩
    have hTwo : 2 ≤ bareContacts G H z := by
      have hs : ({u,y} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mem_filter.mpr ⟨huH, hzu⟩
        · exact mem_filter.mpr ⟨hyH, hzy⟩
      have hh := card_le_card hs
      simp [hyu.symm] at hh
      exact hh
    have hCut := (bare_row_cut (G := G) (H := H) z).1
    have hCut2 := (bare_row_cut (G := G) (H := H) z).2
    change (bareRow G z ∩ H).card + spokes G H z = bareDegree G z at hCut
    change (bareRow G z ∩ H).card = bareContacts G H z at hCut2
    omega
  have hCard := card_le_card hSub
  change 2 ≤ ((J ∩ H).filter (Bare G y)).card at hSelected
  have heq : (J ∩ H).filter (Bare G y) = N := eq_of_subset_of_card_le hSub (by omega)
  have hyq : Bare G y q := (mem_filter.mp (heq.symm ▸ hqN)).2
  exact ⟨hyq.1.symm, fun ⟨a, hqa, hya⟩ => hyq.2 ⟨a, hya, hqa⟩⟩

#print axioms rank_twelve_eleven_three_two_high_new_high_sees_omitted
end Erdos151.Order67
