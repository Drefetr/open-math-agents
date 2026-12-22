import Order67ThirteenHighTwelveElevenThreeLocalNoANoExternalR

/-! All external highs have grade at most nine in the no-A branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_external_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hwW : w ∈ (H \ bareRow G u).erase u) : bareDegree G w ≤ 9 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
  have hwu := ne_of_mem_erase hwW
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hOld2 : bareContacts G S w = 2 := hCross.2 w hwW
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hh
    omega
  have hOutside : (H \ B).card = 5 := by
    have hh := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hh
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hOuter : bareContacts G (H \ B) w ≤ 3 := by
    have hs : (H \ B).filter (Bare G w) ⊆ W.erase w := by
      intro y hy
      have hyOut := (mem_filter.mp hy).1
      have hwy := (mem_filter.mp hy).2
      have hyu : y ≠ u := by
        intro he
        subst y
        exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwy.1.symm, fun ⟨a, hua, hwa⟩ => hwy.2 ⟨a, hwa, hua⟩⟩⟩)
      exact mem_erase.mpr ⟨Ne.symm hwy.1.ne, mem_erase.mpr ⟨hyu, hyOut⟩⟩
    have hh := card_le_card hs
    rw [card_erase_of_mem hwW, hW4] at hh
    change bareContacts G (H \ B) w ≤ 3 at hh
    exact hh
  have hPart := bareContacts_partition (I := H) (H := B) (G := G) w
  have he : H ∩ B = S := inter_comm H B
  rw [he] at hPart
  have hHigh : bareContacts G H w ≤ 5 := by omega
  have hCut := (bare_row_cut (G := G) (H := H) w).1
  have hCut2 := (bare_row_cut (G := G) (H := H) w).2
  change (bareRow G w ∩ H).card + spokes G H w = bareDegree G w at hCut
  change (bareRow G w ∩ H).card = bareContacts G H w at hCut2
  have hwCap := hUnique w hwH hwu
  by_contra! hn
  have hw10 : bareDegree G w = 10 := by omega
  have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hwH hw10
  have hn6 : spokes G H w ≠ 6 := fun hs =>
    rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_ten_six c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hwW hw10 hs
  have hn5 : spokes G H w ≠ 5 := fun hs =>
    rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_ten_five c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hwW hw10 hs
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_external_grade_le_nine
end Erdos151.Order67
