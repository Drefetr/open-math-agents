import Order67ThirteenHighTwelveElevenThreeLocalNoAExternalTenFive

/-! Other external highs have grade at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_local_no_a_external_ten_five_other_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hw : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw5 : spokes G H w = 5)
    (hx : x ∈ ((H \ bareRow G u).erase u).erase w) : bareDegree G x ≤ 9 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hAll := rank_twelve_eleven_three_local_no_a_no_old_ten_external_ten_five_sees_others c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hw hw10 hw5
  have hxW := mem_of_mem_erase hx
  have hxw := ne_of_mem_erase hx
  have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
  have hxB := (mem_sdiff.mp (mem_of_mem_erase hxW)).2
  have hxu := ne_of_mem_erase hxW
  have hOld2 : bareContacts G S x = 2 := hCross.2 x hxW
  have hwx := hAll x hx
  have hWCap : bareContacts G W x ≤ 1 := by
    have hs : W.filter (Bare G x) ⊆ {w} := by
      intro y hy
      have hyW := (mem_filter.mp hy).1
      have hxy := (mem_filter.mp hy).2
      by_contra hn
      have hyw : y ≠ w := by simpa using hn
      have hwy := hAll y (mem_erase.mpr ⟨hyw, hyW⟩)
      exact hwx.2 ⟨y, hwy.1.symm, hxy.1.symm⟩
    have hh := card_le_card hs
    simp only [card_singleton] at hh
    exact hh
  have hOuter : bareContacts G (H \ B) x ≤ 1 := by
    have hs : (H \ B).filter (Bare G x) ⊆ W.filter (Bare G x) := by
      intro y hy
      have hyOut := (mem_filter.mp hy).1
      have hxy := (mem_filter.mp hy).2
      have hyu : y ≠ u := by
        intro he
        subst y
        exact hxB (mem_filter.mpr ⟨mem_univ _, ⟨hxy.1.symm, fun ⟨a, hua, hxa⟩ => hxy.2 ⟨a, hxa, hua⟩⟩⟩)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hyu, hyOut⟩, hxy⟩
    have hh := card_le_card hs
    change bareContacts G (H \ B) x ≤ bareContacts G W x at hh
    omega
  have hPart := bareContacts_partition (I := H) (H := B) (G := G) x
  have he : H ∩ B = S := inter_comm H B
  rw [he] at hPart
  have hHigh : bareContacts G H x ≤ 3 := by omega
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hCut2 := (bare_row_cut (G := G) (H := H) x).2
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
  change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
  have hxCap := hUnique x hxH hxu
  by_contra! hn
  have hx10 : bareDegree G x = 10 := by omega
  have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
  omega

#print axioms rank_twelve_eleven_three_local_no_a_external_ten_five_other_grade_le_nine
end Erdos151.Order67
