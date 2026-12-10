import Order67ThirteenHighTwelveElevenThreeLocalNoALeafTenTight

/-! An independent external quartet has grade at most eight. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_independent_external_grade_le_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hWInd : G.IsIndepSet (↑(((H \ bareRow G u).erase u) : Finset (Fin 67)) : Set (Fin 67)))
    (hx : x ∈ (H \ bareRow G u).erase u) : bareDegree G x ≤ 8 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hWGrade : ∀ x ∈ W, bareDegree G x ≤ 8 := by
    intro x hxW
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
    have hxB := (mem_sdiff.mp (mem_of_mem_erase hxW)).2
    have hxu := ne_of_mem_erase hxW
    have hSub : H.filter (Bare G x) ⊆ S.filter (Bare G x) := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hxy := (mem_filter.mp hy).2
      have hyu : y ≠ u := by
        intro he
        subst y
        exact hxB (mem_filter.mpr ⟨mem_univ _, ⟨hxy.1.symm, fun ⟨z, huz, hxz⟩ => hxy.2 ⟨z, hxz, huz⟩⟩⟩)
      have hyB : y ∈ B := by
        by_contra hn
        have hyW : y ∈ W := mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hn⟩⟩
        exact hWInd hxW hyW hxy.1.ne hxy.1
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hyB, hyH⟩, hxy⟩
    have hHigh2 := card_le_card hSub
    change bareContacts G H x ≤ bareContacts G S x at hHigh2
    have hOld2 : bareContacts G S x = 2 := hCross.2 x hxW
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    have hCut2 := (bare_row_cut (G := G) (H := H) x).2
    change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
    change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
    have hGrade := rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_external_grade_le_nine c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hxW
    have hsCap := hSpokes x hxH
    by_contra! hn
    have hx9 : bareDegree G x = 9 := by omega
    have hx7 : spokes G H x = 7 := by omega
    exact rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_nine_seven c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hxW hx9 hx7
  exact hWGrade x hx

#print axioms rank_twelve_eleven_three_unique_hub_no_a_independent_external_grade_le_eight
end Erdos151.Order67
