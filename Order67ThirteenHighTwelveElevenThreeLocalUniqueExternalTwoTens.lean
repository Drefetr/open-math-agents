import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalANonlocal

/-! The four external highs contain at most two grade-ten vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_tens_at_most_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10) :
    (((H \ bareRow G u).erase u).filter (fun x => bareDegree G x = 10)).card ≤ 2 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨ huH, huB ⟩), hOutside]
  obtain ⟨ v, hv, hv9, hv7 ⟩ := rank_twelve_eleven_three_unique_hub_has_old_nine_seven
    c hH hAlpha hSpokes huH hu11 hu3 hUnique
  obtain ⟨ T, hT3, hInd, hSub, hKeep, hSum, hDelta ⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 (mem_inter.mp hv).2 (mem_filter.mp (mem_inter.mp hv).1).2 hv9 hv7
  let P := T.filter (fun x => bareDegree G x = 10)
  have hP : P.card ≤ 1 := by
    have hEach : ∀ x ∈ P, 2 ≤ 7 - spokes G H x := by
      intro x hx
      have hxT := (mem_filter.mp hx).1
      have hx10 := (mem_filter.mp hx).2
      have hxH := (mem_sdiff.mp (mem_of_mem_erase (hSub hxT))).1
      have hc := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
      have hn : spokes G H x ≠ 6 := fun he =>
        rank_twelve_eleven_three_unique_hub_external_triple_no_ten_six c hH hAlpha hSpokes
          huH hu11 hu3 hUnique hT3 hInd hSub hxT hx10 he
      omega
    have hSumP := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at hSumP
    have hDom := sum_le_sum_of_subset_of_nonneg (s := P) (t := T)
      (f := fun x => 7 - spokes G H x) (filter_subset _ _) (by intros; omega)
    omega
  have hWminus : (W \ T).card = 1 := by
    have hc := card_sdiff_add_card_inter W T
    have he : W ∩ T = T := inter_eq_right.mpr hSub
    rw [he, hT3, hW4] at hc
    omega
  have hSet : W.filter (fun x => bareDegree G x = 10) ⊆ P ∪ (W \ T) := by
    intro x hx
    have hxW := (mem_filter.mp hx).1
    have hx10 := (mem_filter.mp hx).2
    by_cases hxT : x ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨ hxT, hx10 ⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ hxW, hxT ⟩)
  have hc := card_le_card hSet
  have hUnion := card_union_le P (W \ T)
  change (W.filter (fun x => bareDegree G x = 10)).card ≤ 2
  omega

#print axioms rank_twelve_eleven_three_unique_hub_external_tens_at_most_two
end Erdos151.Order67
