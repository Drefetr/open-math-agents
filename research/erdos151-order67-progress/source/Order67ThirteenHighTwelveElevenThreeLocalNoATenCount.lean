import Order67ThirteenHighTwelveElevenThreeLocalNoAExternalCap

/-! A grade-ten old spoke leaves at most two grade-ten highs overall. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_local_no_a_ten_spoke_at_most_two_tens
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10) :
    (H.filter fun x => bareDegree G x = 10).card ≤ 2 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let D := H.filter fun x => bareDegree G x = 10
  have hSat := rank_twelve_eleven_three_local_row_without_nine_seven_saturates c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  change (∑ x ∈ S, (7 - spokes G H x)) = 4 ∧ _ at hSat
  have hSub : D ⊆ S := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hx10 := (mem_filter.mp hx).2
    have hxu : x ≠ u := by intro he; subst x; omega
    have hxB : x ∈ B := by
      by_contra hn
      have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hn⟩⟩
      have hh := rank_twelve_eleven_three_local_no_a_ten_spoke_external_grade_cap c hH hAlpha hSpokes
        huH hu11 hu3 hNoA hs hs10 hxW
      omega
    exact mem_inter.mpr ⟨hxB, hxH⟩
  have hEach : ∀ x ∈ S, (if x ∈ D then 2 else 0) ≤ 7 - spokes G H x := by
    intro x hx
    by_cases hxD : x ∈ D
    · have hx10 := (mem_filter.mp hxD).2
      have hxEq := hSat.2.1 x hx
      have hsCap := hSpokes x (mem_inter.mp hx).2
      simp only [hxD, ite_true]
      omega
    · simp [hxD]
  have hh := sum_le_sum hEach
  rw [← sum_filter] at hh
  simp only [sum_const, smul_eq_mul] at hh
  have hFilter : S.filter (· ∈ D) = D := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hSub h, h⟩⟩
  rw [hFilter, hSat.1] at hh
  change D.card ≤ 2
  omega

#print axioms rank_twelve_eleven_three_local_no_a_ten_spoke_at_most_two_tens
end Erdos151.Order67
