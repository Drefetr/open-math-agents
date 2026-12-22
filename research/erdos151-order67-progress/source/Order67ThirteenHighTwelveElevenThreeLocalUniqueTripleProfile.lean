import Order67ThirteenHighTwelveElevenThreeLocalUniqueTripleNoD

/-! Exact grade and spoke restrictions in a retained external triple. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_triple_profile
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hGrade : 28 ≤ ∑ x ∈ T, bareDegree G x)
    (hDelta : (∑ x ∈ T, (7 - spokes G H x)) ≤ 3) :
    (∑ x ∈ T, bareDegree G x) = 28 ∧
    (∃ q ∈ T, bareDegree G q = 10 ∧ (spokes G H q = 4 ∨ spokes G H q = 5)) ∧
    (∃ a ∈ T, bareDegree G a = 9 ∧ spokes G H a = 7) := by
  have hCap : ∀ x ∈ T, bareDegree G x ≤ 10 := by
    intro x hx
    have hxW := hSub hx
    exact hUnique x (mem_sdiff.mp (mem_of_mem_erase hxW)).1 (ne_of_mem_erase hxW)
  have hSp : ∀ x ∈ T, spokes G H x ≤ 7 := by
    intro x hx
    exact hSpokes x (mem_sdiff.mp (mem_of_mem_erase (hSub hx))).1
  have hTen : ∀ x ∈ T, bareDegree G x = 10 → spokes G H x ≤ 5 := by
    intro x hx hx10
    have hxH := (mem_sdiff.mp (mem_of_mem_erase (hSub hx))).1
    have hc := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
    have hn : spokes G H x ≠ 6 := fun he =>
      rank_twelve_eleven_three_unique_hub_external_triple_no_ten_six c hH hAlpha hSpokes
        huH hu11 hu3 hUnique hT3 hInd hSub hx hx10 he
    omega
  have hEach : ∀ x ∈ T, 2 * bareDegree G x ≤ 18 + (7 - spokes G H x) := by
    intro x hx
    have hc := hCap x hx
    have hs := hSp x hx
    by_cases he : bareDegree G x = 10
    · have ht := hTen x hx he
      omega
    · omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hT3] at hSum
  have hExact : (∑ x ∈ T, bareDegree G x) = 28 := by omega
  have hSome : ∃ q ∈ T, bareDegree G q = 10 := by
    by_contra hn
    push Not at hn
    have hEach9 : ∀ x ∈ T, bareDegree G x ≤ 9 := by
      intro x hx
      have hc := hCap x hx
      have hne := hn x hx
      omega
    have hh := sum_le_sum hEach9
    rw [sum_const, smul_eq_mul, hT3] at hh
    omega
  obtain ⟨ q, hq, hq10 ⟩ := hSome
  have hqLow := single_le_sum (s := T) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hq
  have hqSp := hSp q hq
  have hqHigh := hTen q hq hq10
  have hA : ∃ a ∈ T, bareDegree G a = 9 ∧ spokes G H a = 7 := by
    by_contra hn
    push Not at hn
    have hEachNoA : ∀ x ∈ T, bareDegree G x ≤ 8 + (7 - spokes G H x) := by
      intro x hx
      have hc := hCap x hx
      have hs := hSp x hx
      have hne := hn x hx
      by_cases he : bareDegree G x = 10
      · have ht := hTen x hx he
        omega
      · omega
    have hh := sum_le_sum hEachNoA
    rw [sum_add_distrib, sum_const, smul_eq_mul, hT3] at hh
    omega
  refine ⟨ hExact, ⟨ q, hq, hq10, ?_ ⟩, hA ⟩
  omega

#print axioms rank_twelve_eleven_three_unique_hub_external_triple_profile
end Erdos151.Order67
