import Order67ThirteenHighElevenUniqueThreeSpokeHubProfile
import Order67ThirteenHighElevenZeroUniqueThreeNoAOldTenImpossible
import Order67ThirteenHighElevenZeroUniqueThreeNoAExteriorNoA

/-! The remaining unique three-spoke configuration after excluding all nine-seven and grade-ten highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_unique_three_spoke_hub_residual
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    let S := H.filter (Bare G p)
    let W := H \ insert p S
    (∀ x ∈ H, x ≠ p → bareDegree G x ≤ 9) ∧
      (∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7) ∧
      (∀ x ∈ S, (bareDegree G x = 8 ∧ spokes G H x = 7) ∨
        (bareDegree G x = 9 ∧ spokes G H x = 6)) ∧
      (S.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card = 4 ∧
      (S.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 4 ∧
      ∀ w ∈ W, bareContacts G S w = 2 := by
  intro S W
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hNoA : ∀ x ∈ S, bareDegree G x = 9 → spokes G H x ≠ 7 :=
    fun x hx hx9 hx7 => rank_eleven_zero_unique_three_no_old_A
      c hH hAlpha hZero hpH hp11 hp3 hUnique hx hx9 hx7
  have hNoTen : ∀ x ∈ S, bareDegree G x ≠ 10 :=
    fun x hx => rank_eleven_zero_unique_three_no_A_no_old_ten c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA hx
  have hExt := rank_eleven_zero_unique_three_no_A_no_old_ten_exterior_grade_le_nine
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA hNoTen
  have hGrade : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 9 := by
    intro x hx hxp
    by_cases hs : x ∈ S
    · have := hUnique x hx hxp
      have := hNoTen x hs
      omega
    · exact hExt x (mem_sdiff.mpr ⟨hx,fun h => (mem_insert.mp h).elim hxp hs⟩)
  have hNoAny := rank_eleven_zero_unique_three_no_A_anywhere
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA hNoTen
  obtain ⟨_,_,hTypes⟩ := rank_eleven_zero_unique_three_no_old_A_profile
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA
  obtain ⟨hT,hL⟩ := rank_eleven_zero_unique_three_no_old_A_no_ten_count
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA hNoTen
  refine ⟨hGrade,hNoAny,?_,hL,hT,
    rank_eleven_zero_unique_three_no_old_A_columns c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA⟩
  intro x hx
  rcases hTypes x hx with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hNoTen x hx h.1).elim

#check rank_eleven_unique_three_spoke_hub_residual
#print axioms rank_eleven_unique_three_spoke_hub_residual
end Erdos151.Order67
