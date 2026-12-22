import Order67ThirteenHighElevenZeroUniqueGradeElevenSpokeCap
import Order67ThirteenHighElevenZeroUniqueThreeOldAImpossible
import Order67ThirteenHighElevenZeroUniqueThreeNoAExteriorNoD

/-! The remaining row and exterior at a unique three-spoke grade-eleven hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_unique_three_spoke_hub_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    let S := H.filter (Bare G p)
    let W := H \ insert p S
    (∑ x ∈ S, (7 - spokes G H x)) = 4 ∧
      (∑ x ∈ S, bareDegree G x) = 68 ∧
      (∀ x ∈ S, (bareDegree G x = 8 ∧ spokes G H x = 7) ∨
        (bareDegree G x = 9 ∧ spokes G H x = 6) ∨
        (bareDegree G x = 10 ∧ spokes G H x = 5)) ∧
      (∀ w ∈ W, bareContacts G S w = 2) ∧
      ∀ w ∈ W, bareDegree G w = 10 → spokes G H w ≠ 6 := by
  intro S W
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hNoA : ∀ a ∈ S, bareDegree G a = 9 → spokes G H a ≠ 7 :=
    fun a ha ha9 ha7 => rank_eleven_zero_unique_three_no_old_A
      c hH hAlpha hZero hpH hp11 hp3 hUnique ha ha9 ha7
  obtain ⟨hDef,hSum,hTypes⟩ := rank_eleven_zero_unique_three_no_old_A_profile
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA
  exact ⟨hDef,hSum,hTypes,
    rank_eleven_zero_unique_three_no_old_A_columns c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA,
    fun _ hw hb => rank_eleven_zero_unique_three_no_old_A_no_exterior_D
      c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA hw hb⟩

#check rank_eleven_unique_three_spoke_hub_profile
#print axioms rank_eleven_unique_three_spoke_hub_profile
end Erdos151.Order67
