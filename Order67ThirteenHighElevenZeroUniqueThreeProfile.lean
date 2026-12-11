import Order67ThirteenHighElevenZeroUniqueGradeElevenSpokeCap
import Order67ThirteenHighElevenZeroUniqueThreeATripleProfile
import Order67ThirteenHighElevenZeroUniqueThreeOldA
import Order67ThirteenHighElevenZeroUniqueThreeNoAColumns

/-! Graph-derived split at the unique grade-eleven hub with three low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_unique_three_spoke_hub_split
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    let S := H.filter (Bare G p)
    let W := H \ insert p S
    ((∀ s ∈ S, bareDegree G s ≤ 9) ∧
      ∃ U ⊆ W, G.IsIndepSet U ∧ U.card = 3 ∧
        ∃ q ∈ U, bareDegree G q = 10 ∧ 4 ≤ spokes G H q ∧ spokes G H q ≤ 5 ∧
          (∀ x ∈ U.erase q, bareDegree G x = 9) ∧ ∃ x ∈ U.erase q, spokes G H x = 7) ∨
    ((∀ w ∈ W, bareContacts G S w = 2) ∧
      (∑ x ∈ S, (7 - spokes G H x)) = 4 ∧
      (∑ x ∈ S, bareDegree G x) = 68 ∧
      ∀ x ∈ S, (bareDegree G x = 8 ∧ spokes G H x = 7) ∨
        (bareDegree G x = 9 ∧ spokes G H x = 6) ∨
        (bareDegree G x = 10 ∧ spokes G H x = 5)) := by
  intro S W
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  by_cases hA : ∃ a ∈ S, bareDegree G a = 9 ∧ spokes G H a = 7
  · obtain ⟨a,ha,ha9,ha7⟩ := hA
    refine Or.inl ⟨?_,rank_eleven_zero_unique_three_old_A_exterior_profile
      c hH hAlpha hZero hpH hp11 hp3 hUnique ha ha9 ha7⟩
    intro s hs
    obtain ⟨hsH,hps⟩ := mem_filter.mp hs
    have hCap := hUnique s hsH hps.1.ne.symm
    by_contra! hn
    exact rank_eleven_zero_unique_three_old_A_no_old_ten
      c hH hAlpha hZero hpH hp11 hp3 hUnique ha ha9 ha7 hs (by omega)
  · have hNoA : ∀ s ∈ S, bareDegree G s = 9 → spokes G H s ≠ 7 :=
      fun s hs hs9 hs7 => hA ⟨s,hs,hs9,hs7⟩
    exact Or.inr ⟨rank_eleven_zero_unique_three_no_old_A_columns
      c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA,
      rank_eleven_zero_unique_three_no_old_A_profile
        c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA⟩

#check rank_eleven_unique_three_spoke_hub_split
#print axioms rank_eleven_unique_three_spoke_hub_split
end Erdos151.Order67
