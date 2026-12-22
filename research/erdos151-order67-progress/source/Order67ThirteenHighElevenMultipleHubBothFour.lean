import Order67ThirteenHighElevenMultipleHubThreeFourImpossible
import Order67ThirteenHighElevenMultipleHubTwoSmallImpossible
import Order67ThirteenHighElevenMultipleHubTwoThree
import Order67ThirteenHighElevenMultipleHubCountTwo
/-! Any two eleven hubs both have four low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_eleven_two_grade_eleven_hubs_both_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hpq : p ≠ q) :
    (H.filter (fun x => bareDegree G x = 11)).card = 2 ∧
      spokes G H p = 4 ∧ spokes G H q = 4 := by
  let M := H.filter (fun x => bareDegree G x = 11)
  have hPair : ({p,q} : Finset (Fin 67)) ⊆ M := by simp [insert_subset_iff,M,hpH,hp11,hqH,hq11]
  have hMlow : 2 ≤ M.card := by
    have hh := card_le_card hPair
    simpa [hpq] using hh
  have hMhi := rank_eleven_grade_eleven_count_le_two c hH hAlpha hpH hp11
  change M.card ≤ 2 at hMhi
  have hM2 : M.card = 2 := by omega
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hpCap := rank_eleven_zero_eights_grade_eleven_spokes_le_four c hH hAlpha hZero hpH hp11
  have hqCap := rank_eleven_zero_eights_grade_eleven_spokes_le_four c hH hAlpha hZero hqH hq11
  have hp3 : 3 ≤ spokes G H p := by
    by_contra hn
    exact rank_eleven_two_hubs_small_impossible c hH hAlpha hM2 hpH hp11 (by omega) hqH hq11 hqCap hpq
  have hq3 : 3 ≤ spokes G H q := by
    by_contra hn
    exact rank_eleven_two_hubs_small_impossible c hH hAlpha hM2 hqH hq11 (by omega) hpH hp11 hpCap (Ne.symm hpq)
  have hp4 : spokes G H p = 4 := by
    by_contra hn
    have he : spokes G H p = 3 := by omega
    by_cases hqe : spokes G H q = 3
    · exact rank_eleven_two_three_spoke_hubs_impossible c hH hAlpha hM2 hpH hp11 he hqH hq11 hqe hpq
    · have hq4 : spokes G H q = 4 := by omega
      exact rank_eleven_two_hubs_three_four_impossible c hH hAlpha hM2 hpH hp11 he hqH hq11 hq4 hpq
  have hq4 : spokes G H q = 4 := by
    by_contra hn
    have he : spokes G H q = 3 := by omega
    exact rank_eleven_two_hubs_three_four_impossible c hH hAlpha hM2 hqH hq11 he hpH hp11 hp4 (Ne.symm hpq)
  exact ⟨hM2,hp4,hq4⟩
#print axioms rank_eleven_two_grade_eleven_hubs_both_four
end Erdos151.Order67
