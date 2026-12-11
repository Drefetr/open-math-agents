import Order67ThirteenHighTwelveNoEightEightAStarImpossible
import Order67ThirteenHighTwelveNoEightAllNineEightAThreeFivesImpossible

/-! Neither exterior degree profile is possible at exactly eight seven-spoke highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_all_nine_eight_a_with_six_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hxH : x ∈ H) (hx6 : spokes G H x = 6)
    (hA8 : (H.filter (fun v => spokes G H v = 7)).card = 8) : False := by
  let T := H.filter (fun v => spokes G H v = 6)
  let R := H.filter (fun v => spokes G H v = 5)
  obtain ⟨hD, _, hCounts, ⟨k, hk⟩, _⟩ := rank_twelve_no_eight_all_nine_exterior_types ctx hH hAlpha hSp hB hA8.ge
  change H \ H.filter (fun v => spokes G H v = 7) = T ∪ R at hD
  change (H.filter (fun v => spokes G H v = 7)).card + T.card + R.card = 13 at hCounts
  change T.card = k + k at hk
  have hTPos : 0 < T.card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hxH, hx6⟩⟩
  by_cases hR3 : R.card = 3
  · exact rank_twelve_no_eight_all_nine_eight_a_three_fives_impossible ctx hH hAlpha hSp hB hA8 hR3
  · have hT4 : T.card = 4 := by omega
    have hR1 : R.card = 1 := by omega
    obtain ⟨w, hw⟩ := card_eq_one.mp hR1
    have hwR : w ∈ R := hw.symm ▸ mem_singleton_self _
    obtain ⟨hwH, hw5⟩ := mem_filter.mp hwR
    rw [hw] at hD
    exact rank_twelve_no_eight_all_nine_eight_a_one_five_impossible ctx hH hAlpha hSp hB hwH hw5 hA8 hT4 hD

#print axioms rank_twelve_no_eight_all_nine_eight_a_with_six_impossible
end Erdos151.Order67
