import Order67ThirteenHighTwelveNoEightNoTenTwoLower
import Order67ThirteenHighTwelveNoEightNoTenThreeLower

/-! At most one high has grade below nine when an A is present and grades are at most nine. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_no_ten_a_at_most_one_lower
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    (H.filter (fun v => bareDegree G v ≤ 8)).card ≤ 1 := by
  have h3 := rank_twelve_no_eight_no_ten_at_most_three_lower_grades ctx hH hAlpha hSp hB haH ha9 ha7
  by_contra! h
  by_cases h2 : (H.filter (fun v => bareDegree G v ≤ 8)).card = 2
  · exact rank_twelve_no_eight_no_ten_two_lower_impossible ctx hH hAlpha hSp hB haH ha9 ha7 h2
  · exact rank_twelve_no_eight_no_ten_three_lower_impossible ctx hH hAlpha hSp hB haH ha9 ha7 (by omega)

#print axioms rank_twelve_no_eight_no_ten_a_at_most_one_lower
end Erdos151.Order67
