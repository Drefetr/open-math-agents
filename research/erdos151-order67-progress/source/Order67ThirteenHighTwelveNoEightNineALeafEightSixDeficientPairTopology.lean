import Order67ThirteenHighTwelveNoEightNineALeafEightSixNoDeficientEdge
import Order67ThirteenHighTwelveNoEightANoEightSixAndDeficient

/-! An (8,6) exterior and another deficient high have disjoint A neighborhoods. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_a_leaf_eight_six_deficient_pair_topology
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x q r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hx7 : spokes G H x = 7)
    (hxA : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hqH : q ∈ H) (hq8 : bareDegree G q = 8) (hq6 : spokes G H q = 6)
    (hrH : r ∈ H) (hr6 : spokes G H r ≤ 6) (hrp : r ≠ p) (hqr : q ≠ r) :
    ¬ Bare G q r ∧
      ∀ a ∈ H, bareDegree G a = 9 → spokes G H a = 7 → ¬ (Bare G a q ∧ Bare G a r) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let N := A.filter (Bare G p)
  have hA9' : A.card = 9 := hA9
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hNbr := rank_twelve_no_eight_nine_a_grade_ten_two_a_neighbors c hH hAlpha hSpokes hA9
    hpH hp10 hvH hvType.1 hvType.2
  change 2 ≤ N.card at hNbr
  obtain ⟨a, haN⟩ := card_pos.mp (by omega : 0 < N.card)
  have haA := (mem_filter.mp haN).1
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  have hpa := (mem_filter.mp haN).2
  have hap : Bare G a p := ⟨hpa.1.symm, fun ⟨t, hat, hpt⟩ => hpa.2 ⟨t, hpt, hat⟩⟩
  refine ⟨rank_twelve_no_eight_nine_a_leaf_eight_six_no_other_deficient_neighbor c hH hAlpha hSpokes hA9
    hpH hp10 haH haType.1 haType.2 hap hxH hx7 hxA hqH hq8 hq6 hrH hr6 hrp, ?_⟩
  intro z hzH hz9 hz7 hzEdges
  exact rank_twelve_no_eight_a_no_eight_six_and_other_deficient_neighbor c hH hAlpha hSpokes
    hzH hz9 hz7 hqH hq8 hq6 hrH hr6 hqr hzEdges.1 hzEdges.2

#print axioms rank_twelve_no_eight_nine_a_leaf_eight_six_deficient_pair_topology
end Erdos151.Order67
