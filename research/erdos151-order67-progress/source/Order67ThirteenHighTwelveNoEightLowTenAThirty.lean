import Order67ThirteenHighTwelveNoEightLowTenAExclusive

/-! Thirty distinct low vertices belong exclusively to A high vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (exclusiveLows)

open Classical in
theorem rank_twelve_no_eight_low_ten_thirty_a_exclusive
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    30 ≤ ((H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).biUnion
      (exclusiveLows G H)).card := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  have hA6 : A.card = 6 := (rank_twelve_no_eight_low_spoke_ten_forces_six_a
    c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7).2
  have hDisj : (A : Set (Fin 67)).PairwiseDisjoint (exclusiveLows G H) := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    have hxUnique := (mem_filter.mp hlx).2.2
    have hyBare := (mem_filter.mp hly).2.1
    exact hne (hxUnique y (mem_filter.mp hy).1 hyBare).symm
  have hEach : ∀ x ∈ A, 5 ≤ (exclusiveLows G H x).card := by
    intro x hx
    obtain ⟨hxH, hx9, hx7⟩ := mem_filter.mp hx
    exact rank_twelve_no_eight_low_ten_a_five_exclusive_lows c hH hAlpha hSpokes
      hpH hp10 hp4 hxH hx9 hx7
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hA6] at hSum
  change 30 ≤ (A.biUnion (exclusiveLows G H)).card
  rw [card_biUnion hDisj]
  omega

#print axioms rank_twelve_no_eight_low_ten_thirty_a_exclusive
end Erdos151.Order67
