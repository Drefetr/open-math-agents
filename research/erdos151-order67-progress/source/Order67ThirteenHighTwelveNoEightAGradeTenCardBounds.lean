import Order67ThirteenHighTwelveNoEightTwelveANoTen

/-! A and grade ten restrict the number of A highs to seven through eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_a_grade_ten_card_bounds
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    7 ≤ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card ∧
      (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card ≤ 11 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hLower : 7 ≤ A.card := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes
    hpH hp10 hvH hv9 hv7).1
  have hpNot : p ∉ A := by intro hpA; have := (mem_filter.mp hpA).2.1; omega
  have hSub : insert p A ⊆ H := insert_subset hpH (filter_subset _ _)
  have hc := card_le_card hSub
  rw [card_insert_of_notMem hpNot, hH] at hc
  have hNot12 : A.card ≠ 12 := by
    intro he
    exact rank_twelve_no_eight_twelve_a_no_grade_ten c hH hAlpha hSpokes he hpH hp10 hvH hv9 hv7
  change 7 ≤ A.card ∧ A.card ≤ 11
  exact ⟨hLower, by omega⟩

#print axioms rank_twelve_no_eight_a_grade_ten_card_bounds
end Erdos151.Order67
