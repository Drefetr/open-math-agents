import Order67NineHighTenTerminal

/-! Close ordinary independence ten with exactly nine high vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem nine_highs_independence_ten_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 9) (hAlpha : G.indepNum = 10)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5) : False := by
  let c : NineHighTen.Context G H := ⟨hG, hNo14, hH, hAlpha, hLow⟩
  have hSpokes := NineHighTen.nine_high_spokes_le_six_at_independence_ten hG hNo14 hH hAlpha hLow
  have hGrade := c.grade_le_eight_of_six_spokes hSpokes
  exact c.terminal_contradiction_of_grade_eight_no_six_spoke_neighbor hSpokes hGrade
    (c.grade_eight_no_six_spoke_neighbor hSpokes hGrade)

#print axioms nine_highs_independence_ten_impossible

end Erdos151.Order67
