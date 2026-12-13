import Order67EightVertexSafeFive
import Order67OrdinaryMissedSetRecursion

/-! Independent supports at rank eleven have a bounded ordinary non-neighbour residual. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

theorem residual_cap_two_four_seven : ResidualOrderCap 2 4 7 :=
  residual_order_cap_of_first_exclusion (fun F hF ha hs => by
    obtain ⟨T,h5,hT⟩ := eight_vertices_independence_two_safe_five F hF ha
    have h := hs T hT
    omega)

theorem residual_cap_three_five_twelve : ResidualOrderCap 3 5 12 :=
  residual_order_cap_odd_step residual_cap_two_four_seven (by decide)
theorem residual_cap_four_six_nineteen : ResidualOrderCap 4 6 19 :=
  residual_order_cap_step residual_cap_three_five_twelve
theorem residual_cap_five_seven_twenty_six : ResidualOrderCap 5 7 26 :=
  residual_order_cap_odd_step residual_cap_four_six_nineteen (by decide)
theorem residual_cap_six_eight_thirty_five : ResidualOrderCap 6 8 35 :=
  residual_order_cap_step residual_cap_five_seven_twenty_six

theorem rank_eleven_original_ordinary_missed_bounds {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (ha : G.indepNum≤11) (hn : ∀ T, Safe G T → T.card≤13)
    {S D : Finset (Fin 67)} (hi : G.IsIndepSet S) (hd : Disjoint S D)
    (hx : ∀ v ∈ S, ∀ z ∈ D, ¬G.Adj v z) :
    (S.card=5 → D.card≤35) ∧ (S.card=6 → D.card≤26) ∧ (S.card=7 → D.card≤19) ∧
    (S.card=8 → D.card≤12) ∧ (S.card=9 → D.card≤7) := by
  have h {b : Nat} (hcap : ResidualOrderCap (11-S.card) (13-S.card) b) : D.card≤b :=
    ordinary_missed_set_of_residual_exclusion hG ha hn hi hd hx (fun F hF hA hS => by
      have hle := hcap F hF hA hS
      omega)
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro he <;> apply h <;> rw [he]
  · exact residual_cap_six_eight_thirty_five
  · exact residual_cap_five_seven_twenty_six
  · exact residual_cap_four_six_nineteen
  · exact residual_cap_three_five_twelve
  · exact residual_cap_two_four_seven

#print axioms residual_cap_two_four_seven
#print axioms residual_cap_three_five_twelve
#print axioms residual_cap_four_six_nineteen
#print axioms residual_cap_five_seven_twenty_six
#print axioms residual_cap_six_eight_thirty_five
#print axioms rank_eleven_original_ordinary_missed_bounds
end Erdos151.Order67
