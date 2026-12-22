import Order67SmallResidualAtlasLevel1
import Order67SmallResidualAtlasLevel2
import Order67SmallResidualAtlasLevel3
import Order67SmallResidualAtlasLevel4
import Order67SmallResidualAtlasLevel5
import Order67SmallResidualAtlasLevel6
import Order67SmallResidualAtlasLevel7
import Order67SmallResidualAtlasLevel8
import Order67SmallResidualAtlasLevel9
import Order67SmallResidualAtlasGraph

/-! The exhaustive ordinary residual census and its original rank-twelve consequence. -/
namespace Erdos151.Order67
open Finset SimpleGraph ResidualAtlas

theorem residual_cap_three_four_nine : ResidualOrderCap 3 4 9 := by
  have h1 := covers_first
  have h2 := covers_of_family_interval h1 residual_level_1_all
  have h3 := covers_of_family_interval h2 residual_level_2_all
  have h4 := covers_of_family_interval h3 residual_level_3_all
  have h5 := covers_of_family_interval h4 residual_level_4_all
  have h6 := covers_of_family_interval h5 residual_level_5_all
  have h7 := covers_of_family_interval h6 residual_level_6_all
  have h8 := covers_of_family_interval h7 residual_level_7_all
  have h9 := covers_of_family_interval h8 residual_level_8_all
  have h10 := covers_of_family_interval h9 residual_level_9_all
  intro n G hG ha hc
  exact residual_cap_three_four_of_last h10 G hG ha hc

theorem residual_cap_four_five_fourteen : ResidualOrderCap 4 5 14 :=
  residual_order_cap_odd_step residual_cap_three_four_nine (by decide)

theorem rank_twelve_eight_independent_missed_at_most_fourteen {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (ha : G.indepNum≤12) (hn : ∀ T, Safe G T → T.card≤13)
    {S D : Finset (Fin 67)} (hi : G.IsIndepSet S) (h8 : S.card=8) (hd : Disjoint S D)
    (hx : ∀ v ∈ S, ∀ z ∈ D, ¬G.Adj v z) : D.card≤14 := by
  apply ordinary_missed_set_of_residual_exclusion hG ha hn hi hd hx
  intro F hf hA hS
  rw [h8] at hA hS
  have h := residual_cap_four_five_fourteen F hf hA hS
  omega

theorem residual_cap_five_six_twenty_one : ResidualOrderCap 5 6 21 :=
  residual_order_cap_step residual_cap_four_five_fourteen
theorem residual_cap_six_seven_twenty_eight : ResidualOrderCap 6 7 28 :=
  residual_order_cap_odd_step residual_cap_five_six_twenty_one (by decide)
theorem residual_cap_seven_eight_thirty_seven : ResidualOrderCap 7 8 37 :=
  residual_order_cap_step residual_cap_six_seven_twenty_eight

theorem rank_twelve_original_ordinary_missed_bounds {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (ha : G.indepNum≤12) (hn : ∀ T, Safe G T → T.card≤13)
    {S D : Finset (Fin 67)} (hi : G.IsIndepSet S) (hd : Disjoint S D)
    (hx : ∀ v ∈ S, ∀ z ∈ D, ¬G.Adj v z) :
    (S.card=5 → D.card≤37) ∧ (S.card=6 → D.card≤28) ∧ (S.card=7 → D.card≤21) ∧
      (S.card=8 → D.card≤14) ∧ (S.card=9 → D.card≤9) ∧ (S.card=10 → D.card≤6) := by
  have h {b : Nat} (cap : ResidualOrderCap (12-S.card) (13-S.card) b) : D.card≤b :=
    ordinary_missed_set_of_residual_exclusion hG ha hn hi hd hx (fun F hf hA hS => by
      have hle := cap F hf hA hS
      omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro he <;> apply h <;> rw [he]
  · exact residual_cap_seven_eight_thirty_seven
  · exact residual_cap_six_seven_twenty_eight
  · exact residual_cap_five_six_twenty_one
  · exact residual_cap_four_five_fourteen
  · exact residual_cap_three_four_nine
  · exact residual_cap_two_three_six

#print axioms residual_cap_five_six_twenty_one
#print axioms residual_cap_six_seven_twenty_eight
#print axioms residual_cap_seven_eight_thirty_seven
#print axioms rank_twelve_original_ordinary_missed_bounds
#print axioms residual_cap_three_four_nine
#print axioms residual_cap_four_five_fourteen
#print axioms rank_twelve_eight_independent_missed_at_most_fourteen
end Erdos151.Order67
