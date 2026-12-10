import Order67ThirteenHighTwelveElevenThreeNineSevenExternal

/-! Saturation of the eight-to-four high crossing in the (11,3) branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
/-- If eight selected highs each send at most one bare contact into four
omitted highs, while each omitted high receives at least two, then every
selected high sends exactly one and every omitted high receives exactly two. -/
theorem rank_twelve_eight_four_bare_crossing_saturation
    {G : SimpleGraph (Fin 67)} {S W : Finset (Fin 67)}
    (hS8 : S.card = 8) (hW4 : W.card = 4)
    (hOut : ∀ x ∈ S, bareContacts G W x ≤ 1)
    (hIn : ∀ y ∈ W, 2 ≤ bareContacts G S y) :
    (∀ x ∈ S, bareContacts G W x = 1) ∧ (∀ y ∈ W, bareContacts G S y = 2) := by
  have hSumOut := sum_le_sum hOut
  rw [sum_const, smul_eq_mul, mul_one, hS8] at hSumOut
  have hSumIn := sum_le_sum hIn
  rw [sum_const, smul_eq_mul, hW4] at hSumIn
  have hSwap := sum_bareContacts_comm (G := G) S W
  have hEqOut : (∑ x ∈ S, bareContacts G W x) = ∑ _x ∈ S, (1 : ℕ) := by
    simp [hS8]
    omega
  have hEqIn : (∑ _y ∈ W, (2 : ℕ)) = ∑ y ∈ W, bareContacts G S y := by
    simp [hW4]
    omega
  refine ⟨(sum_eq_sum_iff_of_le hOut).1 hEqOut, ?_⟩
  intro y hy
  exact ((sum_eq_sum_iff_of_le hIn).1 hEqIn y hy).symm

#print axioms rank_twelve_eight_four_bare_crossing_saturation
end Erdos151.Order67
