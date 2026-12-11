import Order67ThirteenHighTwelveNoEightTwoPTwoDSaturatedArithmetic

/-! Saturated census data force a shared D neighbor and cover all but one A. -/
namespace Erdos151.Order67
open Finset

open Classical in
theorem two_p_two_d_saturated_neighborhoods
    {α : Type*} [DecidableEq α] (B Nq Ns : Finset α) (pq ps rq rs f : ℕ)
    (hpq : pq ≤ 1) (hps : ps ≤ 1) (hrq : rq ≤ 1) (hrs : rs ≤ 1) (hf : f ≤ 1)
    (hTriangleQ : f = 1 → pq + rq ≤ 1)
    (hTriangleS : f = 1 → ps + rs ≤ 1)
    (hB : B.card + 1 = pq + ps + rq + rs + 2*f)
    (hQ : Nq.card + pq + rq = 3) (hS : Ns.card + ps + rs = 3)
    (hqSub : Nq ⊆ B) (hsSub : Ns ⊆ B)
    (hNotSquare : pq + ps + rq + rs ≤ 3) :
    2 ≤ pq + ps + rq + rs ∧
      (∃ a, a ∈ Nq ∧ a ∈ Ns) ∧ (B \ (Nq ∪ Ns)).card ≤ 1 := by
  have hqCard := card_le_card hqSub
  have hsCard := card_le_card hsSub
  have hArithmetic := two_p_two_d_saturated_profile_arithmetic pq ps rq rs f B.card Nq.card Ns.card
    hpq hps hrq hrs hf hTriangleQ hTriangleS hB hQ hS hqCard hsCard hNotSquare
  have hDense := two_d_dense_neighborhoods_meet_cover B Nq Ns hqSub hsSub hArithmetic.2.1 hArithmetic.2.2.1
  exact ⟨hArithmetic.1, hDense.1, hDense.2⟩

#print axioms two_p_two_d_saturated_neighborhoods
end Erdos151.Order67
