import Order67ThirteenHighTwelveNoEightTwoDDenseNeighborhoods

/-! Arithmetic of the saturated exterior 2P/2D degree census. -/
namespace Erdos151.Order67

theorem two_p_two_d_saturated_profile_arithmetic
    (pq ps rq rs f b nq ns : ℕ)
    (hpq : pq ≤ 1) (hps : ps ≤ 1) (hrq : rq ≤ 1) (hrs : rs ≤ 1) (hf : f ≤ 1)
    (hTriangleQ : f = 1 → pq + rq ≤ 1)
    (hTriangleS : f = 1 → ps + rs ≤ 1)
    (hB : b + 1 = pq + ps + rq + rs + 2*f)
    (hQ : nq + pq + rq = 3) (hS : ns + ps + rs = 3)
    (hQsub : nq ≤ b) (hSsub : ns ≤ b)
    (hNotSquare : pq + ps + rq + rs ≤ 3) :
    2 ≤ pq + ps + rq + rs ∧ b < nq + ns ∧
      (b ≤ nq + 1 ∨ b ≤ ns + 1) ∧
      ((f = 1 ∧ pq + ps + rq + rs = 2) ∨
        (f = 0 ∧ pq + ps + rq + rs = 3)) := by
  by_cases hf1 : f = 1
  . have hQcap := hTriangleQ hf1
    have hScap := hTriangleS hf1
    have he : pq + ps + rq + rs = 2 := by omega
    have hb : b = 3 := by omega
    have hnq : nq = 2 := by omega
    have hns : ns = 2 := by omega
    omega
  . have hf0 : f = 0 := by omega
    have he : pq + ps + rq + rs = 3 := by omega
    have hb : b = 2 := by omega
    omega

#print axioms two_p_two_d_saturated_profile_arithmetic
end Erdos151.Order67
