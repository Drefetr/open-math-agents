import Mathlib

/-! The tight scalar part of the three degree-three row geometry. -/
namespace Erdos151.Order67.RankTenJoint

theorem grade23_three_threes_tight_arithmetic {k c t X degrees grades : Nat}
    (hk : k≤3) (hkc : k≤c) (ht : t≤2)
    (hX : 4≤X) (hmiss : 7≤X+k)
    (hGrades : 23+X≤grades) (hGradeCap : 2*grades≤45+degrees)
    (hDegreeCap : degrees+c≤10+t) :
    k=3 ∧ c=3 ∧ t=2 ∧ X=4 ∧ degrees=9 ∧ grades=27 := by
  omega

#print axioms grade23_three_threes_tight_arithmetic
end Erdos151.Order67.RankTenJoint
