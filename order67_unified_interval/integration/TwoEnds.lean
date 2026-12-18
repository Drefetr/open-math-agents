import Std

/-! Arithmetic only. The cases for each value of r come from a separate
    finite certificate on the two endpoints. -/
namespace Erdos151.Order67.Integration.TwoEnds

theorem floor (X E r : Nat) (support : r ≤ 2)
    (zero : r = 0 → E + 62 ≤ X)
    (one : r = 1 → E + 66 ≤ X)
    (two : r = 2 → E + 69 ≤ X) :
    2*E + 124 + 7*r ≤ 2*X := by omega

/-- Compare two orientations with distinct outside counts and the same E. -/
theorem paired (X Y E r s : Nat)
    (plus : 2*E + 124 + 7*r ≤ 2*X)
    (minus : 2*E + 124 + 7*s ≤ 2*Y)
    (cap : 2*(X+Y) < 4*E + 248 + 7*(r+s)) : False := by omega

/-- Every triangle destroyed by this star move has a surviving high-high
    spoke. The booleans x,y indicate the signs and u,v low endpoints. -/
theorem spoke (x y u v : Bool) (split : x ≠ y)
    (left : u = true → x = false) (right : v = true → y = false) :
    (x = true ∧ u = false) ∨ (y = true ∧ v = false) := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all

end Erdos151.Order67.Integration.TwoEnds

#print axioms Erdos151.Order67.Integration.TwoEnds.floor
#print axioms Erdos151.Order67.Integration.TwoEnds.paired
#print axioms Erdos151.Order67.Integration.TwoEnds.spoke
