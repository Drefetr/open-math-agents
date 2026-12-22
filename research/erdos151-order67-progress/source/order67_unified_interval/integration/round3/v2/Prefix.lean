import Std

/-! Arithmetic for the contact join. The numerical recurrence supplies
the lower bounds on costs of subsets of each cardinality. -/
namespace Erdos151.Order67.Integration.Prefix

/-- At 25 actives with at most one internal bare edge the complete
    contact table covers all possible costs after the excess floor. -/
theorem range (K e u b : Nat) (balance : K + e + u + 2*b = 125)
    (lower : 100 ≤ K + 2*b) (excess : 16 ≤ e) :
    100 ≤ K + 2*b ∧ K + 2*b ≤ 109 ∧ e + u ≤ 25 := by
  omega

/-- Partition exterior vertices into the marked support, the large pure
    vertices and the remainder. The full support may carry bare edges too. -/
theorem join (K c support rich rest lP lOther lOutside lRest : Nat)
    (balance : K = support + rich + rest) (marked : c ≤ support)
    (hP : lP ≤ rich) (hOther : lOther ≤ support + rest)
    (hOutside : lOutside ≤ rich + rest) (hRest : lRest ≤ rest) :
    c + lOutside ≤ K ∧ lP ≤ rich ∧ rich + lOther ≤ K ∧
      rich + c + lRest ≤ K := by
  omega

/-- An upper bound of 62 on X-E would suffice at H=42. -/
theorem endpoint (X E : Nat) (floor : E + 63 ≤ X) (upper : X ≤ E + 62) :
    False := by
  omega

#print axioms range
#print axioms join
#print axioms endpoint
end Erdos151.Order67.Integration.Prefix
