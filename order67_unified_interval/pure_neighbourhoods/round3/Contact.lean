import Std

namespace Erdos151.Order67.Pure.RoundThree

/-- B counts internal bare edges. K includes every exterior incidence.
The two K hypotheses come from the finite search. -/
theorem inducedCap (e B u K : Nat)
    (even : ∃ l, e = 2*l)
    (coverage : 607*(e + 2*B) + 397*u ≤ 17807 + 200*B)
    (balance : K + e + 2*B + u = 125)
    (clean : B = 0 → 100 ≤ K)
    (one : B = 1 → 98 ≤ K) : e ≤ 24 := by
  obtain ⟨l, hl⟩ := even
  omega

theorem witnessEdges (edges e : Nat) (sub : 2*edges ≤ 200 + e)
    (cap : e ≤ 24) : edges ≤ 112 := by omega

theorem seven (total omitted : Nat) (small : total ≤ 13)
    (largest : total ≤ 7*omitted)
    (six : 11+omitted ≤ total)
    (extra : 11+omitted = total → 4 ≤ omitted) : False := by omega

theorem deficit (a b c d f : Nat) (pop : a+b+c+d+f=42) :
    b+2*c+3*d+4*f + 3*a+2*b+c = 126+f := by omega

theorem hall (d covered roots : Nat) (size : d ≤ 13) (sub : covered ≤ d)
    (six : roots ≤ 6) :
    (d-covered ≤ 13-roots ↔ roots ≤ covered+(13-d)) := by omega

end Erdos151.Order67.Pure.RoundThree

#print axioms Erdos151.Order67.Pure.RoundThree.inducedCap
#print axioms Erdos151.Order67.Pure.RoundThree.witnessEdges
#print axioms Erdos151.Order67.Pure.RoundThree.seven
#print axioms Erdos151.Order67.Pure.RoundThree.deficit
#print axioms Erdos151.Order67.Pure.RoundThree.hall
