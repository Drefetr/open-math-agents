import Std

namespace Erdos151.Order67.RoundFive

/-- A minimal failed prescription at 108 edges omits only its deleted root.
The corner hypotheses encode the structural bounds proved in Floor.md. -/
theorem path108 (k R S : Int)
    (rank : 760*(22-k)+312 ≤ 1524*(16-8*k+2*R+S)+368*(20-S))
    (size : 1 ≤ k ∧ k ≤ 5)
    (two : k=2 → (R ≤ 0 ∧ S ≤ 6) ∨ (R ≤ 1 ∧ S ≤ 4))
    (three : k=3 → R ≤ 3 ∧ S ≤ 9)
    (four : k=4 → R ≤ 5 ∧ S ≤ 12)
    (five : k=5 → R ≤ 8 ∧ S ≤ 15) : k=1 := by
  omega

/-- Last degree population in the independent 108-edge test. -/
theorem small108 (paired special ordinary unmatched extras triangles : Nat)
    (p : paired ≤ 8*12) (s : special ≤ 12*13 + extras)
    (o : ordinary ≤ 4*15) (x : unmatched + extras ≤ 14)
    (inc : 3*triangles = paired + special + ordinary + unmatched)
    (rank : 109 ≤ triangles) : False := by
  omega

/-- Use excesses on the same support only. -/
theorem support25 (M U I E e : Nat) (floor : 109 ≤ M)
    (sub : M ≤ U) (induced : U ≤ I)
    (union_balance : 2*U = 200+E) (induced_balance : 2*I = 200+e) :
    18 ≤ E ∧ E ≤ e := by
  omega

theorem endpoint42 (M U I : Nat) (floor : 109 ≤ M)
    (sub : M ≤ U) (induced : U ≤ I)
    (cap : I ≤ 110) (excluded : I ≠ 110) :
    M = 109 ∧ U = 109 ∧ I = 109 := by
  omega

/-- In the nonspanning case the eight incident edges are outside the witness. -/
theorem support26 (M U E d : Nat) (floor : 109 ≤ M)
    (incident : 8 ≤ d) (disjoint : M+d ≤ U)
    (balance : 2*U = 208+E) :
    26 ≤ E ∧ (E=26 → M=109 ∧ d=8 ∧ U=M+d) := by
  omega

#print axioms path108
#print axioms small108
#print axioms support25
#print axioms endpoint42
#print axioms support26

end Erdos151.Order67.RoundFive
