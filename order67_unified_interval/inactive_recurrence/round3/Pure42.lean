import Std

namespace Erdos151.Order67.Pure42

/- The comparison and the finite local estimates are hypotheses.
   A is the total contribution from active middle vertices.
   G is the exterior sum of g, after subtracting the zero corrections.
   M majorises the total allowance 4S + z L. -/
theorem summed (D u p X tau A G M : Int)
    (middle : 18*p - 4*D - 5*u ≤ A)
    (exterior : 42*608 - 26*(X-tau-84) - 22*p - M ≤ G)
    (comparison : A + G ≤ 42*603 - 21*(D+u)) :
    210 + 17*D + 16*u - 4*p + 26*tau ≤ 26*(X-84) + M := by
  omega

theorem parity (u X tau : Int) (nonneg : 0 ≤ tau)
    (odd : (u+X+tau)%2 = 1) :
    1 - (u+X)%2 ≤ tau := by omega

theorem price (e b u z R S : Int)
    (bill : 665*(e + 2*b) + 455*u + 55*z +
      (if b = 0 then 70*R + 145*S else 58*R + 169*S) ≤ 25*715 + 42*55 + 8*25*b) :
    55*z + (if b = 0 then 70*R + 145*S else 58*R + 169*S)
      ≤ 20185 - 665*e - 1130*b - 455*u := by omega

/- The seven bounds on M and the keys at X=88 are finite inputs. -/
theorem tight (D u b X tau M : Int)
    (cases : (D=26 ∧ u=0 ∧ b=0 ∧ M≤99) ∨
             (D=26 ∧ u=0 ∧ b=1 ∧ M≤55) ∨
             (D=27 ∧ u=1 ∧ b=0 ∧ M≤77) ∨
             (D=27 ∧ u=1 ∧ b=1 ∧ M≤33) ∨
             (D=28 ∧ u=2 ∧ b=0 ∧ M≤55) ∨
             (D=29 ∧ u=3 ∧ b=0 ∧ M≤33) ∨
             (D=28 ∧ u=0 ∧ b=0 ∧ M≤33))
    (nonneg : 0 ≤ tau) (odd : (u+X+tau)%2 = 1)
    (bound : 210 + 17*D + 16*u - 4*(125-D-2*b) + 26*tau ≤ 26*(X-84) + M) :
    X ≥ 91 := by
  omega

#print axioms summed
#print axioms parity
#print axioms price
#print axioms tight

end Erdos151.Order67.Pure42
