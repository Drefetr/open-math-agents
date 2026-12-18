import Std

/-!
Numerical parts of the H=43, 2X=132+E exclusion. See End76.md for the
external projection, the link argument and the graph deletion.
-/
namespace Erdos151.Order67.Integration.End76

private theorem possibilities (c f g h edges : Nat)
    (small : c ≤ 8) (rank : 4*(5*f+4*g+h) ≤ 5*c)
    (balance : 5*f+6*g+7*h = 2*edges+c)
    (turan : 3*edges ≤ (f+g+h)*(f+g+h))
    (gain : 29*c ≤ 60+72*f+48*g+22*h) :
    (c = 0 ∧ f+g+h = 0) ∨
    (f = 0 ∧ g = 0 ∧ h = 10 ∧ c = 8 ∧ edges = 31) := by
  have cases :
      f+g+h=0 ∨ f+g+h=1 ∨ f+g+h=2 ∨ f+g+h=3 ∨ f+g+h=4 ∨ f+g+h=5 ∨
      f+g+h=6 ∨ f+g+h=7 ∨ f+g+h=8 ∨ f+g+h=9 ∨ f+g+h=10 := by omega
  rcases cases with t|t|t|t|t|t|t|t|t|t|t <;> rw [t] at turan <;> omega

/-- At most ten mixed highs. The ten-vertex case needs the separate
link argument. The remaining score test forces zero mixed highs. -/
theorem mixed (E D e s c f g h edges Q P B C N X : Nat)
    (prior : E = 20 ∨ E = 22 ∨ E = 24) (target : 2*X = 132+E)
    (rangeD : D ≤ E+8) (induced : E ≤ e) (even : e % 2 = 0)
    (inc : D = e+s+c) (rank : 4*(5*f+4*g+h) ≤ 5*c)
    (balance : 5*f+6*g+7*h = 2*edges+c)
    (turan : 3*edges ≤ (f+g+h)*(f+g+h))
    (size : P+f+g+h ≤ 43) (excess : P+B+C+N = X)
    (decomp : Q+29*(D+s) ≤ 522*67+44*X+8*P+4*B+76*f+52*g+26*h)
    (floor : 38154 ≤ Q) (tight : D ≤ 23 → 38198 ≤ Q) :
    (D = E ∧ e = E ∧ c = 0 ∧ f+g+h = 0 ∧ Q+4*C ≤ 38214) ∨
    (f = 0 ∧ g = 0 ∧ h = 10 ∧ c = 8 ∧ edges = 31) := by
  have small : c ≤ 8 := by omega
  have score : Q + 4*C + 29*(D-E+s) + 5*(E-20) ≤
      38214 + 72*f + 48*g + 22*h := by omega
  have gain : 29*c ≤ 60+72*f+48*g+22*h := by omega
  rcases possibilities c f g h edges small rank balance turan gain with ⟨zero,empty⟩ | ten
  · left
    have two : D = E ∨ E+2 ≤ D+s := by omega
    omega
  · exact Or.inr ten

/-- With ten mixed highs of marked degree seven, count edges in the link,
and edges incident to each of the two remaining vertices. -/
theorem equality (link x y overlap : Nat)
    (count : 31 + overlap = 7 + link + x + y)
    (odd : link ≤ 10) (capX : x ≤ 7) (capY : y ≤ 7) :
    link = 10 ∧ x = 7 ∧ y = 7 ∧ overlap = 0 := by omega

/-- Delete a degree-eight critical vertex of weight 18. At most C bare
neighbours can realise a penalty decrease above ten. -/
theorem deletion (Q C saving : Nat)
    (upper : Q+4*C ≤ 38214)
    (drop : saving ≤ 50+4*C)
    (terminal : 37224+58*18 ≤ Q+saving) : False := by omega

#print axioms mixed
#print axioms equality
#print axioms deletion
end Erdos151.Order67.Integration.End76
