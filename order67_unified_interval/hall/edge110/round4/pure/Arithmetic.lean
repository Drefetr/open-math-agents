import Std

/-! Numerical implications for the pure 110-edge case. The hypotheses
    on populations, graph caps, and the finite searches are external. -/
namespace Order67.Pure110

-- The gain needed by the order-eight restoration verifier.
theorem restoreEight (b kept : Nat) (bare : b ≤ 1)
    (discard : 16 ≤ kept + (1-b)) : 7 + b ≤ kept - 8 := by omega

-- With weights 0..3 and cost 3t−6 there are at most six light
-- labels, so even after specifying two triples an eight can include all.
theorem tightFamily (a b c d : Nat)
    (size : 10 ≤ a + b + c + d)
    (weight : b + 2*c + 3*d + 6 = 3*(a + b + c + d)) :
    a + b + c + 2 ≤ 8 ∧ 4 ≤ d ∧
    b + 2*c + 3*(8-(a+b+c)) = 18 ∧ 14 ≤ a + b + c + d - 2 + 6 := by
  omega

-- In a cheap six with weight below twelve, five twos and one one.
theorem cheapSix (a b c : Nat) (size : a+b+c=6)
    (bound : 11 ≤ b+2*c) (low : b+2*c < 12) :
    a=0 ∧ b=1 ∧ c=5 := by omega

-- Type (11,0) terminal in Small.cpp. The marked budget forces no
-- further marked contacts with the base. Some omitted pair loses ≤1.
theorem omittedPairs (marked f g : Nat) (budget : 108+marked ≤ 8*11+20)
    (bare : f+g ≤ 2) : marked=0 ∧ (f ≤ 1 ∨ g ≤ 1) := by omega

-- In the final (11,2) recursion, h pairs can supply at most h
-- first contacts and min h (6 - initial - repeated) additional ones.
theorem degreeRoom (initial repeated h d bare singles doubles : Nat)
    (room : initial+repeated+doubles ≤ 6)
    (once : singles ≤ h) (twice : doubles ≤ h)
    (floor : 8+bare ≤ d+singles+doubles) :
    8+bare ≤ d+h+min h (6-initial-repeated) := by omega

-- Upper bound 13 on the number of cheap non-neighbours of a one
-- comes from the new six lemma and R(3,5) ≤ 14.
theorem noOne (cheap adj nonadj : Nat) (big : 21 ≤ cheap)
    (split : cheap = 1+adj+nonadj) (seven : adj ≤ 6)
    (six : nonadj ≤ 13) : False := by omega

-- At a one with neighbour weights restricted to 1,2,3, every
-- remaining small profile gives too few contacts for diameter two.
theorem sparseOne (a b c : Nat)
    (rows : (a=3 ∧ b=2 ∧ c=0) ∨ (a=4 ∧ b=0 ∧ c=1) ∨ (a=4 ∧ b=1 ∧ c=0))
    (cover : 11+(a+b+c) ≤ a+2*b+3*c) : False := by omega

end Order67.Pure110
