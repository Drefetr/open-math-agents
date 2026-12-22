import Std

namespace Erdos151.Order67.Round4

/-- Common first step for induced e=22 on a reduced 25-set.
    The minima at zero and one bare edge are historical inputs. -/
theorem first22 (B u K N : Nat)
    (balance : K + 2*B + u = 103)
    (zero : B = 0 → 104 ≤ K)
    (one : B = 1 → 102 ≤ K)
    (restore : B = 2 → 100 ≤ K)
    (eight : B ≤ 3 → 15 ≤ N)
    (price : B ≤ 3 → 660*(22+2*B)+450*u+78*N ≤ 19770+102*B)
    (rate : 660*(22+2*B)+450*u+78*K ≤ 19770+102*B+78*84) :
    B = 3 ∧ u = 0 ∧ K = 97 := by
  by_cases h : B ≤ 3
  · have := eight h
    have := price h
    omega
  omega

/-- All positive exterior vertices have marked degrees 5,6,7 here. -/
theorem peel22 (n c : Nat)
    (empty : n = 0 → c = 0)
    (peel : 0 < n → 3*n+2 ≤ c)
    (cost : 102*c ≤ 426+168*n) :
    (n = 0 ∧ c = 0) ∨ (n = 1 ∧ c = 5) := by
  omega

/-- At a single exterior vertex, five marked contacts leave no room
    for an additional bare contact. The cost includes its 78 reserve. -/
theorem soleFive (k : Nat) (lower : 5 ≤ k)
    (cost : 210*k ≤ 690 + 78 + 426) : k = 5 := by
  omega

/-- For a unique exterior vertex of marked degree at least eight,
    t counts its marked edges to the actives and h its marked edges
    to the remaining m positive vertices. These send b marked edges
    to the actives. We can restrict the positive-part price to them. -/
theorem uniqueLarge (m b t h : Nat) (simple : h ≤ m)
    (large : 8 ≤ t+h)
    (peel : 0 < m → 3*m+2 ≤ b+h)
    (mixed : 102*b ≤ 426+168*m)
    (allcost : 102*(b+t) ≤ 426+168*(m+1)) : False := by
  by_cases hm : 0 < m
  · have := peel hm
    omega
  omega

/-- The aggregate rate uses the improved cost at k=4. -/
theorem rate20 (B u K : Nat)
    (balance : K + 2*B + u = 105)
    (rate : 660*(20+2*B)+450*u+78*K ≤ 19770+102*B+78*84) :
    B ≤ 4 ∧ (B = 4 → u ≤ 1) := by
  omega

theorem twoBare20 (u J m c : Nat)
    (profile : u+J ≤ 1)
    (contacts : c ≤ 3*m+J) (empty : m = 0 → c = 0)
    (peel : 0 < m → 3*m+2 ≤ c) : m = 0 ∧ c = 0 := by
  omega

/-- The independent-set score correction at a unique positive exterior
    vertex gives a shorter route through the marked c=5 branch. -/
theorem odd22 (n c : Nat) (empty : n = 0 → c = 0)
    (peel : 0 < n → 3*n+2 ≤ c)
    (cost : 102*c ≤ 426+168*n)
    (odd : n = 1 → 102*c+300 ≤ 426+168*n) :
    n = 0 ∧ c = 0 := by
  rcases peel22 n c empty peel cost with closed | ⟨hn,hc⟩
  · exact closed
  have := odd hn
  omega

/-- A population with the recorded contact count cannot fit any
    clipped profile in the four listed classes of the two lost records. -/
theorem lostRecords (c m J : Nat) (contacts : c ≤ 3*m+J)
    (classes : (c = 39 ∧ m = 11 ∧ J ≤ 3) ∨
               (c = 41 ∧ m = 10 ∧ J ≤ 10) ∨
               (c = 36 ∧ m = 11 ∧ J ≤ 2) ∨
               (c = 35 ∧ m = 11 ∧ J ≤ 1)) : False := by
  omega

#print axioms odd22
#print axioms lostRecords
#print axioms first22
#print axioms peel22
#print axioms soleFive
#print axioms uniqueLarge
#print axioms rate20
#print axioms twoBare20
end Erdos151.Order67.Round4
