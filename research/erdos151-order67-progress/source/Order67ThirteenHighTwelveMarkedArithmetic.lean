import Mathlib

/-!
Numerical consequences after establishing b ≤ 9 + (7-c)₊.
The caller constructs genuine independent sets before applying these lemmas.
All counts and the slack variables are natural numbers.
-/
namespace Erdos151.Order67.MarkedArithmetic

def Floor (n f : ℕ) : Prop :=
 (n = 9 ∧ f = 52) ∨ (n = 10 ∧ f = 63) ∨
 (n = 11 ∧ f = 74) ∨ (n = 12 ∧ f = 84)

theorem no_low_witness {m n f s k W d : ℕ}
    (hm : m ≤ 5) (hk : k ≤ m) (hFloor : Floor n f)
    (hStart : 10 ≤ n) (hs : s + 18 ≤ 2*n)
    (hRaw : f+17 ≤ W+n)
    (hGrade : W ≤ 5*n+4*s+d) (hMax : W ≤ 5*n+7*s)
    (hCross : f+m+17+d ≤ 6*n+26+2*k) : False := by
  rcases hFloor with h|h|h|h <;> omega

/-- Full width in either case. If n=11 the two unmarked highs must
contribute a total grade of at least 22 at total deficit four. -/
theorem marked_endpoints {m n f s k W d : ℕ}
    (hm : m ≤ 5) (hk : k+1 ≤ m) (hFloor : Floor n f)
    (hs : s+17 ≤ 2*n) (hRaw : f+16 ≤ W+n)
    (hGrade : W ≤ 5*n+4*s+d) (hMax : W+3*k ≤ 5*n+7*s)
    (hCross : f+m+17+d ≤ 6*n+27+2*k) :
    (m=4 ∧ n=11 ∧ s=5 ∧ k=3 ∧ W=79 ∧ d=4) ∨
    (4 ≤ m ∧ n=12 ∧ s=7 ∧ k+1=m ∧ 88 ≤ W ∧ d+4 ≤ m) := by
  rcases hFloor with h|h|h|h <;> omega

theorem early_pair {b c d e : ℕ}
    (h1 : b ≤ 9+d) (h2 : c ≤ 9+e) (hd : d+e=4)
    (h12 : c ≤ 12) (hOrder : b ≤ c) (hSum : 22 ≤ b+c) :
    (b=10 ∧ d=1 ∧ c=12 ∧ e=3) ∨
    (b=11 ∧ d=2 ∧ c=11 ∧ e=2) := by omega

theorem early_heavy_needs_mark {n f k d : ℕ}
    (hn : (n=11 ∧ f=74) ∨ (n=12 ∧ f=84))
    (hCross : f+4+16+d ≤ 6*n+26+2*k) (hGain : k+22 ≤ 2*n) :
    False := by rcases hn with h|h <;> omega

/-- e counts the selected grade-eight marks. t counts selected highs
of grade below nine. a counts selected (10,6)'s, p low-pure highs.
Every selected unmarked vertex of grade ≥9 is low-pure unless it uses
a unit of d outside (10,6). -/
theorem purity_supply {d W a t p e lam E : ℕ}
    (hRaw : 88+lam ≤ W) (hUp : W+t ≤ 88+a)
    (hCount : e ≤ t) (hDef : a ≤ d)
    (hPure : 7+a ≤ p+t+d)
    (hSlack : E+d+lam ≤ 1) :
    e ≤ 1 ∧ 7 ≤ p+d ∧ E+d ≤ 1 ∧ lam=0 := by
  omega

theorem reciprocal_cut {p q d e r t : ℕ}
    (hP : 7 ≤ p+d) (hQ : 7 ≤ q+e) (hR : r+d ≤ 1) (hT : t+e ≤ 1)
    (forward : q ≤ 5+r) (backward : p ≤ 5+t) : False := by omega

/-- After the bare isolation conclusion, each other omitted mark
costs two units and each selected mark costs one unit of grade. -/
theorem no_eleven_five {m n f k s W d : ℕ}
    (hm : 1 ≤ m) (hk : k ≤ m) (hNew : k+22 ≤ 2*n)
    (hn : (n=11 ∧ f=74) ∨ (n=12 ∧ f=84)) (hs : s+16 ≤ 2*n)
    (hCross : f+2*m+16+d ≤ 6*n+26+3*k)
    (hRaw : f+20 ≤ W+n) (hUp : W+k ≤ 5*n+4*s+d) : False := by
  rcases hn with h|h <;> omega

theorem no_missed_row {m n f k s W d : ℕ}
    (hm : m ≤ 5) (hk : k+1 ≤ m) (hFloor : Floor n f) (hs : s+17 ≤ 2*n)
    (hCross : f+2*m+17+d ≤ 6*n+28+3*k)
    (hRaw : f+15 ≤ W+n) (hUp : W+k ≤ 5*n+4*s+d)
    (hMax : W+3*k ≤ 5*n+6*s)
    (hEquality : W+k=5*n+4*s+d → d+k ≤ s) : False := by
  rcases hFloor with h|h|h|h <;> omega

#print axioms no_low_witness
#print axioms marked_endpoints
#print axioms purity_supply
#print axioms reciprocal_cut
#print axioms no_eleven_five
#print axioms no_missed_row
end Erdos151.Order67.MarkedArithmetic
