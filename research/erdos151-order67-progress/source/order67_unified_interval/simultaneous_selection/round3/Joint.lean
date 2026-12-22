import Std

/-! Local arithmetic of the original and opposite signed hosts.
    Counts, the star price inequalities and the finite projections are inputs. -/
namespace Erdos151.Order67.Selection.Joint

theorem sharedWidth (b h x y : Int) :
    2*(b+x)+h + (2*(b+y)+h) = 2*(2*b+(h+x+y)) := by omega

theorem activeDebt (e₀ e c₀ c D₀ p q i d t D B : Int)
    (edited : e₀-e = 2*i)
    (forward : d = D₀-2*p-q)
    (reverse : t = D₀-2*(i-p)-(c₀-c-q))
    (finish : D ≤ d) (back : B ≤ t) :
    d+t = 2*D₀-(e₀-e)-(c₀-c) ∧
    D+B ≤ 2*D₀-(e₀-e)-(c₀-c) := by omega

/-- Maximising the common prefix can only lower the two edit counts. -/
theorem commonBare (p q b k : Int) (h : k ≤ p) (j : k ≤ q) (l : k ≤ b) :
    let u := min (min p q) b
    0 ≤ p-u ∧ 0 ≤ q-u ∧ p-u ≤ p-k ∧ q-u ≤ q-k ∧
      p+q-2*u ≤ p+q-2*k := by
  dsimp
  omega


/-- Successor minima are hypotheses on the final projection only. -/
theorem paired (X Y E r t : Int) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (rs : r ≤ 2) (ts : t ≤ 2)
    (a : r+t = 0 → X+Y ≥ 2*E+126)
    (b : r+t = 1 → X+Y ≥ 2*E+133)
    (c : r+t = 2 → X+Y ≥ 2*E+136)
    (d : r+t = 3 → X+Y ≥ 2*E+142)
    (e : r+t = 4 → X+Y ≥ 2*E+146) :
    X+Y ≥ 2*E+126+5*(r+t) := by omega

end Erdos151.Order67.Selection.Joint

#print axioms Erdos151.Order67.Selection.Joint.sharedWidth
#print axioms Erdos151.Order67.Selection.Joint.activeDebt
#print axioms Erdos151.Order67.Selection.Joint.commonBare
#print axioms Erdos151.Order67.Selection.Joint.paired
