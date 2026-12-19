import Std

namespace Erdos151.Order67.Round3

/- The contact floors and comparison recurrence are graph and finite
   inputs. This checks their arithmetic consequences at each B. -/
theorem ceiling (e u B K N : Int)
    (even : e % 2 = 0) (bare : B ≥ 0) (slack : u ≥ 0)
    (cut : K + e + 2*B + u = 125)
    (cap : e + 2*B ≤ 30)
    (first : B = 0 → 104 ≤ K)
    (second : B = 1 → 101 ≤ K)
    (third : B = 2 → 98 ≤ K)
    (cheap : B = 3 → N ≥ 15)
    (price : 665*(e + 2*B) + 58*N ≤ 25*715 + 42*55 + 8*25*B) :
    e ≤ 22 ∧ (B = 0 → e ≤ 20) := by
  omega

theorem clean (e c u K Y L P : Int)
    (even : e % 2 = 0) (cross : c ≥ 0) (slack : u ≥ 0)
    (cut : K = 125-e-u)
    (comparison : Y ≤ 7200+e-16*u-3*c)
    (external : L ≤ 0) (pure : P ≤ 0)
    (columns : 42*1830 ≤ 3*Y+37*L+11*P+552*K) :
    e ≤ 24 := by omega

theorem light (k S : Int)
    (one : k = 1) (diameter : 25 ≤ 13*k + S)
    (neighbours : S ≤ 10) : False := by
  omega

theorem slack (B e u N : Int)
    (case4 : B = 4) (slack : u ≥ 0)
    (mass : 41-e-2*B-u ≤ N)
    (price : 9512*(e+2*B)+6692*u+1448*N ≤ 293908+1696*B) :
    e < 22 := by omega

#print axioms ceiling
#print axioms clean
#print axioms light
#print axioms slack

end Erdos151.Order67.Round3
