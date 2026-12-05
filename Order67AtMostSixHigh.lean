import Order67AtMostFiveHigh
import Order67SixHighHigherRanks
import Order67SixHighNine

/-! Close the order-67 safe-set bound with at most six high vertices. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_of_at_most_six_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 6) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_cases hFive : highCount G ≤ 5
  · exact safe_fourteen_of_at_most_five_highs hG hFive
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := univ.filter fun v => 6 ≤ bareDegree G v
  have hSix : H.card = 6 := by
    change H.card ≤ 6 at hHigh
    change ¬ H.card ≤ 5 at hFive
    omega
  have hHighGrade (v : Fin 67) (hv : v ∈ H) : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
  have hLowGrade (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  let c : SixHigh.Context G H := ⟨hG, hNo14, hSix, hHighGrade, hLowGrade⟩
  have hLo := indepNum_ge_nine_of_no_safe_fourteen hG hNo14
  have hHi := indepNum_le_thirteen_of_no_safe_fourteen hNoSafe
  have hCases : G.indepNum = 9 ∨ G.indepNum = 10 ∨ G.indepNum = 11 ∨
      G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h | h | h | h | h
  · exact six_highs_independence_nine_impossible hG hNo14 hSix h hHighGrade hLowGrade
  · exact c.ten_impossible h
  · exact c.eleven_impossible h
  · exact c.twelve_impossible h
  · exact c.thirteen_impossible h

theorem transversal_le_53_of_at_most_six_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 6) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_at_most_six_highs hG hHigh)

#print axioms transversal_le_53_of_at_most_six_highs

end Erdos151.Order67
