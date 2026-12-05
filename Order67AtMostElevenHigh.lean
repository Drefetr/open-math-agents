import Order67AtMostTenHigh
import Order67ElevenHighElevenComplete
import Order67ElevenHighNineComplete
import Order67ElevenHighTenComplete
import Order67ElevenHighThirteenComplete
import Order67ElevenHighTwelveComplete

/-! The order-67 safe-set and clique transversal bounds for at most eleven highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_of_at_most_eleven_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 11) : ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_cases hTen : highCount G ≤ 10
  · exact safe_fourteen_of_at_most_ten_highs hG hTen
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  have hEleven : highCount G = 11 := by omega
  have hLo := indepNum_ge_nine_of_no_safe_fourteen hG hNo14
  have hHi := indepNum_le_thirteen_of_no_safe_fourteen hNoSafe
  have hCases : G.indepNum = 9 ∨ G.indepNum = 10 ∨ G.indepNum = 11 ∨
      G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h | h | h | h | h
  · exact hNoSafe (safe_fourteen_of_eleven_highs_of_independence_nine hG hEleven h)
  · exact hNoSafe (safe_fourteen_of_eleven_highs_of_independence_ten hG hEleven h)
  · exact hNoSafe (safe_fourteen_of_eleven_highs_of_independence_eleven hG hEleven h)
  · exact hNoSafe (safe_fourteen_of_eleven_highs_of_independence_twelve hG hEleven h)
  · exact hNoSafe (safe_fourteen_of_eleven_highs_of_independence_thirteen hG hEleven h)

theorem transversal_le_53_of_at_most_eleven_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 11) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_at_most_eleven_highs hG hHigh)

#print axioms transversal_le_53_of_at_most_eleven_highs

end Erdos151.Order67
