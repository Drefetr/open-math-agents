import Order67AtMostSixHigh
import Order67SevenHighHigherRanks
import Order67SevenHighNine
import Order67SevenHighTen

/-! Close the order-67 safe-set bound with at most seven high vertices. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_of_at_most_seven_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 7) : ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_cases hSix : highCount G ≤ 6
  · exact safe_fourteen_of_at_most_six_highs hG hSix
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := univ.filter fun v => 6 ≤ bareDegree G v
  have hSeven : H.card = 7 := by
    change H.card ≤ 7 at hHigh
    change ¬ H.card ≤ 6 at hSix
    omega
  have hHighGrade (v : Fin 67) (hv : v ∈ H) : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
  have hLowGrade (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  have hLo := indepNum_ge_nine_of_no_safe_fourteen hG hNo14
  have hHi := indepNum_le_thirteen_of_no_safe_fourteen hNoSafe
  by_cases hNine : G.indepNum = 9
  · exact seven_highs_independence_nine_impossible hG hNo14 hSeven hNine hHighGrade hLowGrade
  by_cases hTen : G.indepNum = 10
  · exact seven_high_independence_ten_impossible hG hNo14 hSeven hTen hLowGrade
  let c : SevenHighHigher.Context G H := ⟨hG, hNo14, hSeven, hHighGrade, hLowGrade⟩
  exact c.higher_independence_impossible rfl (by omega)

theorem transversal_le_53_of_at_most_seven_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 7) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_at_most_seven_highs hG hHigh)

#print axioms transversal_le_53_of_at_most_seven_highs

end Erdos151.Order67
