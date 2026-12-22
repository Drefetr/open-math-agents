import Order67TwelveHighTwelvePositiveEight
import Order67TwelveHighTwelveNoEightAllSeven
import Order67TwelveHighTwelveNoEightMixed
import Order67TwelveHighTwelveNoEightStart
import Order67LowBareConcentration

/-! The order-67 twelve-high case at ordinary independence twelve. -/
namespace Erdos151.Order67

open Finset SimpleGraph ElevenHighThirteen

open Classical in
theorem safe_fourteen_of_twelve_highs_of_independence_twelve_of_no_eight_spoke_high
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 12)
    (hAlpha : G.indepNum = 12)
    (hEight : ¬ (TwelveHighUpper.eightSpokeHighs G (univ.filter fun v => 6 ≤ bareDegree G v)).Nonempty) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH12 : H.card = 12 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ v, hLarge⟩)
  let c : TwelveHighUpper.Context G H :=
    ⟨⟨hG, hNo14, hH12.le.trans (by decide), hLow,
      fun v _ => bare_low_spokes_le_eight hG hNo14 hLow v⟩, hH12, by omega⟩
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 7 := by
    have hCap : spokes G H v ≤ 8 := c.many.spokesCap v hv
    by_contra! hMore
    have hEq : spokes G H v = 8 := by omega
    exact hEight ⟨v, mem_filter.mpr ⟨hv, hEq⟩⟩
  have hSeven (v : Fin 67) (hv : v ∈ H) (hs : spokes G H v = 7) : bareDegree G v ≤ 8 :=
    c.no_eight_seven_spoke_grade_le_eight hSpokes hAlpha hv hs
  have hEleven (v : Fin 67) (hv : v ∈ H) (hb : bareDegree G v = 11) : spokes G H v ≤ 3 :=
    c.no_eight_grade_eleven_spokes_le_three hSpokes hAlpha hv hb
  exact c.no_eight_impossible_when_all_seven hAlpha
    (fun _ hv => c.no_eight_all_highs_seven_spokes hAlpha hSpokes hSeven hEleven hv) hSeven

#print axioms safe_fourteen_of_twelve_highs_of_independence_twelve_of_no_eight_spoke_high

open Classical in
theorem safe_fourteen_of_twelve_highs_of_independence_twelve {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 12) (hAlpha : G.indepNum = 12) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  by_cases hEight : (TwelveHighUpper.eightSpokeHighs G H).Nonempty
  · exact safe_fourteen_of_twelve_highs_of_independence_twelve_of_eight_spoke_high hG hHigh hAlpha hEight
  · exact safe_fourteen_of_twelve_highs_of_independence_twelve_of_no_eight_spoke_high hG hHigh hAlpha hEight

theorem transversal_le_53_of_twelve_highs_of_independence_twelve {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 12) (hAlpha : G.indepNum = 12) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_twelve_highs_of_independence_twelve hG hHigh hAlpha)

#print axioms transversal_le_53_of_twelve_highs_of_independence_twelve

end Erdos151.Order67
