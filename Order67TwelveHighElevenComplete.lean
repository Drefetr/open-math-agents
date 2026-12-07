import Order67TwelveHighElevenSevenEndgame
import Order67TwelveHighElevenSixComplete
import Order67TwelveHighElevenIsolatedClose

/-! The order-67 twelve-high case at ordinary independence eleven. -/
namespace Erdos151.Order67

open Finset SimpleGraph ElevenHighThirteen

open Classical in
theorem safe_fourteen_of_twelve_highs_of_independence_eleven {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 12) (hAlpha : G.indepNum = 11) :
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
  let c : TwelveHighEleven.Context G H := ⟨hG, hNo14, hH12, hLow, hAlpha⟩
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 7 := by
    have hCap := c.spokes_at_most_eight hv
    by_contra! hMore
    exact c.no_eight_spoke_high hv (by omega)
  by_cases hSeven : ∃ v ∈ H, spokes G H v = 7
  · obtain ⟨v, hv, hs⟩ := hSeven
    exact c.seven_spokes_impossible hSpokes hv hs
  · exact c.six_spokes_impossible (fun v hv => by
      have hCap := hSpokes v hv
      have hNe : spokes G H v ≠ 7 := fun h => hSeven ⟨v, hv, h⟩
      omega)

theorem transversal_le_53_of_twelve_highs_of_independence_eleven {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 12) (hAlpha : G.indepNum = 11) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_twelve_highs_of_independence_eleven hG hHigh hAlpha)

#print axioms transversal_le_53_of_twelve_highs_of_independence_eleven

end Erdos151.Order67
