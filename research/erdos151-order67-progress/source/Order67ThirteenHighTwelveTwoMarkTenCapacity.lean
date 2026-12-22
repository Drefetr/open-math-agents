import Order67ThirteenHighTwelvePrivateCapacitySplit

/-! The terminal capacity obstruction for the two-mark ten-grade shape. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem two_mark_ten_endpoint_capacity_impossible
    {G : SimpleGraph (Fin 67)} {H I N O : Finset (Fin 67)}
    (e : Endpoint G H I) (hH : H.card = 13)
    (hN : N ⊆ e.J ∩ H) (hN6 : 6 ≤ N.card)
    (hO : O ⊆ H \ e.J) (hO2 : 2 ≤ O.card)
    (hNpriv : ∀ z ∈ N, 5 ≤ (highBarePrivateFiber G H z).card)
    (hOpriv : ∀ z ∈ O, 5 ≤ (highBarePrivateFiber G H z).card)
    (hDemand : 64 ≤ ∑ z ∈ e.J ∩ H, spokes G H z)
    (hEx : e.lowExcess ≤ 1) : False := by
  have hCap := selected_spokes_private_capacity e hN hO
  have hLow : (lows H).card = 54 := by
    simp [lows,card_sdiff_of_subset (subset_univ H),hH]
  have hNsum := sum_le_sum hNpriv
  have hOsum := sum_le_sum hOpriv
  simp only [sum_const,smul_eq_mul] at hNsum hOsum
  omega

#print axioms two_mark_ten_endpoint_capacity_impossible
end Erdos151.Order67.AfterIsolation
