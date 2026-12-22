import Order67ThirteenHighTwelveTwoMarkPrivateLowPool
import Order67ThirteenHighTwelveTwoMarkSpokeDemand

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

/-- Five omitted highs with four private lows each and four selected highs
with three each exceed the available low vertices at a zero-excess support. -/
theorem two_mark_five_four_private_impossible
    (e : LocalEndpoint.Endpoint G H I) (hH : H.card = 13) (hEx : e.lowExcess = 0)
    {P Q : Finset (Fin 67)} (hP : Disjoint P (e.J ∩ H)) (hQ : Q ⊆ e.J ∩ H)
    (hPQ : Disjoint P Q) (hP5 : P.card = 5) (hQ4 : Q.card = 4)
    (hPrivateP : ∀ p ∈ P, 4 ≤ (privateHighLows G H p).card)
    (hPrivateQ : ∀ q ∈ Q, 3 ≤ (privateHighLows G H q).card)
    (hSpokes : 58 ≤ ∑ z ∈ e.J ∩ H, spokes G H z) : False := by
  have hPSum : 20 ≤ ∑ p ∈ P, (privateHighLows G H p).card := by
    have hh := sum_le_sum hPrivateP
    simp only [sum_const,smul_eq_mul,hP5] at hh
    omega
  have hQSum : 12 ≤ ∑ q ∈ Q, (privateHighLows G H q).card := by
    have hh := sum_le_sum hPrivateQ
    simp only [sum_const,smul_eq_mul,hQ4] at hh
    omega
  exact two_mark_private_low_pool_impossible e hH hEx hP hQ hPQ hPSum hQSum hSpokes

#print axioms two_mark_five_four_private_impossible
end Erdos151.Order67.AfterIsolation
