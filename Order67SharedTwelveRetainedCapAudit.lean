import Order67TwelveHighUpperInitial

/-! Thirteen-high, rank-twelve retained-contact cap, independent of terminal cases. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

/-- At thirteen highs and independence twelve, if each high has at most seven
low bare spokes, an omitted high receives at most two selected low bare contacts
from a maximum independent twelve-set. -/
theorem thirteen_high_twelve_retained_contacts_le_two
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hu : u ∈ H \ J) :
    bareContacts G (J \ H) u ≤ 2 := by
  classical
  have hLocal := ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G J :=
    effective_floor_at_local_twelve c.fourFree c.no14 hJ hLocal hJ12
  have hBudget := c.marked_budget hJ hu
  have hDef : (J ∩ H).card ≤ spokeDeficit G H J := by
    have hEach : ∀ v ∈ J ∩ H, 1 ≤ 8 - spokes G H v := by
      intro v hv
      have hs := hSpokes v (mem_inter.mp hv).2
      omega
    have hSum := sum_le_sum hEach
    simpa [spokeDeficit] using hSum
  omega

#print axioms thirteen_high_twelve_retained_contacts_le_two
end Erdos151.Order67