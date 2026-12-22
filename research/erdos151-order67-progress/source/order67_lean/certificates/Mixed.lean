import order67_lean.certificates.Data

namespace Erdos151.Order67.Certificates.H38
open Sparse

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def mixedPoint : Point := ⟨28, 33, 101, 1, 5, 5, 1378⟩

theorem mixed_test : mixed22.test = true := by decide +kernel

theorem mixed_point : mixed22.atPoint mixedPoint = true := by decide +kernel

/-- Column 12959 is the Y(13,4) vertex. This checks its nine priced entries.
The full-table check independently verifies the lower bound on every column. -/
theorem mixed_attains :
    mixed22.score mixed22.witness =
      379791145217247616 + (-4)*(-859944665964414720) + 4*(-394063388506345088) +
      96*(-2118509929677646) + (-52)*(-37412113564338656) + 104*(-2118509929677646) +
      4*(-317044570962657920) + 9*216111808625036320 + 605992*(-7329918824398) ∧
    mixed22.score mixed22.witness = -290560 := by decide +kernel

theorem mixed_values :
    mixed22.raw mixedPoint = -752414088413696256 ∧
    mixed22.raw mixedPoint - mass*mixed22.low = mixed22.upper ∧
    mixed22.upper = -752414082602496256 ∧
    mixed22.upper / (2*scale) = -37621 ∧
    mixed22.upper % (2*scale) = 5917397503744 := by decide +kernel

/-- Full contradiction with b*q ≥ 0 and q ≥ 1 explicitly present as rows. -/
def mixedRows : List (Row 4) :=
  priceRows (mixed22.raw mixedPoint) mixed22.low ++
    [⟨four 0 0 (-1) 0, 0⟩, ⟨four 0 0 0 (-1), -1⟩]

theorem mixed_refute :
    refute mixedRows [1, 1, 290560, 20000000000000, 752414082602496256] = true := by
  decide +kernel

theorem mixed_infeasible {x : Coeff 4} (hx : Feasible mixedRows x) : False :=
  refute_sound mixed_refute hx

theorem mixed_bound {allowed : Nat → Prop} {b : Int}
    (cols : ∀ c, allowed c → mixed22.good c = true)
    (h : Realizes mixed22 mixedPoint b allowed) : b ≤ -37621 :=
  bound mixed_test mixed_point cols h

end Erdos151.Order67.Certificates.H38
