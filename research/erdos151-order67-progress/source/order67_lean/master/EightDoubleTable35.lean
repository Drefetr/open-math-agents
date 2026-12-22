import order67_lean.master.TriangleSupply35
import order67_lean.master.TriangleSlack35
import order67_lean.master.LinkLower

/-! With eight double groups an uncovered vertex has at most one
high neighbour. Charge the three physical bounds to one triangle. -/
namespace Erdos151.Order67.Master.EightDouble
open Reduction Exterior41 LowerPrices Lower33 LowerDensity
open private incident_link from order67_lean.master.LinkLower

structure Profile where
  d : Nat
  b : Nat
  t : Nat
deriving DecidableEq

def profiles : List Profile :=
  (List.range 6).flatMap fun b => [⟨12,b,0⟩,⟨13,b,0⟩] ++
    (if 0 < b then [⟨13,b,1⟩] else [])

def h (x : Profile) : Nat := x.d - x.b
def r (x : Profile) : Int := (x.b : Int) - x.t
def loss (x : Profile) : Int := 18 - (x.d : Int) - x.b

def cap (x y z : Profile) : Int :=
  (17*(h x : Int) + 8*r x + 24*x.t - loss y - loss z - contacts x.d x.b) / 2

def charge (x : Profile) (k : Int) : Int :=
  488 + 1680*((h x : Int)-8) +
    max (189*(h x : Int) + 154 - 370*k)
     (max (288 - 12*(h x : Int) - 236*k) (552 - 276*(h x : Int) - 104*k))

def test (x y z : Profile) : Bool :=
  let i := cap x y z
  let j := cap y z x
  let k := cap z x y
  decide (37 ≤ x.d + y.d + z.d →
    (h x : Int) ≤ i → (h y : Int) ≤ j → (h z : Int) ≤ k →
    49 ≤ i+j+k+r x+r y+r z →
    10 ≤ h x ∧ 10 ≤ h y ∧ 10 ≤ h z ∧
      9208 < charge x i + charge y j + charge z k)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem checked : (profiles.all fun x => profiles.all fun y =>
    profiles.all (test x y)) = true := by decide +kernel

end Erdos151.Order67.Master.EightDouble
