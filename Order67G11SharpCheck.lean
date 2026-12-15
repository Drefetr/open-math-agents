import Order67G11TopCheck

/-! Clipped scores for arbitrary child stages and the refined top stage.
The marked part of the high-root budget costs c per incidence. -/
namespace Erdos151.Order67.G11
open G12

def allContactAt (n s d b t m : Nat) : Int :=
  Int.ofNat (allCost d b m) - strongContactFloorAt n s d b - clipCost b t

def highContactAt (n s c d b t : Nat) : Int :=
  Int.ofNat (2*t*(b-1) + if 6 ≤ b then c*(d-b) else 0) -
    Int.ofNat (if 6 ≤ b then strongContactFloorAt n s d b else 0) - clipCost b t

/-- Three small saturated links supporting tighter edge bounds. -/
def sharpLow (h k m : Nat) : Nat :=
  if (h,k) = (8,4) then max m 12 else
  if (h,k) = (8,5) then max m 11 else
  if (h,k) = (7,4) then max m 9 else m

end Erdos151.Order67.G11
