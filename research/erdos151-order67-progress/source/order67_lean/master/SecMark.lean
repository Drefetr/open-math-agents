import order67_lean.master.ThinCheck

/-! Signed marked degree outside the active set. -/
namespace Erdos151.Order67.Master.Across
open LowerPrices

def secMark (p : Key) (d a : Nat) : Int :=
  if p.a then 0 else (if p.high then 1 else -1) * ((d-p.b-a : Nat) : Int)

end Erdos151.Order67.Master.Across
