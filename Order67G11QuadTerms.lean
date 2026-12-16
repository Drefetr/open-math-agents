import Order67G11ExtendedThresholds
import Order67G11SquareData

namespace Erdos151.Order67.G11.Quad

def reqSmall4 : TwentyFive.Requirement := ⟨60,0,159,84,90,232092,0,0,false⟩

def levy (b : Nat) := 45 * Frontier.Transfer.chi b

def terms (zRate : Nat) (small strong10 : Bool) : Extended.Terms :=
  ⟨fun _ _ _ => 0, Extended.clipPlus strong10 false,
    (fun _ => if small then levy else fun _ => 0), zRate⟩

end Erdos151.Order67.G11.Quad
