import Order67G11ExtendedThresholds

namespace Erdos151.Order67.G11.Quint

def reqSmall5 : TwentyFive.Requirement := ⟨120,0,198,144,225,462264,0,0,false⟩

def levy (b : Nat) := 60 * Pair.Shape.square.weight b

def terms (zRate : Nat) (small strong10 extra10 : Bool) : Extended.Terms :=
  ⟨Extended.rawPlus, Extended.clipPlus strong10 extra10,
    (fun _ => if small then levy else fun _ => 0), zRate⟩

end Erdos151.Order67.G11.Quint
