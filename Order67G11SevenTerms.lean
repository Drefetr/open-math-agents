import Order67G11ExtendedThresholds
import Order67G11ThirdData

/-! The price for a clipped contact at pure degree ten depends on
two cutoffs. Zero switches off the improvement at that level. The
degree correction applies to the small excess and colourable cases. -/
namespace Erdos151.Order67.G11.Seven
open Frontier.Transfer

def reqSmall7 : TwentyFive.Requirement := ⟨240,0,546,300,405,920718,0,0,false⟩

def unrestricted (r : TwentyFive.Requirement) : TwentyFive.Requirement :=
  {r with oddCap := 0}

def levy (d b : Nat) : Nat := 90 * psi d b

def clip (cut126 cut128 d b t : Nat) : Nat :=
  if d = b then
    if b = 10 then
      if 0 < cut128 ∧ t ≤ cut128 then 4 else if 0 < cut126 ∧ t ≤ cut126 then 2 else 0
    else if b = 11 then 8 else if b = 12 then 4 else 0
  else 0

def terms (zRate : Nat) (small : Bool) (cut126 cut128 : Nat) : Extended.Terms :=
  ⟨Extended.rawPlus, clip cut126 cut128, if small then levy else fun _ _ => 0, zRate⟩

end Erdos151.Order67.G11.Seven
