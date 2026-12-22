import Order67G11EightScan
import Order67G11FuelPay

/-! For the comparison at nine heavy vertices, charge the
stronger active-root gain only at types (13,5,3) and (13,5,4).
The two small-excess requirements separate the presence of a hit
from its absence. -/
namespace Erdos151.Order67.G11.Nine
open Eight (Plan Schedule)

def reqHit9 : TwentyFive.Requirement := ⟨240,0,606,324,405,921678,0,0,false⟩
def reqNoHit9 : TwentyFive.Requirement := ⟨240,0,606,324,405,921138,0,0,true⟩
def reqMid9 : TwentyFive.Requirement := ⟨200,282,267,324,528,790758,0,0,false⟩

def tax (small _f : Bool) (d b _t : Nat) := if small then Seven.levy d b else 0

def active (L : Band.System) (rho : Nat) (f : Bool) (d b t : Nat) :=
  if f ∧ d = 13 ∧ b = 5 ∧ t ≤ 4 then Triple.difference (Pure.entry L f d b t) rho else 0

def plan (P : Schedule) : Plan := { Eight.plan P with
  bonus := fun L rho f d b t => P.bonus L f d b t + active L rho f d b t
  tax := tax P.small }

abbrev scan (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small : Bool) (a c : Nat) (use130 : Bool) (l h : Nat) :=
  Eight.test K T rho zRate (plan ⟨small,a,c,use130,l,h⟩) (Seven.unrestricted r)

abbrev Valid (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small : Bool) (a c : Nat) (use130 : Bool) (l h : Nat) :=
  Eight.Passed K T rho zRate (plan ⟨small,a,c,use130,l,h⟩) (Seven.unrestricted r)

abbrev population := Seven.population

end Erdos151.Order67.G11.Nine
