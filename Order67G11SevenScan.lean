import Order67G11SevenTerms
import Order67G11ExtendedScan

namespace Erdos151.Order67.G11.Seven

abbrev scan (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small : Bool) (cut126 cut128 : Nat) :=
  Extended.scan K T rho (terms zRate small cut126 cut128) (unrestricted r)

abbrev Valid (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small : Bool) (cut126 cut128 : Nat) :=
  Extended.Valid K T rho (terms zRate small cut126 cut128) (unrestricted r)

abbrev population (K : Nat) (T : TwentyFive.Offer) (zRate : Nat) (r : TwentyFive.Requirement)
    (zFloor x : Nat) :=
  Extended.population K T zRate (unrestricted r) zFloor x

end Erdos151.Order67.G11.Seven
