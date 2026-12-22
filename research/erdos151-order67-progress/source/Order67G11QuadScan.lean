import Order67G11QuadTerms
import Order67G11ExtendedScan

namespace Erdos151.Order67.G11.Quad

abbrev scan (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small strong10 : Bool) :=
  Extended.scan K T rho (terms zRate small strong10) r

abbrev Valid (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small strong10 : Bool) :=
  Extended.Valid K T rho (terms zRate small strong10) r

abbrev population (K : Nat) (T : TwentyFive.Offer) (zRate : Nat) (r : TwentyFive.Requirement)
    (x : Nat) :=
  Extended.population K T zRate r 29 x

end Erdos151.Order67.G11.Quad
