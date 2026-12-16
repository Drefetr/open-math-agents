import Order67G11QuintTerms
import Order67G11ExtendedColourScan

namespace Erdos151.Order67.G11.Quint.Colour

abbrev scan (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate : Nat)
    (strong10 extra10 : Bool) :=
  Extended.Colour.scan K T rho (terms zRate false strong10 extra10)

abbrev Valid (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate : Nat)
    (strong10 extra10 : Bool) :=
  Extended.Colour.Valid K T rho (terms zRate false strong10 extra10)

abbrev population (K : Nat) (T : TwentyFive.Colour.Offer) (zRate : Nat)
    (zFloor x E s : Nat) :=
  Extended.Colour.population K T zRate zFloor x E s

end Erdos151.Order67.G11.Quint.Colour
