import Order67G11QuadTerms
import Order67G11ExtendedColourScan

namespace Erdos151.Order67.G11.Quad.Colour

abbrev scan (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate : Nat)
    (strong10 : Bool) :=
  Extended.Colour.scan K T rho (terms zRate false strong10)

abbrev Valid (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate : Nat)
    (strong10 : Bool) :=
  Extended.Colour.Valid K T rho (terms zRate false strong10)

abbrev population (K : Nat) (T : TwentyFive.Colour.Offer) (zRate : Nat)
    (x E s : Nat) :=
  Extended.Colour.population K T zRate 29 x E s

end Erdos151.Order67.G11.Quad.Colour
