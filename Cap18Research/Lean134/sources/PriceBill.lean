import GeneralDirectPrices

/-!
# Literal-cap 18 repair bill
The equality to the full envelope is checked on each (degree, bare degree) pair
in the graph bridge. This closed expression keeps kernel price tests small.
-/

namespace Erdos151.Cap18

def bill18 (d b : Nat) : Nat :=
  if d == 18 then 36 else
    max (720 - 38*d + (d-b-6))
      (if d == 16 then 128-2*b else if d ≤ 15 then 630-29*d-5*b else 0)

end Erdos151.Cap18
