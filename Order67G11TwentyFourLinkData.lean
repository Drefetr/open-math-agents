import Order67G11OfferCheck

/-! Strengthen the minimum-degree-three case by counting edges from a
maximum independent set and two-step walks. -/
namespace Erdos151.Order67.G11.TwentyFour

def minThree (h k : Nat) : Nat :=
  max (3*k) ((h*(h-1+3*k) + (2*(k+3)-1))/(2*(k+3)))

def minLink (h k m : Nat) : Nat :=
  let old := fullLow h k m
  if k+3 ≤ h then max old (min (minThree h k) (2*h-5+(h-3-k)^2)) else old

end Erdos151.Order67.G11.TwentyFour
