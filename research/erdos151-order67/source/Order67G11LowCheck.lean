import Order67G11Check

/-! Excess above twelve on one marked incidence. A link of order h has
degrees in [δ,k] and degree sum at least 2m. In the intermediate case the
line through the endpoint excesses bounds the positive part from above. -/
namespace Erdos151.Order67.G11
open G12

def lowExcess (h k m b : Nat) : Nat :=
  let δ := (h-2)/k+1
  let R := 2*b+h-13
  if k ≤ δ then h*(R-k)
  else if k ≤ R then h*R-2*m
  else (h*k-2*m)*(R-δ)/(k-δ)

def lowContact (d b k m t : Nat) : Int :=
  Int.ofNat (2*(b-t)*(b-10) + lowExcess (d-b) k m b) -
    Int.ofNat (if b < 6 then strongContactFloor d b - (2*(4*(b-t)+9*t)+12*(d-b)) else 0)

end Erdos151.Order67.G11
