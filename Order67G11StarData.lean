import Order67G11StrongContact

/-! A star in the physical link needs additional bare incidences at
marked neighbours. Both quantities are measured in undoubled units. -/
namespace Erdos151.Order67.G11

def starDemand (d b k t ell : Nat) : Nat :=
  if k + 1 = d-b then ell/2 - (4*(b-t) + 12*t + 3*(d-b) + 21) else 0

def starBalance (d b k t ell : Nat) : Int :=
  Int.ofNat ((d-b)*(b-5)) - Int.ofNat (starDemand d b k t ell)

end Erdos151.Order67.G11
