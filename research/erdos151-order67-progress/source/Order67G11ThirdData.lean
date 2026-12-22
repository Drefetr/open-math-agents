import Order67G11PairTable

namespace Erdos151.Order67.G11.Frontier.Transfer

/-- The constant one keeps all charges nonnegative. -/
def psi (d b : Nat) : Nat :=
  Pair.Shape.square.weight b + (if b = 10 ∧ (d = 12 ∨ d = 13) then 3 else 0) +
    (if d - b = 2 then 0 else 1)

end Erdos151.Order67.G11.Frontier.Transfer
