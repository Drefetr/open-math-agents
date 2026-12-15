/-! Minimal loss of marked excess when c vertices leave the live set. -/
namespace Erdos151.Order67.G11Core

def energyDrop (c : Nat) : Nat :=
  if 21 ≤ c then 2 else max 8 (8*c - 2*(c*c/3))

end Erdos151.Order67.G11Core
