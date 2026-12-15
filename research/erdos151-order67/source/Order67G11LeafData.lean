import Order67G11PoolData
namespace Erdos151.Order67.G11Core

/-- Triple the star allowance to count two units per degree-two marked root. -/
def leafBonus (d b k : Nat) : Nat :=
  3*starBonus d b k + if d-b = 2 then 2 else 0

end Erdos151.Order67.G11Core
