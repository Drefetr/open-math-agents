import Order67Generalisation12CompactCheck

/-! In a dominating neighbourhood the private neighbours of each anchor
are paid for by its contacts into the neighbourhood, with at most one
additional private neighbour when the extended set is below the cap. -/
namespace Erdos151.Order67.G12

def strongPoolTerm (s d b a : Nat) : Nat :=
  let j := s + 1 - d - a
  2 * (s + 2 + (if j = 1 then 0 else 1)) * a + 2 * b * j + (d - b) * privateCap j

def strongPoolBudget (s d b : Nat) : Nat :=
  ((List.range (s - d + 1)).map (strongPoolTerm s d b)).foldl max 0

def strongContactFloorAt (n s d b : Nat) : Nat :=
  4 * (n - 1 - d) - strongPoolBudget s d b

def strongContactFloor (d b : Nat) : Nat :=
  strongContactFloorAt 67 13 d b

end Erdos151.Order67.G12
