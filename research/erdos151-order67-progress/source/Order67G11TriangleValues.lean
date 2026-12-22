import Order67Generalisation11TriangleData

namespace Erdos151.Order67.G11
open TriangleFloor

/-- The elementary comparison row. In the supported range, a missing index
means that the corresponding triangle-free graph is impossible. -/
def triangleRow : Nat → List Nat
  | 0 => [0]
  | 1 => floors1
  | 2 => floors2
  | 3 => floors3
  | 4 => floors4
  | 5 => floors5
  | 6 => floors6
  | 7 => floors7
  | 8 => floors8
  | 9 => floors9
  | 10 => floors10
  | 11 => floors11
  | 12 => floors12
  | 13 => floors13
  | _ => []

end Erdos151.Order67.G11
