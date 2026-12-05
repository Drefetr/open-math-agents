/-! Adjacency rows of the three triangle-free, independence-at-most-four
graphs with twelve vertices and at most 21 edges. -/
namespace Erdos151.Order67

abbrev triangleFreeTwelveRows21A : Array Nat :=
  #[276, 552, 2177, 1090, 577, 386, 2200, 1124, 3105, 3090, 904, 836]

abbrev triangleFreeTwelveRows21B : Array Nat :=
  #[2066, 1057, 328, 644, 577, 386, 1172, 2152, 2596, 1304, 2626, 1409]

abbrev triangleFreeTwelveRows20 : Array Nat :=
  #[262, 2113, 1153, 400, 2088, 592, 1058, 524, 1545, 2464, 2372, 1554]

def triangleFreeTwelveLowGraphs : List (Array Nat) :=
  [triangleFreeTwelveRows21A, triangleFreeTwelveRows21B, triangleFreeTwelveRows20]

end Erdos151.Order67
