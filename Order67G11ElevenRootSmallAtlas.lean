import Order67G11ZeroAtlasCheck

/-! Order five using the ZeroAtlas canonical prefix check. Catalogue entries are symmetric
adjacency masks with bit 9*i+j for the ordered pair (i,j). -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven.SmallAtlas
open Erdos151.Order67.G11.ZeroAtlas
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def catalog : Nat → List Nat
  | 5 => [895908321822, 344005024286, 827188845070, 275285547534, 620757781022, 689477265934, 552038304270, 551904086534, 827054100998]
  | _ => []

def block0 : Cut 5 :=
  (.fork 0 1
 (.fork 0 2
 (.fork 1 2
 (.fork 0 3
 (.fork 1 3
 (.fork 2 3
 (.four 0 1 2 3)
 (.fork 0 4
 (.fork 1 4
 (.fork 2 4
 (.four 0 1 2 4)
 (.fork 3 4
 (.four 0 1 3 4)
 (.independent 2 3 4)))
 (.fork 2 4
 (.fork 3 4
 .accept
 .accept)
 (.fork 3 4
 (.reject 271120 271120)
 (.independent 2 3 4))))
 (.fork 1 4
 (.reject 274945 274945)
 (.fork 2 4
 (.fork 3 4
 .accept
 .accept)
 (.fork 3 4
 (.reject 271120 271120)
 (.independent 2 3 4))))))
 (.fork 2 3
 (.reject 274720 274720)
 (.fork 0 4
 (.fork 1 4
 (.reject 213520 213520)
 (.fork 2 4
 (.reject 213520 213520)
 (.fork 3 4
 .accept
 (.independent 1 3 4))))
 (.fork 1 4
 (.fork 2 4
 (.reject 213505 213505)
 (.fork 3 4
 .accept
 (.independent 2 3 4)))
 (.fork 2 4
 (.reject 274720 274720)
 (.fork 3 4
 .accept
 (.independent 1 3 4)))))))
 (.fork 1 3
 (.reject 274945 274945)
 (.fork 2 3
 (.reject 274720 274720)
 (.fork 0 4
 (.reject 213520 213520)
 (.fork 1 4
 (.reject 213520 213520)
 (.fork 2 4
 (.reject 213520 213520)
 (.fork 3 4
 .accept
 (.independent 0 3 4))))))))
 (.fork 0 3
 (.fork 1 3
 (.reject 271120 271120)
 (.fork 2 3
 (.reject 274720 274720)
 (.independent 1 2 3)))
 (.fork 1 3
 (.fork 2 3
 (.fork 0 4
 (.reject 213520 213520)
 (.fork 1 4
 (.reject 271105 271105)
 (.fork 2 4
 (.reject 274720 274720)
 (.independent 1 2 4))))
 (.fork 0 4
 (.reject 213520 213520)
 (.fork 1 4
 (.reject 271105 271105)
 (.fork 2 4
 (.fork 3 4
 .accept
 (.independent 0 3 4))
 (.independent 1 2 4)))))
 (.fork 2 3
 (.reject 274720 274720)
 (.independent 1 2 3)))))
 (.fork 1 2
 (.reject 274945 274945)
 (.fork 0 3
 (.reject 271120 271120)
 (.fork 1 3
 (.reject 271120 271120)
 (.fork 2 3
 (.fork 0 4
 (.reject 213520 213520)
 (.fork 1 4
 (.reject 213520 213520)
 (.fork 2 4
 (.reject 266290 266290)
 (.independent 0 2 4))))
 (.independent 0 2 3))))))
 (.fork 0 2
 (.reject 274720 274720)
 (.fork 1 2
 (.reject 274945 274945)
 (.independent 0 1 2))))
theorem ok0 : valid (catalog 5) 0 0 block0 = true := by decide +kernel

def plan5 := block0
theorem checked5 : valid (catalog 5) 0 0 plan5 = true := ok0
#print axioms checked5
end Erdos151.Order67.G11.PureAnchor.Eleven.SmallAtlas
