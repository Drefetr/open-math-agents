import Mathlib.Tactic

/-! Boolean enumeration for the six-center terminal obstruction. -/

namespace Erdos151.Order67.ThirteenHighThirteen

private def centerVertices : List Nat := List.range 6

private def centerEdge (mask i j : Nat) : Bool :=
  let a := min i j
  let b := max i j
  a != b && mask.testBit (b * (b - 1) / 2 + a)

private def centerDegree (mask i : Nat) : Nat :=
  (centerVertices.filter (centerEdge mask i)).length

private def centerPair (mask i j : Nat) : Bool :=
  i != j && !centerEdge mask i j &&
    ((centerDegree mask i == 3 && centerDegree mask j == 1) ||
     (centerDegree mask i == 1 && centerDegree mask j == 3)) &&
    centerVertices.all (fun k => k == i || k == j || centerEdge mask k i != centerEdge mask k j)

private def centerCandidate (mask : Nat) : Bool :=
  (centerVertices.all (fun i => centerVertices.any (centerPair mask i)) ||
   centerVertices.all (fun i =>
     ((i == 0 || i == 1) && decide (3 ≤ centerDegree mask i)) ||
     centerVertices.any (fun j =>
       (i == 0 || i == 1 || j == 0 || j == 1) && centerPair mask i j))) &&
  centerVertices.all (fun i => centerVertices.all (fun j => centerVertices.all (fun k =>
    !(centerEdge mask i j && centerEdge mask j k && centerEdge mask k i))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem check_center_blocks (hi : Fin 32) :
    ((List.range 1024).all fun lo => !centerCandidate (1024 * hi.val + lo)) = true := by
  fin_cases hi <;> decide +kernel

#print axioms check_center_blocks

end Erdos151.Order67.ThirteenHighThirteen
