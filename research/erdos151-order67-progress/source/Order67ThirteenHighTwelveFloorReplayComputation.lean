import Order67ThirteenHighTwelvePositivePacked

/-! Evaluate the marked floor on labelled rows without importing the graph proof. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def floorReplayComputation (q r core inside picks : Nat) : Bool :=
  let a := packedCutRows r core inside
  let marks := (2^q-1) <<< r
  let initial := Array.ofFn (fun j : Fin 13 =>
    let d := pop13 (row a j)
    if marks.testBit j then 8 else min (7+d) (if d<5 then 9 else if d<7 then 10 else 11))
  let c := capsAfter (fun a c => positiveFastRootWindow a c marks) a (packedSteps 16 picks) initial
  anyBelow (fun i =>
    decide (row c i < max (if marks.testBit i then 8 else 6) (pop13 (row a i)))) 13

end Erdos151.Order67.RankTwelveSupport
