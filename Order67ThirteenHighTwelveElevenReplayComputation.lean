import Order67ThirteenHighTwelvePositivePacked

/-! A numerical entry point for grade-eleven certificates that imports only the finite replay. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def elevenReplayComputation (q r core u inside picks : Nat) : Bool :=
  let a := packedCutRows r core inside
  let marks := (2^q-1) <<< r
  let init := Array.ofFn (fun j : Fin 13 =>
    let d := pop13 (row a j)
    if marks.testBit j then 8 else min (7+d) (if d<5 then 9 else if d<7 then 10 else 11))
  let c := capsAfter (fun a c => positiveFastRootWindow a c marks) a (packedSteps 16 picks) init
  decide (row c u < 11) || anyBelow (fun i =>
    decide (row c i < max (if marks.testBit i then 8 else 6) (pop13 (row a i)))) 13

end Erdos151.Order67.RankTwelveSupport
