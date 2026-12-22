import Order67ThirteenHighTwelvePackedCut
import Order67ThirteenHighTwelvePositiveWordCheck

namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def positiveTenCap (d : Nat) : Nat := min (7+d) (if d < 5 then 9 else 10)

def positiveCapArray (a : Array Nat) (marks : Nat) : Array Nat :=
  Array.ofFn (fun j : Fin 13 => if marks.testBit j then 8 else positiveTenCap (pop13 (row a j)))

def positiveReject (a c : Array Nat) (marks root : Nat) : Bool :=
  decide (row c root < 10) || anyBelow (fun i =>
    decide (row c i < max (if marks.testBit i then 8 else 6) (pop13 (row a i)))) 13

def positiveTraceRejected (a : Array Nat) (marks root : Nat) (trace : List (Fin 13)) : Bool :=
  positiveReject a (capsAfter (fun a c => positiveFastRootWindow a c marks) a trace (positiveCapArray a marks)) marks root

def positivePackedTrace (r core inside : Nat) (steps : List (Fin 13)) : Bool :=
  positiveTraceRejected (packedCutRows r core inside) (7 <<< r) 0 steps

end Erdos151.Order67.RankTwelveSupport
