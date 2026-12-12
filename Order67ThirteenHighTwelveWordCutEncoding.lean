import Order67ThirteenHighTwelveWordScreen

namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def cutBit (r : ℕ) (outside inside : Array ℕ) (i j : ℕ) : Bool :=
  if i < r then
    if j < r then (row outside i).testBit j else (row inside (j-r)).testBit i
  else
    if j < r then (row inside (i-r)).testBit j else false

def cutWords (r : ℕ) (outside inside : Array ℕ) : Array ℕ :=
  Array.ofFn (fun i : Fin 13 => (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 13 => cutBit r outside inside i j))).toNat)

end Erdos151.Order67.RankTwelveSupport
