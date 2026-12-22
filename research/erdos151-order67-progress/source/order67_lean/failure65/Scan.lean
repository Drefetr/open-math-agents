import order67_lean.failure65.Tables
import order67_lean.failure65.Charge

namespace Erdos151.Order67.Failure

def possible8 (n : Nat) : Bool := table8.testBit (n % 65521)
def possible9 (n : Nat) : Bool := table9.testBit (n % 65521)

def need (c L : Nat) (i : Fin 11) : Nat :=
  if L.testBit i.val then 0 else
    if width c i ≤ 7 then (if possible9 (sig c L i) then 0 else 1) else 0

def reject (c L : Nat) : List (Fin 11) → Nat → Bool
  | [], _ => false
  | i :: is, r =>
    if L.testBit i.val then
      !possible8 (sig c L i) || reject c L is r
    else decide (r < need c L i) || reject c L is (r - need c L i)

def limit (c : Nat) := (if baseEdges c ≥ 33 then 59 else 60) - baseEdges c

def screen (c L r : Nat) : Bool :=
  (c == 4477199927680392 && L == 505) || reject c L (List.finRange 11) r

def checkCode (c : Nat) : Bool := explore (width c) (screen c) (limit c)

end Erdos151.Order67.Failure
