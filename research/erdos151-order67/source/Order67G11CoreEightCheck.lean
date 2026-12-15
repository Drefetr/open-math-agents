import Order67G11CoreSixCheck

/-! Charges in the link of a degree-eight or degree-nine vertex. At a
degree-nine vertex count edges between two light vertices with exactly
one of link degree four. The corresponding triangle is paid at one
light endpoint, selected by the codegree of its edge to the other. -/
namespace Erdos151.Order67.G11Core.Eight
open Excess
open Nine (atBit put)
variable {m : Nat}

abbrev Net (m : Nat) := Fin m → Fin m → Bool

def weight (q : Nat) := if q == 2 then 2 else 4

def payment (A : Net m) (H : Fin m → Bool) (i : Fin m) :=
  if H i then count (fun j => A i j && !(H j) && ((deg A i == 4) == (deg A j == 3)))
  else 0

def claim (A : Net m) (H : Fin m → Bool) (i : Fin m) :=
  if !(H i) && deg A i == 4 then count (fun j => A i j && !(H j) && deg A j != 4)
  else 0

def fees (A : Net m) (f : Fin m → Bool) :=
  ((List.finRange m).map fun i => if f i then weight (deg A i) else 0).sum

def short (A : Net m) (H : Fin m → Bool) :=
  !(sparseAt A H) || !((List.finRange m).all fun i => H i || decide (deg A i ≤ 3)) ||
  decide (2 * mass A + ((List.finRange m).map (payment A H)).sum ≤ 34 + fees A H)

def tall (A : Net m) (H : Fin m → Bool) :=
  let L := fun i => !(H i)
  decide (2 * mass A + 4 * count L ≤ 88) ||
  !((List.finRange m).all fun i => H i || decide (deg A i ≤ 4)) ||
  decide (2 * mass A + fees A L ≤ 88 + ((List.finRange m).map (claim A H)).sum)

def verify (A : Net m) :=
  (List.range (2^m)).all fun s =>
    let H := fun i : Fin m => s.testBit i.val
    if m == 8 then short A H else tall A H

def profile (m y : Nat) : Net m := fun i j => i != j && atBit y i j

def validate (ys : List Nat) (y : Nat) : Tree m → Bool
  | .fork i j a b => validate ys (put y i j) a && validate ys y b
  | .profile => ys.contains y
  | _ => true

end Erdos151.Order67.G11Core.Eight
