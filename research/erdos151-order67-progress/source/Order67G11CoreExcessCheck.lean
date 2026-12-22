import Order67G11CoreSizeNineCheck

/-! Decision trees on triangle-free links of order eight and nine.
A bit in the set C marks adjacency to a second high-degree vertex. -/
namespace Erdos151.Order67.G11Core.Excess
open Nine (atBit put src)

variable {m : Nat}

def pairs (m : Nat) := (List.finRange m).flatMap fun j =>
  ((List.finRange m).filter (fun i => decide (i < j))).map fun i => (i,j)

def code (a : Fin m → Fin m → Bool) : Nat :=
  (pairs m).foldl (fun z p => 2*z+(a p.1 p.2).toNat) 0

def improve (m y n p q : Nat) :=
  let f := src (m:=m) p
  ((List.finRange m).all fun i => f (src q i) == i) &&
    decide (code (m:=m) (fun i j => !(atBit n i j)) < code (fun i j => atBit y (f i) (f j)))

def count (p : Fin m → Bool) := ((List.finRange m).filter p).length

def deg (A : Fin m → Fin m → Bool) (i : Fin m) := count (A i)
def mass (A : Fin m → Fin m → Bool) := ((List.finRange m).map (deg A)).sum

def light (A : Fin m → Fin m → Bool) : Bool :=
  let d := deg A
  let R := List.finRange m
  decide (mass A ≤ 24) &&
    ((R.any fun i => d i == 4) || (R.all fun i => d i != 2) || decide (mass A ≤ 22)) &&
    R.all fun i => (decide (d i ≤ 3) || (d i == 4 && R.any fun j => i != j && d j == 4)) &&
      R.all fun j => i == j ||
        let both := d i == 4 && d j == 4
        let common := fun k => A i k && A j k
        let leaves := count fun k => common k && d k == 2
        if both then !(A i j) && decide (2 ≤ leaves) &&
          R.all (fun k => !(common k) || d k == 2)
        else decide (leaves ≤ 1)

def touch (A : Fin m → Fin m → Bool) (i : Fin m) :=
  count fun j => A i j && deg A j == 4

def paid (A : Fin m → Fin m → Bool) (C : Fin m → Bool) (i : Fin m) :=
  C i && deg A i != 4 && decide (0 < touch A i)

def quota (A : Fin m → Fin m → Bool) (C : Fin m → Bool) :=
  (!((List.finRange m).all fun i =>
    if deg A i == 4 then C i && decide (2 ≤ count (fun j => A i j && C j))
    else !(C i) || decide (touch A i ≤ 1))) ||
  decide (mass A < 27 + count (paid A C))

def heavy (A : Fin m → Fin m → Bool) : Bool :=
  let R := List.finRange m
  decide (mass A < 27) ||
    ((R.all fun i => (R.any (fun j => j != i && decide (4 ≤ deg A j))) ||
      (deg A i == 4 && mass A == 28)) &&
    ((R.any fun i => decide (5 ≤ deg A i)) ||
      (List.range (2^m)).all fun s => quota A (fun i => s.testBit i.val)))

inductive Tree (m : Nat) where
  | fork (i j : Fin m) (a b : Tree m)
  | reject (p q : Nat)
  | triangle (i j k : Fin m)
  | near (s : Nat) (a b : Fin m)
  | tiny (i : Fin m)
  | profile

def valid (y n : Nat) : Tree m → Bool
  | .fork i j a b => valid (put y i j) n a && valid y (put n i j) b
  | .reject p q => improve m y n p q
  | .triangle i j k => atBit y i j && atBit y i k && atBit y j k
  | .near s a b => (List.finRange m).all fun i => (List.finRange m).all fun j =>
      i == j || atBit n i j || s.testBit i.val != s.testBit j.val ||
        (i == a && j == b) || (i == b && j == a)
  | .tiny i => decide (count (fun j => i != j && !(atBit n i j)) < 2)
  | .profile =>
    ((List.finRange m).all fun i => (List.finRange m).all fun j =>
      i == j || atBit y i j || atBit n i j) &&
    let A := fun i j : Fin m => i != j && atBit y i j
    if m == 8 then light A else heavy A

theorem compose {y n : Nat} {i j : Fin m} {a b : Tree m}
    (u : valid (put y i j) n a = true) (v : valid y (put n i j) b = true) :
    valid y n (.fork i j a b) = true := by rw [valid,u,v]; rfl

end Erdos151.Order67.G11Core.Excess
