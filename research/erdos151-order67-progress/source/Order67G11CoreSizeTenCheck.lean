import Lean.Elab.Tactic.Omega

/-! The positions 9, 8, 7 span a triangle. Adjacencies on the ten
positions are packed into three arrays of 1000 bits each. At coordinate
100*k + 10*i + j the arrays record ij, ik, jk respectively. -/
namespace Erdos151.Order67.G11Core.Ten

abbrev V := Fin 10

def gather (f : V → Nat) : Nat :=
  (f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4) ||| (f 5 ||| f 6 ||| f 7 ||| f 8 ||| f 9)

def row : Nat := gather fun i => 2 ^ (10 * i.val)
def plane : Nat := gather fun i => 2 ^ (100 * i.val)
def ones : Nat := 2^10 - 1

def band (a b : V) : Nat :=
  (plane <<< (10*a.val+b.val)) |||
  (ones <<< (1000+100*b.val+10*a.val)) |||
  (row <<< (2000+100*b.val+a.val))

def put (x : Nat) (a b : V) := x ||| band a b ||| band b a

def initial := put (put (put 0 9 8) 9 7) 8 7
def loops := gather fun i => band i i

def src (w : Nat) (i : V) : V := ⟨(w >>> (4*i.val)) % 16 % 10, Nat.mod_lt _ (by decide)⟩

def red (w : Nat) (i j : V) : Bool := src w i == j || src w j == i

def arrow (a b : V) :=
  band a b ||| (band b a <<< 3000) |||
  (if a == b then ((ones <<< (10*a.val)) ||| (row <<< a.val)) <<< 6000 else 0)

def fill (bits x : Nat) : Bool := x &&& (2^bits-1) == (2^bits-1)

def orient (yes no w : Nat) : Bool :=
  let p := gather fun i => arrow i (src w i)
  let r := p ||| (p >>> 3000)
  let x := r
  let y := r >>> 1000
  let z := r >>> 2000
  let tri := no ||| (no >>> 1000) ||| (no >>> 2000) ||| (x ^^^ y) ||| (x ^^^ z)
  let u := p >>> 1000
  let v := p >>> 2000
  let t := (u &&& v) ||| (u &&& (yes >>> 2000)) ||| (v &&& (yes >>> 1000))
  let heads := no ||| x ||| (p >>> 6000) ||| gather (fun i => t >>> (100*i.val))
  fill 100 heads && fill 1000 tri

def pair (x : Nat) (i j : V) := x.testBit (10*i.val+j.val)

def upper := gather fun i => ((ones ^^^ (2^(i.val+1)-1)) <<< (10*i.val))

def shuffle (x w : Nat) : Nat :=
  let a := gather fun i => ((x >>> (10*(src w i).val)) &&& ones) <<< (10*i.val)
  gather fun j => ((a >>> (src w j).val) &&& row) <<< j.val

def greater (yes no w : Nat) : Bool :=
  let x := shuffle yes w
  fill 10 (gather fun i => 2^(src w i).val) &&
    pair x 9 8 && pair x 9 7 && pair x 8 7 &&
    decide ((no &&& upper) ^^^ upper < (x &&& upper))

def degreeAt (y : Nat) (i : V) := ((List.finRange 10).filter (pair y i)).length
def like (y n : Nat) (i j : V) : Bool :=
  i != j && pair n i j &&
    decide (6 ≤ ((List.finRange 10).filter (fun k => pair y i k && pair y j k)).length)

def blocked (y n : Nat) : Bool :=
  (List.finRange 10).all (fun i => (List.finRange 10).all fun j =>
    decide (i = j ∨ 5 ≤ degreeAt y i ∨ 5 ≤ degreeAt y j)) &&
    decide (64 ≤ ((List.finRange 10).map fun i =>
      degreeAt y i + if ((List.finRange 10).all (pair n i)) ||
        decide (2 ≤ ((List.finRange 10).filter (like y n i)).length) then 1 else 0).sum)

inductive Plan where
  | fork (i j : V) (a b : Plan)
  | leaf (w : Nat)
  | reject (w : Nat)
  | four (i j k l : V)
  | exception

def valid (yes no : Nat) : Plan → Bool
  | .fork i j a b => valid (put yes i j) no a && valid yes (put no i j) b
  | .leaf w => orient yes no w
  | .reject w => greater yes no w
  | .four i j k l => pair yes i j && pair yes i k && pair yes i l &&
      pair yes j k && pair yes j l && pair yes k l
  | .exception => blocked yes no

theorem compose {yes no : Nat} {i j : V} {a b : Plan}
    (u : valid (put yes i j) no a = true) (v : valid yes (put no i j) b = true) :
    valid yes no (.fork i j a b) = true := by rw [valid,u,v]; rfl

end Erdos151.Order67.G11Core.Ten
