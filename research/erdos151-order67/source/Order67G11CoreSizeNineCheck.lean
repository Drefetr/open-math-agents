import Lean.Elab.Tactic.Omega

/-! A decision tree for orienting a triangle cover. A branch tests one
edge. The positive and negative masks are updated by the checker. -/
namespace Erdos151.Order67.G11Core.Nine
open List

variable {m : Nat}

def idx (i j : Fin m) := 9*i.val + j.val
def put (b : Nat) (i j : Fin m) := (b ||| 2 ^ idx i j) ||| 2 ^ idx j i
def atBit (b : Nat) (i j : Fin m) := b.testBit (idx i j)

def src (w : Nat) (i : Fin m) : Fin m :=
  ⟨(w >>> (4*i.val)) % 16 % m,Nat.mod_lt _ (by have := i.isLt; omega)⟩

def red (w : Nat) (i j : Fin m) : Bool := src w i == j || src w j == i

def checkPairs (m yes no w : Nat) : Bool :=
  (List.finRange m).all fun i =>
    src w i == i || (List.finRange m).all fun j =>
      i == j || src w j == j || red w i j || atBit no i j ||
      src w i == src w j || atBit yes i (src w j) || atBit yes j (src w i)

def checkTriangles (m no w : Nat) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      !(decide (i < j)) || atBit no i j || (List.finRange m).all fun k =>
        !(decide (j < k)) || atBit no j k || atBit no i k ||
        !(red w i j == red w j k && red w j k == red w i k)

inductive Tree (m : Nat) where
  | fork (i j : Fin m) (pos neg : Tree m)
  | four (i j k l : Fin m)
  | leaf (w : Nat)

def check (yes no : Nat) : Tree m → Bool
  | .fork i j pos neg => check (put yes i j) no pos && check yes (put no i j) neg
  | .four i j k l =>
    atBit yes i j && atBit yes i k && atBit yes i l &&
    atBit yes j k && atBit yes j l && atBit yes k l
  | .leaf w => checkPairs m yes no w && checkTriangles m no w

def initial (m : Nat) [NeZero m] : Nat :=
  put (put (put 0 (0 : Fin m) 1) (0 : Fin m) 2) (1 : Fin m) 2

abbrev V := Fin 9

def pairs : List (V × V) := [
  (0,1),
  (0,2),(1,2),
  (0,3),(1,3),(2,3),
  (0,4),(1,4),(2,4),(3,4),
  (0,5),(1,5),(2,5),(3,5),(4,5),
  (0,6),(1,6),(2,6),(3,6),(4,6),(5,6),
  (0,7),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7),
  (0,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8)]

def code (a : V → V → Bool) : Nat :=
  pairs.foldl (fun z p => 2 * z + (a p.1 p.2).toNat) 0

def perm (p : Nat) (i : V) : V := src p i

def greater (yes no p q : Nat) : Bool :=
  let f := perm p
  ((List.finRange 9).all fun i => f (perm q i) == i) &&
    atBit yes (f 0) (f 1) && atBit yes (f 0) (f 2) && atBit yes (f 1) (f 2) &&
    decide (code (fun i j => !(atBit no i j)) < code (fun i j => atBit yes (f i) (f j)))

inductive Plan where
  | fork (i j : V) (pos neg : Plan)
  | done (t : Tree 9)
  | reject (p q : Nat)
  | dense

def valid (yes no : Nat) : Plan → Bool
  | .fork i j pos neg => valid (put yes i j) no pos && valid yes (put no i j) neg
  | .done t => check yes no t
  | .reject p q => greater yes no p q
  | .dense => (List.finRange 9).all fun i =>
      decide (6 ≤ ((List.finRange 9).filter (atBit yes i)).length)

theorem compose {yes no : Nat} {i j : V} {a b : Plan}
    (u : valid (put yes i j) no a = true) (v : valid yes (put no i j) b = true) :
    valid yes no (.fork i j a b) = true := by rw [valid,u,v]; rfl

end Erdos151.Order67.G11Core.Nine
