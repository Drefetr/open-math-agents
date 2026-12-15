import Lean.Elab.Tactic.Omega

/-! A decision tree for orienting a triangle cover. A branch tests one
edge. The positive and negative masks are updated by the checker. -/
namespace Erdos151.Order67.G11Core.Orient
open List

variable {m : Nat}

def idx (i j : Fin m) := 8*i.val + j.val
def put (b : Nat) (i j : Fin m) := (b ||| 2 ^ idx i j) ||| 2 ^ idx j i
def atBit (b : Nat) (i j : Fin m) := b.testBit (idx i j)

def src (w : Nat) (i : Fin m) : Fin m :=
  ⟨(w >>> (3*i.val)) % 8 % m,Nat.mod_lt _ (by have := i.isLt; omega)⟩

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

end Erdos151.Order67.G11Core.Orient
