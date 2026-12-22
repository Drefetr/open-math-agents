import Order67G11CoreExcessCheck

/-! A branch records one adjacency decision. A completed labelled graph
must occur in the catalogue unless it violates a clique bound or admits
a permutation with a strictly larger adjacency code. -/
namespace Erdos151.Order67.G11.ZeroAtlas
open G11Core
open G11Core.Nine (atBit put)

inductive Cut (n : Nat) where
  | fork (i j : Fin n) (yes no : Cut n)
  | reject (p q : Nat)
  | four (i j k l : Fin n)
  | independent (i j k : Fin n)
  | accept

variable {n : Nat}

def valid (C : List Nat) (y z : Nat) : Cut n → Bool
  | .fork i j a b => valid C (put y i j) z a && valid C y (put z i j) b
  | .reject p q => Excess.improve n y z p q
  | .four i j k l =>
    atBit y i j && atBit y i k && atBit y i l && atBit y j k && atBit y j l && atBit y k l
  | .independent i j k =>
    i != j && i != k && j != k && atBit z i j && atBit z i k && atBit z j k
  | .accept => C.contains y && (List.finRange n).all fun i =>
    (List.finRange n).all fun j => i == j || atBit y i j || atBit z i j

theorem join {C : List Nat} {y z : Nat} {i j : Fin n} {a b : Cut n}
    (u : valid C (put y i j) z a = true) (v : valid C y (put z i j) b = true) :
    valid C y z (.fork i j a b) = true := by rw [valid,u,v]; rfl

end Erdos151.Order67.G11.ZeroAtlas
