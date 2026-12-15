import Order67G11CoreSizeCheck

/-! A canonical eight-position decision tree. Each rejection supplies a
permutation whose forced edges already outweigh all possible edges in
the current order. -/
namespace Erdos151.Order67.G11Core.Orient.Eight
abbrev V := Fin 8

def pairs : List (V × V) := [
  (0,1),
  (0,2),(1,2),
  (0,3),(1,3),(2,3),
  (0,4),(1,4),(2,4),(3,4),
  (0,5),(1,5),(2,5),(3,5),(4,5),
  (0,6),(1,6),(2,6),(3,6),(4,6),(5,6),
  (0,7),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7)]

def code (a : V → V → Bool) : Nat :=
  pairs.foldl (fun z p => 2 * z + (a p.1 p.2).toNat) 0

def perm (p : Nat) (i : V) : V := src p i

def greater (yes no p q : Nat) : Bool :=
  let f := perm p
  ((List.finRange 8).all fun i => f (perm q i) == i) &&
    atBit yes (f 0) (f 1) && atBit yes (f 0) (f 2) && atBit yes (f 1) (f 2) &&
    decide (code (fun i j => !(atBit no i j)) < code (fun i j => atBit yes (f i) (f j)))

inductive Plan where
  | fork (i j : V) (pos neg : Plan)
  | done (t : Tree 8)
  | reject (p q : Nat)

def valid (yes no : Nat) : Plan → Bool
  | .fork i j pos neg => valid (put yes i j) no pos && valid yes (put no i j) neg
  | .done t => check yes no t
  | .reject p q => greater yes no p q

end Erdos151.Order67.G11Core.Orient.Eight
