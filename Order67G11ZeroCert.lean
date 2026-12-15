import Order67G11ZeroCheck

/-! Each terminal exception names an embedding of the octahedron or
a pair of vertex-disjoint triangles with all six edges supported. -/
namespace Erdos151.Order67.G11.ZeroCover
open G11Core.Nine

abbrev Six := Fin 6

def octa (c p : Nat) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    adj 6 c (src p i) (src p j) == decide (i.val/2 ≠ j.val/2)

def twoTriangles (c mask p : Nat) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    i == j || decide (i.val/3 ≠ j.val/3) ||
      (adj 6 c (src p i) (src p j) && atBit mask (src p i) (src p j))

def special (n c mask p : Nat) : Bool :=
  n == 6 && ((List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    src p i != src p j || i == j) && (octa c p || twoTriangles c mask p)

structure Entry (n : Nat) where
  code : Nat
  weights : List Nat
  exceptions : List (Nat × Nat)
  proof : Plan n

def Entry.passes {n : Nat} (q : Entry n) : Bool :=
  check n q.code (2*n-5) q.weights (q.exceptions.map Prod.fst) q.proof &&
    q.exceptions.all fun p => special n q.code p.1 p.2

end Erdos151.Order67.G11.ZeroCover
