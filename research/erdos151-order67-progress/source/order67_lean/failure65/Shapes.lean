import order67_lean.exterior41.Exterior41

/-! The ordered walks used to colour the four-edge boundary. The first and
last vertices may coincide. Isolates need no representation in the walk. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

def PairEdge (a b i j : V) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)

structure Shape (K : Host) (X : Set67) (a b c d e : V) : Prop where
  xa : X a
  xb : X b
  xc : X c
  xd : X d
  xe : X e
  ab : K.adj a b
  bc : K.adj b c
  cd : K.adj c d
  de : K.adj d e
  ac : a ≠ c
  bd : b ≠ d
  ce : c ≠ e
  cover : ∀ i j, X i → X j → K.adj i j →
    PairEdge a b i j ∨ PairEdge b c i j ∨ PairEdge c d i j ∨ PairEdge d e i j

end Erdos151.Order67.Failure
