import Order67ResidualRootCut
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Finite integer checks for the crossing width inequalities. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The maximum size of the common misses of two, three, or four
independent root neighbors. -/
def fourFiveCommonMissCap : Nat → Nat
  | 2 => 8
  | 3 => 3
  | _ => 0

/-- Subtract the root spokes, the link edges, and the lower bound on
nonneighbor edges from the total edge limit. -/
def fourFiveRootWidthBudget (d nonneighborFloor limit : Nat) (neighbors : Array Nat) : Nat :=
  limit - (d + nonneighborFloor + (atlasGraphOfRows (n := d) neighbors).edgeFinset.card)

/-- Nonnegative coefficients for lower bounds on independent sets of
rows, and for the individual upper bounds. -/
structure FourFiveWidthCertificate (d : Nat) where
  scale : Nat
  lower : List (Nat × Finset (Fin d))
  upper : Array Nat

def fourFiveWidthLowerFloor (s d : Nat) (neighbors : Array Nat) (P : Finset (Fin d)) : Nat :=
  if P.card = 1 then ∑ i ∈ P, (d - 1 - residualRootNeighborDegree d neighbors i.val)
  else if 2 ≤ P.card ∧ P.card ≤ 4 then s - fourFiveCommonMissCap P.card else 0

def fourFiveWidthLowerWeightAt {d : Nat} (terms : List (Nat × Finset (Fin d))) (i : Fin d) : Nat :=
  (terms.map fun (a, P) => if i ∈ P then a else 0).sum

def fourFiveWidthIndependentCheck {d : Nat} (neighbors : Array Nat) (P : Finset (Fin d)) : Bool :=
  (List.finRange d).all fun i => (List.finRange d).all fun j =>
    if i ∈ P ∧ j ∈ P then !residualRootAdj neighbors i.val j.val else true

def fourFiveWidthCertificateCheck (s d budget : Nat) (neighbors : Array Nat)
    (certificate : FourFiveWidthCertificate d) : Bool :=
  certificate.lower.all (fun (_, P) => fourFiveWidthIndependentCheck neighbors P) &&
    decide (∀ i : Fin d, fourFiveWidthLowerWeightAt certificate.lower i ≤ certificate.scale + certificate.upper[i.val]?.getD 0) &&
    decide (certificate.scale * budget +
        (∑ i : Fin d, certificate.upper[i.val]?.getD 0 * (12 - residualRootNeighborDegree d neighbors i.val)) <
      (certificate.lower.map fun (a, P) => a * fourFiveWidthLowerFloor s d neighbors P).sum)

/-- An atlas graph is excluded by an independent five-set in the link
or by a weighted width certificate. -/
inductive FourFiveWidthObstruction (d : Nat) where
  | independent (P : Finset (Fin d))
  | width (certificate : FourFiveWidthCertificate d)

def fourFiveWidthObstructionCheck (s d budget : Nat) (neighbors : Array Nat) :
    FourFiveWidthObstruction d → Bool
  | .independent P => fourFiveWidthIndependentCheck neighbors P && decide (P.card = 5)
  | .width certificate => fourFiveWidthCertificateCheck s d budget neighbors certificate

end Erdos151.Order67
