import Order67ElevenAnchorAnchorChoices
import Order67ElevenAnchorTupleMinimum

/-! Executable global necessary conditions for a labeled anchor-mask tuple. -/

namespace Erdos151.Order67

open Finset

def elevenGlobalCoverageCheck {z : Nat} (anchor : Fin 11 → Nat) : Bool :=
  elevenAllFin z fun i => elevenAnyFin 11 fun k => (anchor k).testBit i.val

def elevenGlobalUniqueSet {z : Nat} (anchor : Fin 11 → Nat) (k : Fin 11) : Finset (Fin z) :=
  univ.filter fun i => ((anchor k).testBit i.val &&
    elevenAllFin 11 (fun b => if b = k then true else !(anchor b).testBit i.val)) = true

def elevenGlobalUniqueCheck {z : Nat} (rows : Fin z → Nat)
    (p anchor : Fin 11 → Nat) : Bool :=
  elevenAllFin 11 fun k =>
    let U := elevenGlobalUniqueSet (z := z) anchor k
    decide (p k + U.card ≤ 3 ∧ U.card ≤ 2 ∧ (p k = 2 → U.card ≤ 1) ∧
      (p k = 3 → U.card = 0)) && elevenAnchorCliqueCheck rows (rootMaskCode U)

def elevenGlobalDegreeCheck {z : Nat} (rows : Fin z → Nat)
    (p anchor : Fin 11 → Nat) : Bool :=
  elevenAllFin z fun i =>
    decide ((maskFinset (n := z) (rows i)).card +
      ((univ : Finset (Fin 11)).filter fun k => (anchor k).testBit i.val = true).card +
      ((univ : Finset (Fin 11)).filter fun k => p k = 3).card ≤ 13)

def elevenGlobalBudgetCheck {z : Nat} (rows : Fin z → Nat) (edges : Nat)
    (p anchor : Fin 11 → Nat) : Bool :=
  decide (2 * edges +
    (∑ i : Fin z, ((univ : Finset (Fin 11)).filter fun k =>
      (anchor k).testBit i.val = true).card) +
    (∑ k : Fin 11, elevenLocalPrivateMinimum (n := p k) rows anchor k) ≤ 13 * z)

/-- All global conditions used after generating the individual anchor masks. -/
def elevenGlobalCandidateCheck {z : Nat} (rows : Fin z → Nat) (edges : Nat)
    (p anchor : Fin 11 → Nat) : Bool :=
  elevenGlobalCoverageCheck (z := z) anchor && elevenGlobalUniqueCheck rows p anchor &&
    elevenGlobalDegreeCheck rows p anchor && elevenGlobalBudgetCheck rows edges p anchor

end Erdos151.Order67
