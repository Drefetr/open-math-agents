import Order67TenResidueBaseData
import Order67HighMaskCode
import Order67TenResidueBareShapes

/-! Numeric definitions for six-vertex bare-pin base coverage. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- Lexicographic increasing pairs in the fifteen-bit base encoding. -/
def residueBasePairs : Fin 15 → Fin 6 × Fin 6 := ![
  (0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4),
  (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]

private def residueBaseIndex : Fin 6 → Fin 6 → Fin 15 := ![
  ![0,0,1,2,3,4], ![0,0,5,6,7,8], ![1,5,0,9,10,11],
  ![2,6,9,0,12,13], ![3,7,10,12,0,14], ![4,8,11,13,14,0]]

/-- The edge test in a numeric base code. -/
def residueBaseAdj (code : Nat) (i j : Fin 6) : Bool :=
  decide (i ≠ j) && code.testBit (residueBaseIndex i j).val

/-- Lexicographic code of the graph induced by the six labels. -/
def residueBaseCode (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] : Nat :=
  rootMaskCode (univ.filter fun k : Fin 15 => G.Adj (residueBasePairs k).1 (residueBasePairs k).2)

theorem residueBaseCode_bound (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    residueBaseCode G < 32768 := by
  have h := rootMaskCode_bound (univ.filter fun k : Fin 15 => G.Adj (residueBasePairs k).1 (residueBasePairs k).2)
  exact h

/-- The numeric edge test agrees with every edge of the six-vertex graph. -/
theorem residueBaseCode_adj (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (i j : Fin 6) :
    residueBaseAdj (residueBaseCode G) i j = true ↔ G.Adj i j := by
  by_cases hij : i = j
  · subst j
    simp [residueBaseAdj, G.irrefl]
  · simp only [residueBaseAdj, hij, not_false_eq_true, decide_true, Bool.true_and,
      residueBaseCode, rootMaskCode_testBit, decide_eq_true_eq, mem_filter, mem_univ, true_and]
    fin_cases i <;> fin_cases j <;> simp [residueBaseIndex, residueBasePairs, G.adj_comm]
    all_goals exact G.adj_comm _ _

private def residueFourMasks : List Nat :=
  [615,1195,2355,4301,8533,16793,5646,10774,19482,28700,5856,11104,19872,29120,32256]

private def residueBareMasksMatching : List Nat :=
  [34,68,136,272,6,96,5120,10240,24,384,3072,12288]

private def residueBareMasksPaths : List Nat :=
  [34,68,136,272,129,1026,4100,16400,6,96,5120,10240,18,288,8704,17408]

/-- Numeric test for the pinned bare edges and absence of a clique or
independent set of size four. -/
def residueBaseGood (pins : Nat) (bareMasks : List Nat) (code : Nat) : Bool :=
  (code &&& pins == pins) &&
    bareMasks.all (fun b => (code &&& b) != b) &&
    residueFourMasks.all (fun b => (code &&& b) != 0 && (code &&& b) != b)

def residueMatchingBaseGood : Nat → Bool := residueBaseGood 16897 residueBareMasksMatching
def residuePathsBaseGood : Nat → Bool := residueBaseGood 2569 residueBareMasksPaths

/-- A certificate must preserve the pin graph and transport every edge bit to
the representative. -/
def residueBaseCertificateValid (pins : Nat) (reps : List Nat)
    (c : Nat × Nat × (Fin 6 → Fin 6)) : Prop :=
  c.2.1 ∈ reps ∧ Function.Injective c.2.2 ∧
    (∀ i j, residueBaseAdj pins i j = residueBaseAdj pins (c.2.2 i) (c.2.2 j)) ∧
    (∀ i j, residueBaseAdj c.1 i j = residueBaseAdj c.2.1 (c.2.2 i) (c.2.2 j))

instance (pins : Nat) (reps : List Nat) (c : Nat × Nat × (Fin 6 → Fin 6)) :
    Decidable (residueBaseCertificateValid pins reps c) := by
  unfold residueBaseCertificateValid Function.Injective
  infer_instance

end Erdos151.Order67
