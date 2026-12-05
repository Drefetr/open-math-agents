import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The finite graph conditions at ordinary independence nine with nine highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The selected lows, selected high spokes, and capped omitted-high contacts. -/
def nineHighProjectedEffectiveCap (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj]
    (c : Fin 9 → Nat) (S : Finset (Fin 9)) : Nat :=
  5 * (9 - S.card) + (∑ x ∈ S, c x) +
    ∑ y ∈ univ \ S, min 2 ((S.filter (B.Adj y)).card)

def NineHighProjectedCandidate (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj]
    (c : Fin 9 → Nat) (S : Finset (Fin 9)) : Prop :=
  4 ≤ S.card ∧ B.IsIndepSet S ∧ 52 ≤ nineHighProjectedEffectiveCap B c S

instance (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj] (c : Fin 9 → Nat) (S : Finset (Fin 9)) :
    Decidable (NineHighProjectedCandidate B c S) := by
  unfold NineHighProjectedCandidate
  infer_instance

/-- A six-low center permits the pair argument even when the pair has a bare edge. -/
def NineHighPairAvoidanceRequired (B : SimpleGraph (Fin 9)) (c : Fin 9 → Nat)
    (u v : Fin 9) : Prop :=
  c u = 6 ∨ c v = 6 ∨ (¬ B.Adj u v ∧ (3 ≤ c u ∨ 3 ≤ c v))

instance (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj] (c : Fin 9 → Nat) (u v : Fin 9) :
    Decidable (NineHighPairAvoidanceRequired B c u v) := by
  unfold NineHighPairAvoidanceRequired
  infer_instance

/-- A triple contains a center with six low spokes. -/
def NineHighTripleAvoidanceRequired (_B : SimpleGraph (Fin 9)) (c : Fin 9 → Nat)
    (A : Finset (Fin 9)) : Prop :=
  ∃ u ∈ A, c u = 6

instance (B : SimpleGraph (Fin 9)) (c : Fin 9 → Nat) (A : Finset (Fin 9)) :
    Decidable (NineHighTripleAvoidanceRequired B c A) := by
  unfold NineHighTripleAvoidanceRequired
  infer_instance

/-- A grade-seven center starts a two-enlargement chain. At least five old
neighbors survive, with the minimum retained low count charged in each bound. -/
def NineHighProjectedRetention (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj]
    (c : Fin 9 → Nat) (u : Fin 9) (S : Finset (Fin 9)) : Prop :=
  let e := (S.filter (B.Adj u)).card
  let q := 5 - e
  B.degree u - e ≤ 2 ∧ S.card - e ≤ 4 ∧ q ≤ c u ∧ q ≤ 9 - S.card ∧
  52 + (e + q - 2) ≤ 5 * (9 - S.card) + (∑ x ∈ S, (c x + B.degree x)) ∧
  52 + q + min 2 e ≤ nineHighProjectedEffectiveCap B c S + 2

instance (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj]
    (c : Fin 9 → Nat) (u : Fin 9) (S : Finset (Fin 9)) :
    Decidable (NineHighProjectedRetention B c u S) := by
  unfold NineHighProjectedRetention
  infer_instance

/-- The physical conditions supplied to the finite atlas exclusion. -/
structure NineHighProjectedProfile (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj]
    (c : Fin 9 → Nat) : Prop where
  spokeBounds : ∀ v, c v ≤ 6 ∧ 6 ≤ c v + B.degree v ∧ c v + B.degree v ≤ 7
  avoidSingle : ∀ u, ∃ S, NineHighProjectedCandidate B c S ∧ u ∉ S
  avoidPair : ∀ u v, u ≠ v → NineHighPairAvoidanceRequired B c u v →
    ∃ S, NineHighProjectedCandidate B c S ∧ u ∉ S ∧ v ∉ S
  avoidTriple : ∀ A : Finset (Fin 9), A.card = 3 → NineHighTripleAvoidanceRequired B c A →
    ∃ S, NineHighProjectedCandidate B c S ∧ Disjoint S A
  retainCenter : ∀ u, c u + B.degree u = 7 →
    ∃ S, NineHighProjectedCandidate B c S ∧ u ∉ S ∧ NineHighProjectedRetention B c u S

end Erdos151.Order67
