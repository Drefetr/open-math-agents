import Order67TriangleFreeAtlasEightComplete
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Vertex-cover certificates for local mixed-pair high supports. -/
namespace Erdos151.Order67
open Finset SimpleGraph

def mixedSupportCompatible {n : ℕ} (B : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  (∀ x ∈ T, ∀ y ∈ T, ¬ B.Adj x y) ∧ ∀ z : Fin n, ∃ x ∈ T, ¬ B.Adj z x

instance {n : ℕ} (B : SimpleGraph (Fin n)) [DecidableRel B.Adj] (T : Finset (Fin n)) :
    Decidable (mixedSupportCompatible B T) := by unfold mixedSupportCompatible; infer_instance

def mixedSupportPairSeven (B : SimpleGraph (Fin 6)) [DecidableRel B.Adj]
    (cap : Fin 6 → ℕ) (a b : Fin 6) : Prop :=
  a ≠ b ∧ (cap a + B.degree a ≥ 5 ∨ cap b + B.degree b ≥ 5) ∧
    ∃ T ∈ (univ : Finset (Fin 6)).powersetCard 3, a ∈ T ∧ b ∈ T ∧
      mixedSupportCompatible B T ∧ ∀ x ∈ T, 4 ≤ cap x + B.degree x

instance (B : SimpleGraph (Fin 6)) [DecidableRel B.Adj] (cap : Fin 6 → ℕ) (a b : Fin 6) :
    Decidable (mixedSupportPairSeven B cap a b) := by unfold mixedSupportPairSeven; infer_instance

def mixedSupportPairSix (B : SimpleGraph (Fin 7)) [DecidableRel B.Adj]
    (M : Finset (Fin 7)) (a b : Fin 7) : Prop :=
  a ≠ b ∧ ¬ B.Adj a b ∧ (3 ≤ B.degree a ∨ 3 ≤ B.degree b) ∧
    ((a ∉ M ∧ b ∉ M ∧ ∀ z ∈ M, ¬ (B.Adj a z ∧ B.Adj b z)) ∨
      ∃ T ∈ (univ : Finset (Fin 7)).powersetCard 3, a ∈ T ∧ b ∈ T ∧ mixedSupportCompatible B T)

instance (B : SimpleGraph (Fin 7)) [DecidableRel B.Adj] (M : Finset (Fin 7)) (a b : Fin 7) :
    Decidable (mixedSupportPairSix B M a b) := by unfold mixedSupportPairSix; infer_instance

def mixedSmallCover {n : ℕ} (rel : Fin n → Fin n → Prop) [DecidableRel rel]
    (cap : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ C : Finset (Fin n), (∑ x ∈ C, cap x) < k ∧ ∀ a b, rel a b → a ∈ C ∨ b ∈ C

instance {n : ℕ} (rel : Fin n → Fin n → Prop) [DecidableRel rel]
    (cap : Fin n → ℕ) (k : ℕ) : Decidable (mixedSmallCover rel cap k) := by
  unfold mixedSmallCover
  infer_instance

def checkMixedCoverSeven (i : Fin 38) (d : Fin 6 → Fin 3) (j : Fin 3) : Prop :=
  let B := atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[])
  let cap := fun x => 2 + (d x).val
  let k := 5 + j.val
  let total := ∑ x, cap x
  total ≤ 14 → 2 * k ≤ total → total ≤ 7 + k → mixedSmallCover (mixedSupportPairSeven B cap) cap k

instance (i : Fin 38) (d : Fin 6 → Fin 3) (j : Fin 3) : Decidable (checkMixedCoverSeven i d j) := by
  unfold checkMixedCoverSeven
  infer_instance

def checkMixedCoverSix (i : Fin 107) (M : Finset (Fin 7)) : Prop :=
  let B := atlasGraphOfRows (n := 7) (atlasLevel7Rows[i.val]?.getD #[])
  M.card = 4 → (∀ x ∈ M, ∀ y ∈ M, ¬ B.Adj x y) → (∀ x, 2 ≤ B.degree x) →
    mixedSmallCover (mixedSupportPairSix B M) (fun x => if x ∈ M then 1 else 2) 5

instance (i : Fin 107) (M : Finset (Fin 7)) : Decidable (checkMixedCoverSix i M) := by
  unfold checkMixedCoverSix
  infer_instance

end Erdos151.Order67
