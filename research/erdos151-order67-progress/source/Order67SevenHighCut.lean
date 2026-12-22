import Order67TriangleFreeAtlasEightBase
import Order67TriangleFreeAtlasEightLevel7
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset

/-! The seven-high projection uses the checked triangle-free atlas at order seven. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- A high's low spokes together with its bare high degree are at most seven. -/
def sevenHighProjectedEffectiveCap (B : SimpleGraph (Fin 7)) [DecidableRel B.Adj]
    (S : Finset (Fin 7)) : Nat :=
  5 * (9 - S.card) + (∑ x ∈ S, min 6 (7 - B.degree x)) +
    ∑ y ∈ univ \ S, min 2 ((S.filter (B.Adj y)).card)

/-- This covers all selected high sets that can reach the effective floor of 52. -/
def sevenHighProjectionCandidates (B : SimpleGraph (Fin 7)) [DecidableRel B.Adj] :
    Finset (Finset (Fin 7)) :=
  (univ : Finset (Fin 7)).powerset.filter fun S =>
    4 ≤ S.card ∧ B.IsIndepSet S ∧ 52 ≤ sevenHighProjectedEffectiveCap B S

/-- Every high is avoidable. A nonbare pair is avoidable when one endpoint
has at most three bare high neighbors and therefore at least three low spokes. -/
def SevenHighProjectedAvoidance (B : SimpleGraph (Fin 7)) [DecidableRel B.Adj] : Prop :=
  let candidates := sevenHighProjectionCandidates B
  (∀ u : Fin 7, ∃ S ∈ candidates, u ∉ S) ∧
  ∀ u v : Fin 7, u ≠ v → ¬ B.Adj u v → B.degree u ≤ 3 ∨ B.degree v ≤ 3 →
    ∃ S ∈ candidates, u ∉ S ∧ v ∉ S

instance (B : SimpleGraph (Fin 7)) [DecidableRel B.Adj] : Decidable (SevenHighProjectedAvoidance B) := by
  unfold SevenHighProjectedAvoidance
  infer_instance

private def sevenHighObstruction (B : SimpleGraph (Fin 7)) [DecidableRel B.Adj]
    (a b : Fin 7) : Prop :=
  (a = b ∨ (¬ B.Adj a b ∧ (B.degree a ≤ 3 ∨ B.degree b ≤ 3))) ∧
    ¬ ∃ S ∈ (univ \ {a, b}).powerset,
      4 ≤ S.card ∧ B.IsIndepSet S ∧ 52 ≤ sevenHighProjectedEffectiveCap B S

private instance (B : SimpleGraph (Fin 7)) [DecidableRel B.Adj] (a b : Fin 7) :
    Decidable (sevenHighObstruction B a b) := by
  unfold sevenHighObstruction
  infer_instance

private theorem sevenHighObstruction_sound {B : SimpleGraph (Fin 7)} [DecidableRel B.Adj]
    {a b : Fin 7} (h : sevenHighObstruction B a b) : ¬ SevenHighProjectedAvoidance B := by
  intro hAvoid
  obtain ⟨S, hS, ha, hb⟩ : ∃ S ∈ sevenHighProjectionCandidates B, a ∉ S ∧ b ∉ S := by
    by_cases heq : a = b
    · subst b
      obtain ⟨S, hS, ha⟩ := hAvoid.1 a
      exact ⟨S, hS, ha, ha⟩
    · obtain ⟨hNonedge, hDegree⟩ := h.1.resolve_left heq
      exact hAvoid.2 a b heq hNonedge hDegree
  have hSub : S ⊆ univ \ {a, b} := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ x, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact ha hx
    · exact hb hx
  exact h.2 ⟨S, mem_powerset.mpr hSub, (mem_filter.mp hS).2⟩

/-- Atlas order is fixed. A repeated label certifies a failed singleton. -/
private def sevenHighObstructions : Array (Fin 7 × Fin 7) := #[
  (0, 0), (0, 0), (4, 4), (0, 0), (0, 0), (0, 0), (0, 1), (4, 4),
  (2, 2), (0, 0), (3, 3), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0),
  (0, 0), (0, 0), (0, 1), (0, 1), (0, 0), (0, 1), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (4, 4), (2, 2),
  (0, 0), (3, 3), (2, 2), (2, 3), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0),
  (0, 0), (0, 0), (1, 1), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 2),
  (0, 1), (0, 1), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0)
]

private def sevenHighCheckRow (i : Nat) : Prop :=
  let B := atlasGraphOfRows (n := 7) (atlasLevel7Rows[i]?.getD #[])
  let o := sevenHighObstructions[i]?.getD (0, 0)
  sevenHighObstruction B o.1 o.2

private instance (i : Nat) : Decidable (sevenHighCheckRow i) := by
  unfold sevenHighCheckRow
  infer_instance

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem sevenHighCheckBlock0 :
    ∀ j : Fin 8, sevenHighCheckRow (0 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock1 :
    ∀ j : Fin 8, sevenHighCheckRow (8 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock2 :
    ∀ j : Fin 8, sevenHighCheckRow (16 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock3 :
    ∀ j : Fin 8, sevenHighCheckRow (24 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock4 :
    ∀ j : Fin 8, sevenHighCheckRow (32 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock5 :
    ∀ j : Fin 8, sevenHighCheckRow (40 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock6 :
    ∀ j : Fin 8, sevenHighCheckRow (48 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock7 :
    ∀ j : Fin 8, sevenHighCheckRow (56 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock8 :
    ∀ j : Fin 8, sevenHighCheckRow (64 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock9 :
    ∀ j : Fin 8, sevenHighCheckRow (72 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock10 :
    ∀ j : Fin 8, sevenHighCheckRow (80 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock11 :
    ∀ j : Fin 8, sevenHighCheckRow (88 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock12 :
    ∀ j : Fin 8, sevenHighCheckRow (96 + j.val) := by decide +kernel

private theorem sevenHighCheckBlock13 :
    ∀ j : Fin 3, sevenHighCheckRow (104 + j.val) := by decide +kernel

private theorem sevenHighCheckOfBlock {base len i : Nat}
    (h : ∀ j : Fin len, sevenHighCheckRow (base + j.val)) (hLo : base ≤ i) (hHi : i < base + len) :
    sevenHighCheckRow i := by
  have hCheck := h ⟨i - base, by omega⟩
  change sevenHighCheckRow (base + (i - base)) at hCheck
  simpa [Nat.add_sub_of_le hLo] using hCheck

theorem seven_high_atlas_projected_avoidance_impossible (i : Fin 107) :
    ¬ SevenHighProjectedAvoidance (atlasGraphOfRows (atlasLevel7Rows[i.val]?.getD #[])) := by
  have hBlock : sevenHighCheckRow i.val := by
    by_cases h0 : i.val < 8
    · exact sevenHighCheckOfBlock sevenHighCheckBlock0 (by omega) (by omega)
    by_cases h1 : i.val < 16
    · exact sevenHighCheckOfBlock sevenHighCheckBlock1 (by omega) (by omega)
    by_cases h2 : i.val < 24
    · exact sevenHighCheckOfBlock sevenHighCheckBlock2 (by omega) (by omega)
    by_cases h3 : i.val < 32
    · exact sevenHighCheckOfBlock sevenHighCheckBlock3 (by omega) (by omega)
    by_cases h4 : i.val < 40
    · exact sevenHighCheckOfBlock sevenHighCheckBlock4 (by omega) (by omega)
    by_cases h5 : i.val < 48
    · exact sevenHighCheckOfBlock sevenHighCheckBlock5 (by omega) (by omega)
    by_cases h6 : i.val < 56
    · exact sevenHighCheckOfBlock sevenHighCheckBlock6 (by omega) (by omega)
    by_cases h7 : i.val < 64
    · exact sevenHighCheckOfBlock sevenHighCheckBlock7 (by omega) (by omega)
    by_cases h8 : i.val < 72
    · exact sevenHighCheckOfBlock sevenHighCheckBlock8 (by omega) (by omega)
    by_cases h9 : i.val < 80
    · exact sevenHighCheckOfBlock sevenHighCheckBlock9 (by omega) (by omega)
    by_cases h10 : i.val < 88
    · exact sevenHighCheckOfBlock sevenHighCheckBlock10 (by omega) (by omega)
    by_cases h11 : i.val < 96
    · exact sevenHighCheckOfBlock sevenHighCheckBlock11 (by omega) (by omega)
    by_cases h12 : i.val < 104
    · exact sevenHighCheckOfBlock sevenHighCheckBlock12 (by omega) (by omega)
    exact sevenHighCheckOfBlock sevenHighCheckBlock13 (by omega) (by omega)
  exact sevenHighObstruction_sound hBlock

#print axioms seven_high_atlas_projected_avoidance_impossible

end Erdos151.Order67
