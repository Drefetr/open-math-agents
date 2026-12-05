import Order67ElevenAnchorSixNineColoring

/-! Finite geometry of the two nine-edge residues with one forced triangle. -/
namespace Erdos151.Order67.ElevenNineSingle

open Finset SimpleGraph TwelveAnchorFloor

def label (k : Fin 2) : Nat := if k = 0 then 18 else 33

def triangle (k : Fin 2) : Fin 3 → Fin 6 :=
  if k = 0 then ![1, 3, 4] else ![0, 3, 4]

def possibleBare (k : Fin 2) (x y : Fin 6) : Prop :=
  if k = 0 then ({x, y} : Finset (Fin 6)) = {1, 2}
  else ({x, y} : Finset (Fin 6)) = {1, 5} ∨ ({x, y} : Finset (Fin 6)) = {2, 5}

instance (k : Fin 2) (x y : Fin 6) : Decidable (possibleBare k x y) := by
  unfold possibleBare
  infer_instance

theorem triangle_forced :
    ∀ k x y, x ≠ y → elevenNineForced (label k) (triangle k x) (triangle k y) := by
  decide +kernel

theorem bare_candidates :
    ∀ k x y, elevenSixTenInternallyUnwitnessed (elevenNineGraph (label k)) x y →
      possibleBare k x y := by
  decide +kernel

/-- Adjacent distinct uniques cannot both have a bare neighbor unless
their shared edge is itself a candidate for bareness. -/
theorem possible_bare_unique_pair :
    ∀ k x y u v, (elevenNineGraph (label k)).Adj x y →
      possibleBare k x u → possibleBare k y v → u = y ∨ v = x := by
  decide +kernel

theorem bare_candidate_neighbors :
    (∀ x : Fin 6, ((univ : Finset (Fin 6)).filter (possibleBare 0 x)).card ≤ 1) ∧
    (∀ x : Fin 6, x ≠ 5 → ((univ : Finset (Fin 6)).filter (possibleBare 1 x)).card ≤ 1) ∧
    (∀ y : Fin 6, possibleBare 1 5 y → y ∈ ({1, 2} : Finset (Fin 6))) ∧
    (∀ y : Fin 6, ¬ possibleBare 0 0 y) ∧
    (∀ y : Fin 6, possibleBare 1 1 y → y = 5) ∧
    (∀ y : Fin 6, possibleBare 1 2 y → y = 5) := by
  decide +kernel

theorem outside_triangle_33 :
    ∀ x : Fin 6, (∀ j : Fin 3, x ≠ triangle 1 j) → x = 1 ∨ x = 2 ∨ x = 5 := by
  decide +kernel

def support18 (S₀ S₂ S₅ : Finset (Fin 3)) : Fin 6 → Finset (Fin 3) :=
  ![S₀, {1, 2}, S₂, {0, 2}, {0, 1}, S₅]

def support33 (S₁ S₂ S₅ : Finset (Fin 3)) : Fin 6 → Finset (Fin 3) :=
  ![{1, 2}, S₁, S₂, {0, 2}, {0, 1}, S₅]

def coUnique (N : Fin 6 → Finset (Fin 3)) (u : Fin 6) : Prop :=
  ∃ v, v ≠ u ∧ N v = N u

instance (N : Fin 6 → Finset (Fin 3)) (u : Fin 6) : Decidable (coUnique N u) := by
  unfold coUnique
  infer_instance

def candidateTriples : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powersetCard 3

def linkedTriple (k : Fin 2) (N : Fin 6 → Finset (Fin 3)) : Prop :=
  ∃ a : Fin 3, ∃ J : (candidateTriples : Set (Finset (Fin 6))),
    (∀ x ∈ J.val, a ∈ N x) ∧ elevenNineTriangleFree (label k) J.val ∧
    ∀ x ∈ J.val, ∀ y ∈ J.val, (elevenNineGraph (label k)).Adj x y → N x ∩ N y ⊆ {a}

instance (k : Fin 2) (N : Fin 6 → Finset (Fin 3)) : Decidable (linkedTriple k N) := by
  unfold linkedTriple
  infer_instance

private def nearMasks : Fin 8 → Finset (Fin 3) :=
  ![∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, univ]

private theorem near_masks_cover : ∀ A : Finset (Fin 3), ∃ i, A = nearMasks i := by
  decide +kernel

private def eighteenTripleClaim (A : Finset (Fin 3)) : Prop :=
    ∀ B C : Finset (Fin 3),
      let N := support18 A B C
      (∀ u, (N u).Nonempty ∧ (N u).card ≤ 2) →
      ((N 0).card = 1 → coUnique N 0) → linkedTriple 0 N

private def thirtyThreeTripleClaim (A : Finset (Fin 3)) : Prop :=
    ∀ B C : Finset (Fin 3),
      let N := support33 A B C
      (∀ u, (N u).Nonempty) → (N 1).card ≤ 2 → (N 2).card ≤ 2 →
      ((N 1).card = 1 → Disjoint (N 1) (N 5) ∨ coUnique N 1) →
      ((N 2).card = 1 → Disjoint (N 2) (N 5) ∨ coUnique N 2) →
      linkedTriple 1 N

private instance (A : Finset (Fin 3)) : Decidable (eighteenTripleClaim A) := by
  unfold eighteenTripleClaim
  infer_instance

private instance (A : Finset (Fin 3)) : Decidable (thirtyThreeTripleClaim A) := by
  unfold thirtyThreeTripleClaim
  infer_instance

set_option maxHeartbeats 0 in
private theorem eighteen_triples_by_mask (i : Fin 8) : eighteenTripleClaim (nearMasks i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem thirty_three_triples_by_mask (i : Fin 8) : thirtyThreeTripleClaim (nearMasks i) := by
  fin_cases i <;> decide +kernel

theorem supports18_linked_triple (A B C : Finset (Fin 3)) :
    let N := support18 A B C
    (∀ u, (N u).Nonempty ∧ (N u).card ≤ 2) →
    ((N 0).card = 1 → coUnique N 0) → linkedTriple 0 N := by
  obtain ⟨i, rfl⟩ := near_masks_cover A
  exact eighteen_triples_by_mask i B C

theorem supports33_linked_triple (A B C : Finset (Fin 3)) :
    let N := support33 A B C
    (∀ u, (N u).Nonempty) → (N 1).card ≤ 2 → (N 2).card ≤ 2 →
    ((N 1).card = 1 → Disjoint (N 1) (N 5) ∨ coUnique N 1) →
    ((N 2).card = 1 → Disjoint (N 2) (N 5) ∨ coUnique N 2) →
    linkedTriple 1 N := by
  obtain ⟨i, rfl⟩ := near_masks_cover A
  exact thirty_three_triples_by_mask i B C

end Erdos151.Order67.ElevenNineSingle
