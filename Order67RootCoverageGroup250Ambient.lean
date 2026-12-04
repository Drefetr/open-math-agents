import Order67RootCoverageGroup250
import Order67RootCoverageAmbient

/-! Ambient graph witnesses and transport to the topology-250 representatives. -/

namespace Erdos151.Order67.RootCoverageGroup250

open Finset SimpleGraph Std.Sat
open scoped BigOperators

def degreeSixLabel (rows : Rows) (spokes : Vertex → Nat) : DegreeSixLabel where
  mask i := rootMaskCode (neighbors rows i)
  spokes := spokes

@[simp] theorem degreeSixLabel_neighbors (rows : Rows) (spokes : Vertex → Nat) (i : Vertex) :
    (degreeSixLabel rows spokes).neighbors i = neighbors rows i := by
  ext j
  simp [DegreeSixLabel.neighbors, degreeSixLabel]

@[simp] theorem degreeSixLabel_grade (rows : Rows) (spokes : Vertex → Nat) (i : Vertex) :
    (degreeSixLabel rows spokes).grade i = (neighbors rows i).card + spokes i := by
  rw [DegreeSixLabel.grade, degreeSixLabel_neighbors]
  rfl

/-- The pointwise degree and spoke bounds used by the two terminal screens. -/
structure Bounds (rows : Rows) (spokes : Vertex → Nat) : Prop where
  degree : ∀ i, (neighbors rows i).card ≤ 5
  grade : ∀ i, (degreeSixLabel rows spokes).grade i ≤ 10
  zeroMark : ∀ i, spokes i ≤ 7
  noTD : ∀ i, (degreeSixLabel rows spokes).grade i = 10 → spokes i ≤ 5

theorem generic_label_eq (rows : Rows) (spokes : Vertex → Nat) :
    RootCoverageAmbient.degreeSixLabel outside rows spokes = degreeSixLabel rows spokes := by
  simp only [RootCoverageAmbient.degreeSixLabel, degreeSixLabel, circuit_neighbors]

private theorem Bounds.toGeneric {rows : Rows} {spokes : Vertex → Nat} (h : Bounds rows spokes) :
    RootCoverageAmbient.Bounds outside rows spokes :=
  ⟨by simpa only [circuit_neighbors] using h.degree,
    by simpa only [generic_label_eq] using h.grade, h.zeroMark,
    by simpa only [generic_label_eq] using h.noTD⟩

theorem Bounds.ofGeneric {rows : Rows} {spokes : Vertex → Nat} (h : RootCoverageAmbient.Bounds outside rows spokes) :
    Bounds rows spokes :=
  ⟨by simpa only [circuit_neighbors] using h.degree,
    by simpa only [generic_label_eq] using h.grade, h.zeroMark,
    by simpa only [generic_label_eq] using h.noTD⟩

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
variable {rows : Rows} {spokes : Vertex → Nat}

/-- An actual XII and a rooted bare ten give the two witnesses of the
compiled formula. A centered ordinary terminal is obtained from the
bare ten using the ambient independence and local-floor bounds. -/
theorem ambient_witnesses
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel rows spokes).grade 13 = 10)
    {K : Finset (Fin n)} (hKInd : G.IsIndepSet K) (hKLocal : OrdinaryLocal G K) (hKSize : K.card = 12) :
    ∃ (T : Finset (Fin n)) (r : Fin 7),
      Witnesses rows (fun side => highLabels e (if side then T else K)) r := by
  rw [← generic_label_eq] at h hRoot
  exact RootCoverageAmbient.ambient_witnesses outside h bounds.toGeneric hSorted hRoot hKInd hKLocal hKSize

/-- A high-graph isomorphism changes only the indexing of the highs. All
physical vertex sets, independence statements and local floors are inherited. -/
theorem ambient_along_iso {other : Rows} (f : graph other ≃g graph rows)
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes) :
    let e' := f.toEquiv.toEmbedding.trans e
    let spokes' := spokes ∘ f
    DegreeSixAmbient G e' (degreeSixLabel other spokes') ∧
      Bounds other spokes' ∧ univ.map e' = univ.map e := by
  rw [← generic_label_eq] at h
  obtain ⟨hA, hB, hHigh⟩ :=
    RootCoverageAmbient.ambient_along_iso outside (other := other) f h bounds.toGeneric
  refine ⟨?_, Bounds.ofGeneric hB, hHigh⟩
  rw [← generic_label_eq]
  exact hA

/-- Coverage of actual sorted topology-250 graphs. The conclusion takes
the same physical XII to a representative labeling with the same high set. -/
theorem represented_ambient_of_formula250_unsat
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel rows spokes).grade 13 = 10)
    {K : Finset (Fin n)} (hKInd : G.IsIndepSet K) (hKLocal : OrdinaryLocal G K) (hKSize : K.card = 12)
    (hUnsat : formula250.Unsat) :
    ∃ (r : Fin 8) (e' : Vertex ↪ Fin n) (spokes' : Vertex → Nat),
      DegreeSixAmbient G e' (degreeSixLabel (representativeRows r) spokes') ∧
      Bounds (representativeRows r) spokes' ∧ univ.map e' = univ.map e ∧
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧ K.card = 12 := by
  obtain ⟨_, _, hw⟩ := ambient_witnesses h bounds hSorted hRoot hKInd hKLocal hKSize
  obtain ⟨r, ⟨f⟩⟩ := represented_of_formula250_unsat hw hUnsat
  obtain ⟨hAmbient, hBounds, hHigh⟩ := ambient_along_iso f h bounds
  exact ⟨r, _, _, hAmbient, hBounds, hHigh, hKInd, hKLocal, hKSize⟩

end Erdos151.Order67.RootCoverageGroup250
