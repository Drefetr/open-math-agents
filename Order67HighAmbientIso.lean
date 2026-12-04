import Order67SoleIsolateDegreeSixAmbient

/-! Transport a labeled high graph along an arbitrary vertex equivalence. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

/-- Reindexing the labeled high graph and its spoke counts preserves the
physical high set, ambient hypotheses, high degrees, and bare grades. -/
theorem degreeSix_ambient_along_equiv {L L' : DegreeSixLabel} (f : Fin 14 ≃ Fin 14)
    (h : DegreeSixAmbient G e L)
    (hNeighbors : ∀ i j, j ∈ L'.neighbors i ↔ f j ∈ L.neighbors (f i))
    (hSpokes : ∀ i, L'.spokes i = L.spokes (f i)) :
    let e' := f.toEmbedding.trans e
    DegreeSixAmbient G e' L' ∧ univ.map e' = univ.map e ∧
      (∀ i, (L'.neighbors i).map f.toEmbedding = L.neighbors (f i)) ∧
      (∀ i, (L'.neighbors i).card = (L.neighbors (f i)).card) ∧
      (∀ i, L'.grade i = L.grade (f i)) := by
  classical
  let e' := f.toEmbedding.trans e
  have hUniv : (univ : Finset (Fin 14)).map f.toEmbedding = univ := by
    ext z
    simp only [mem_map, mem_univ, true_and, iff_true]
    exact f.surjective z
  have hHigh : univ.map e' = univ.map e := by
    rw [show e' = f.toEmbedding.trans e from rfl, ← Finset.map_map, hUniv]
  have hMapped (i : Fin 14) : (L'.neighbors i).map f.toEmbedding = L.neighbors (f i) := by
    ext z
    obtain ⟨j, rfl⟩ := f.surjective z
    constructor
    · intro hz
      obtain ⟨k, hk, hkj⟩ := mem_map.mp hz
      exact (hNeighbors i j).mp (f.injective hkj ▸ hk)
    · intro hz
      exact mem_map.mpr ⟨j, (hNeighbors i j).mpr hz, rfl⟩
  have hCard (i : Fin 14) : (L'.neighbors i).card = (L.neighbors (f i)).card := by
    simpa only [card_map] using congrArg Finset.card (hMapped i)
  have hGrade (i : Fin 14) : L'.grade i = L.grade (f i) := by
    simp [DegreeSixLabel.grade, hCard, hSpokes]
  refine ⟨⟨?_, ?_, ?_, h.maxIndependent, h.floors⟩, hHigh, hMapped, hCard, hGrade⟩
  · intro i j
    rw [hNeighbors]
    exact h.bare (f i) (f j)
  · intro i
    rw [hHigh, hSpokes]
    exact h.spokes (f i)
  · intro z hz
    apply h.lowDegree z
    change z ∉ univ.map e' at hz
    rwa [hHigh] at hz

end Erdos151.Order67
