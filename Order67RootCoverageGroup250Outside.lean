import Order67HighAmbientIso
import Order67RootCoverageGroup250Ambient

/-! Transport an arbitrary isomorphic outside graph to sorted topology 250. -/

namespace Erdos151.Order67.RootCoverageGroup250

open Finset SimpleGraph

/-- A rooted high label from an outside graph, its five rows, and spoke counts. -/
def outsideDegreeSixLabel (B : SimpleGraph Outside) [DecidableRel B.Adj]
    (rows : Rows) (spokes : Vertex → Nat) : DegreeSixLabel where
  mask i := rootMaskCode (univ.filter ((rootMaskFinGraph B rows).Adj i))
  spokes := spokes

@[simp] theorem outsideDegreeSixLabel_neighbors (B : SimpleGraph Outside) [DecidableRel B.Adj]
    (rows : Rows) (spokes : Vertex → Nat) (i j : Vertex) :
    j ∈ (outsideDegreeSixLabel B rows spokes).neighbors i ↔ (rootMaskFinGraph B rows).Adj i j := by
  simp [DegreeSixLabel.neighbors, outsideDegreeSixLabel]

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
variable {B : SimpleGraph Outside} [DecidableRel B.Adj] {rows : Rows} {spokes : Vertex → Nat}

/-- Sort the old rows after an outside isomorphism. The reindexing fixes the
root and keeps the actual XII and its physical high set. -/
theorem outside_ambient_to_sorted
    (iso : B ≃g outside) (h : DegreeSixAmbient G e (outsideDegreeSixLabel B rows spokes))
    (hDegree : ∀ i, ((outsideDegreeSixLabel B rows spokes).neighbors i).card ≤ 5)
    (hGrade : ∀ i, (outsideDegreeSixLabel B rows spokes).grade i ≤ 10)
    (hZeroMark : ∀ i, spokes i ≤ 7)
    (hNoTD : ∀ i, (outsideDegreeSixLabel B rows spokes).grade i = 10 → spokes i ≤ 5)
    (hRoot : (outsideDegreeSixLabel B rows spokes).grade 13 = 10)
    {K : Finset (Fin n)} (hKInd : G.IsIndepSet K) (hKLocal : OrdinaryLocal G K)
    (hKSize : K.card = 12) :
    ∃ (sorted : Rows) (e' : Vertex ↪ Fin n) (spokes' : Vertex → Nat),
      Monotone (rootMaskCode ∘ sorted) ∧
      DegreeSixAmbient G e' (degreeSixLabel sorted spokes') ∧ Bounds sorted spokes' ∧
      univ.map e' = univ.map e ∧ (degreeSixLabel sorted spokes').grade 13 = 10 ∧
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧ K.card = 12 := by
  classical
  obtain ⟨sorted, p, hRows, hSorted⟩ := root_mask_exists_sorted_rows iso rows
  let f : rootMaskFinGraph B rows ≃g graph sorted := rootMaskFinGraphIso iso p hRows
  let g : Vertex ≃ Vertex := f.symm.toEquiv
  let spokes' : Vertex → Nat := spokes ∘ g
  have hNeighbors (i j : Vertex) :
      j ∈ (degreeSixLabel sorted spokes').neighbors i ↔
        g j ∈ (outsideDegreeSixLabel B rows spokes).neighbors (g i) := by
    rw [degreeSixLabel_neighbors, outsideDegreeSixLabel_neighbors]
    simp only [neighbors, mem_filter, mem_univ, true_and]
    exact (f.symm.map_rel_iff).symm
  have hSpokes (i : Vertex) : (degreeSixLabel sorted spokes').spokes i =
      (outsideDegreeSixLabel B rows spokes).spokes (g i) := rfl
  obtain ⟨hAmbient, hHigh, _, hCard, hGradeEq⟩ :=
    degreeSix_ambient_along_equiv g h hNeighbors hSpokes
  have hBounds : Bounds sorted spokes' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [← degreeSixLabel_neighbors sorted spokes' i, hCard]
      exact hDegree (g i)
    · intro i
      rw [hGradeEq]
      exact hGrade (g i)
    · intro i
      exact hZeroMark (g i)
    · intro i hi
      exact hNoTD (g i) ((hGradeEq i).symm.trans hi)
  have hfRoot : f 13 = 13 := rootMaskFinGraphIso_root iso p hRows
  have hgRoot : g 13 = 13 := by
    apply f.toEquiv.injective
    change f (f.symm 13) = f 13
    rw [f.apply_symm_apply, hfRoot]
  have hRoot' : (degreeSixLabel sorted spokes').grade 13 = 10 := by
    rw [hGradeEq, hgRoot]
    exact hRoot
  exact ⟨sorted, g.toEmbedding.trans e, spokes', hSorted, hAmbient, hBounds, hHigh, hRoot',
    hKInd, hKLocal, hKSize⟩

end Erdos151.Order67.RootCoverageGroup250
