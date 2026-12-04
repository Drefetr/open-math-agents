import Order67RootCoverageGroup250Ambient

/-! Transport an arbitrary isomorphic outside graph to sorted topology 250. -/

namespace Erdos151.Order67.RootCoverageGroup250

open Finset SimpleGraph

/-- A rooted high label from an outside graph, its five rows, and spoke counts. -/
abbrev outsideDegreeSixLabel := RootCoverageAmbient.degreeSixLabel

@[simp] theorem outsideDegreeSixLabel_neighbors (B : SimpleGraph Outside) [DecidableRel B.Adj]
    (rows : Rows) (spokes : Vertex → Nat) (i j : Vertex) :
    j ∈ (outsideDegreeSixLabel B rows spokes).neighbors i ↔ (rootMaskFinGraph B rows).Adj i j := by
  exact RootCoverageAmbient.mem_degreeSixLabel_neighbors B rows spokes i j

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
  have hBounds : RootCoverageAmbient.Bounds B rows spokes :=
    ⟨fun i => by rw [← RootCoverageAmbient.degreeSixLabel_neighbors]; exact hDegree i,
      hGrade, hZeroMark, hNoTD⟩
  obtain ⟨sorted, e', spokes', hSorted, hAmbient, hB, hHigh, hRoot'⟩ :=
    RootCoverageAmbient.ambient_to_sorted outside iso h hBounds hRoot
  rw [generic_label_eq] at hAmbient hRoot'
  exact ⟨sorted, e', spokes', hSorted, hAmbient, Bounds.ofGeneric hB, hHigh, hRoot',
    hKInd, hKLocal, hKSize⟩

end Erdos151.Order67.RootCoverageGroup250
