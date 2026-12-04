import Order67ElevenAnchorResidualAtlasFilter

/-! Transport a filtered residual-atlas representative to physical vertices. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_filtered_residue_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z count bound : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ bound)
    (level : Array (Array Nat)) (good filtered : List Nat)
    (hCover : ∀ B : SimpleGraph (Fin z), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin count, i.val ∈ good ∧
        Nonempty (B ≃g atlasGraphOfRows (n := z) (level[i.val]?.getD #[])))
    (hFilter : ∀ i : Fin count, i.val ∈ good →
      ((atlasGraphOfRows (n := z) (level[i.val]?.getD #[]))ᶜ).edgeFinset.card ≤ bound →
      i.val ∈ filtered) :
    ∃ i : Fin count, i.val ∈ filtered ∧
      ∃ e : Fin z ≃ (residue (G := G) I : Set (Fin 67)),
        ∀ x y, G.Adj (e x).1 (e y).1 ↔
          ((atlasGraphOfRows (n := z) (level[i.val]?.getD #[]))ᶜ).Adj x y := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  obtain ⟨i, hi, ⟨iso⟩⟩ :=
    eleven_anchor_labeled_residue_atlas hG hNo14 hI hSize f level good hCover
  let A := atlasGraphOfRows (n := z) (level[i.val]?.getD #[])
  let isoC : B ≃g Aᶜ := ⟨iso.toEquiv, by
    intro x y
    simpa [A, B, j, Embedding.complEquiv] using (Embedding.complEquiv iso.toEmbedding).map_rel_iff (a := x) (b := y)⟩
  have hB : B.edgeFinset.card ≤ bound := by
    rw [eleven_anchor_labeled_residue_edges f]
    exact hEdges
  have hA : Aᶜ.edgeFinset.card ≤ bound := by
    rw [← isoC.card_edgeFinset_eq]
    exact hB
  refine ⟨i, hFilter i hi hA, isoC.symm.toEquiv.trans f, ?_⟩
  intro x y
  exact isoC.symm.map_rel_iff

end Erdos151.Order67
