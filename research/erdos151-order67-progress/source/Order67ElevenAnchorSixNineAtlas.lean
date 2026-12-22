import Order67ElevenAnchorSixSeven

/-! The four admissible nine-edge shapes on six residual vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenNineGraph (i : Nat) : SimpleGraph (Fin 6) :=
  (atlasGraphOfRows (n := 6) (atlasLevel6Rows[i]?.getD #[]))ᶜ

instance (i : Nat) : DecidableRel (elevenNineGraph i).Adj := by
  unfold elevenNineGraph
  infer_instance

set_option maxHeartbeats 0 in
theorem eleven_nine_atlas_shapes :
    ∀ i : Fin 38, i.val ∈ elevenResidueAtlasGood6 →
      (elevenNineGraph i.val).edgeFinset.card = 9 →
      i.val = 18 ∨ i.val = 20 ∨ i.val = 28 ∨ i.val = 33 := by
  decide +kernel

open Classical in
theorem eleven_nine_residue_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9) :
    ∃ i : Nat, (i = 18 ∨ i = 20 ∨ i = 28 ∨ i = 33) ∧
      ∃ e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)),
        ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph i).Adj x y := by
  let R := residue (G := G) I
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 9 at hE
  have hc : Fintype.card (R : Set (Fin 67)) = 6 := by simpa [R] using hR
  let f : Fin 6 ≃ (R : Set (Fin 67)) := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨i, hi, e, hAdj⟩ := eleven_anchor_filtered_residue_labels hG hNo14 hI hSize f
    (show (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 10 by omega)
    atlasLevel6Rows residualAtlasGood6 elevenResidueAtlasGood6 residual_atlas_cover_6
    eleven_residue_atlas_filter6
  let j : Fin 6 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hIso : G.comap j ≃g elevenNineGraph i.val := ⟨Equiv.refl _, by
    intro x y
    exact (hAdj x y).symm⟩
  have hCard : (elevenNineGraph i.val).edgeFinset.card = 9 := by
    rw [← hIso.card_edgeFinset_eq, eleven_anchor_labeled_residue_edges e]
    exact hE
  exact ⟨i.val, eleven_nine_atlas_shapes i hi hCard, e, hAdj⟩

/-- An edge with both a common neighbor and a common nonneighbor in the residue. -/
def elevenNineForced (i : Nat) (x y : Fin 6) : Prop :=
  (elevenNineGraph i).Adj x y ∧
    (∃ w : Fin 6, (elevenNineGraph i).Adj w x ∧ (elevenNineGraph i).Adj w y) ∧
    ∃ w : Fin 6, ¬ (elevenNineGraph i).Adj x w ∧ ¬ (elevenNineGraph i).Adj y w

instance (i : Nat) (x y : Fin 6) : Decidable (elevenNineForced i x y) := by
  unfold elevenNineForced
  infer_instance

open Classical in
theorem eleven_nine_physical_forced
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {i : Nat}
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph i).Adj x y)
    {x y : Fin 6} (h : elevenNineForced i x y) :
    ElevenAnchorForcedEdge G (residue (G := G) I) (e x).val (e y).val := by
  obtain ⟨hxy, ⟨z, hzx, hzy⟩, w, hwx, hwy⟩ := h
  refine ⟨(hAdj x y).mpr hxy,
    ⟨(e z).val, (e z).property, (hAdj z x).mpr hzx, (hAdj z y).mpr hzy⟩,
    {(e w).val}, ?_, by simp, by simp, ?_⟩
  · simpa using (e w).property
  · intro v hv
    have hv' : v = (e w).val := mem_singleton.mp hv
    subst v
    exact ⟨fun h => hwx ((hAdj x w).mp h), fun h => hwy ((hAdj y w).mp h)⟩

end Erdos151.Order67
