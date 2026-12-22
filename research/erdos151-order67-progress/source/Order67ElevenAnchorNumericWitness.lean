import Order67ElevenAnchorPrivateMasks
import Order67ElevenAnchorTriangleMasks

/-! Soundness of the replay's common-neighbor bit tests. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- Residual, anchor, and private mask bits supply genuine common-neighbor
witnesses. The resulting local selection uses at most three replacement slots. -/
theorem eleven_anchor_numeric_witness_budget
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67} {z : Nat}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (D : Finset (Fin z))
    (hTri : (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))).CliqueFreeOn
      (D : Set (Fin z)) 3)
    (hWitness : ∀ i ∈ D, ∀ j ∈ D, G.Adj (f i).1 (f j).1 →
      (∃ k : Fin z,
        (elevenResidualRow (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))) k).testBit i.val = true ∧
        (elevenResidualRow (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))) k).testBit j.val = true) ∨
      (∃ b ∈ I, (elevenAnchorLinkMask f b).testBit i.val = true ∧
        (elevenAnchorLinkMask f b).testBit j.val = true) ∨
      (∃ t ∈ privateGroup (G := G) I a, (elevenPrivateMask f t).testBit i.val = true ∧
        (elevenPrivateMask f t).testBit j.val = true))
    (hBlocked : ∀ b ∈ I.erase a, ∀ i ∈ D, ∀ j ∈ D,
      G.Adj (f i).1 (f j).1 → ¬
        ((elevenAnchorLinkMask f b).testBit i.val = true ∧
         (elevenAnchorLinkMask f b).testBit j.val = true)) :
    let T := (privateGroup (G := G) I a).filter fun t =>
      ∀ i ∈ D, (elevenPrivateMask f t).testBit i.val = false
    D.card + T.card ≤ 3 := by
  apply eleven_anchor_private_mask_replacement_budget hNo14 hI hSize ha f D (eleven_anchor_labeled_triangle_free_map f D hTri)
  · intro i hi j hj hij
    rcases hWitness i hi j hj hij with h | h | h
    · obtain ⟨k, hki, hkj⟩ := h
      refine ⟨(f k).1, ?_, ?_⟩
      · exact (eleven_residual_row_bit _ k i).mp hki
      · exact (eleven_residual_row_bit _ k j).mp hkj
    · obtain ⟨b, _, hbi, hbj⟩ := h
      exact ⟨b, (eleven_anchor_link_mask_bit f b i).mp hbi,
        (eleven_anchor_link_mask_bit f b j).mp hbj⟩
    · obtain ⟨t, _, hti, htj⟩ := h
      exact ⟨t, ((eleven_private_mask_bit f t i).mp hti).symm,
        ((eleven_private_mask_bit f t j).mp htj).symm⟩
  · intro b hb i hi j hj hij hpair
    exact hBlocked b hb i hi j hj hij
      ⟨(eleven_anchor_link_mask_bit f b i).mpr hpair.1,
       (eleven_anchor_link_mask_bit f b j).mpr hpair.2⟩

end Erdos151.Order67
