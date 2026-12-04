import Order67ElevenAnchorResidualReplacement
import Order67ElevenAnchorTriangleMasks
import Order67ElevenAnchorLinkMasks

/-! Numeric common-neighbor and blocked-edge witnesses for residual sets. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_residual_numeric_card_le_two
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (D : Finset (Fin z))
    (hTri : (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))).CliqueFreeOn
      (D : Set (Fin z)) 3)
    (hWitness : ∀ i ∈ D, ∀ j ∈ D, G.Adj (f i).1 (f j).1 →
      (∃ k : Fin z,
        (elevenResidualRow (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))) k).testBit i.val = true ∧
        (elevenResidualRow (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))) k).testBit j.val = true) ∨
      (∃ b : Fin 11, (elevenAnchorLinkMask f (g b).1).testBit i.val = true ∧
        (elevenAnchorLinkMask f (g b).1).testBit j.val = true))
    (hBlocked : ∀ b : Fin 11, ∀ i ∈ D, ∀ j ∈ D,
      G.Adj (f i).1 (f j).1 → ¬
        ((elevenAnchorLinkMask f (g b).1).testBit i.val = true ∧
         (elevenAnchorLinkMask f (g b).1).testBit j.val = true)) :
    D.card ≤ 2 := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let J := D.map j
  have hJsub : J ⊆ residue (G := G) I := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact (f i).property
  have hJ : Safe G J := by
    apply eleven_anchor_safe_of_witnessed_edges (eleven_anchor_labeled_triangle_free_map f D hTri)
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hy
    rcases hWitness i hi k hk hxy with h | h
    · obtain ⟨l, hli, hlk⟩ := h
      exact ⟨(f l).1, (eleven_residual_row_bit _ l i).mp hli,
        (eleven_residual_row_bit _ l k).mp hlk⟩
    · obtain ⟨b, hbi, hbk⟩ := h
      exact ⟨(g b).1, (eleven_anchor_link_mask_bit f (g b).1 i).mp hbi,
        (eleven_anchor_link_mask_bit f (g b).1 k).mp hbk⟩
  have hB : ∀ b ∈ I, ∀ x ∈ J, ∀ y ∈ J,
      G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y) := by
    intro b hb x hx y hy hxy hpair
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hy
    obtain ⟨t, ht⟩ := g.surjective ⟨b, hb⟩
    have heq : (g t).1 = b := congrArg Subtype.val ht
    apply hBlocked t i hi k hk hxy
    exact ⟨(eleven_anchor_link_mask_bit f (g t).1 i).mpr (by simpa [heq, j] using hpair.1),
      (eleven_anchor_link_mask_bit f (g t).1 k).mpr (by simpa [heq, j] using hpair.2)⟩
  have hc := eleven_anchor_residual_safe_card_le_two hNo14 hI hSize hJsub hJ hB
  simpa [J] using hc

end Erdos151.Order67
