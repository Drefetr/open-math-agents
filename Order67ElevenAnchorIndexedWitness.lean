import Order67ElevenAnchorNumericWitness

/-! Index the private-mask choices used by the finite local search. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- The finite private-index filter has the same cardinality as the
corresponding physical private-vertex filter. -/
theorem eleven_anchor_private_index_filter_card
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67} {n : Nat}
    (e : Fin n ≃ (privateGroup (G := G) I a : Set (Fin 67))) (P : Fin 67 → Prop) :
    ((univ : Finset (Fin n)).filter fun k => P (e k).1).card =
      ((privateGroup (G := G) I a).filter P).card := by
  let j : Fin n ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let S : Finset (Fin n) := univ.filter fun k => P (e k).1
  have hMap : S.map j = (privateGroup (G := G) I a).filter P := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨(e i).property, (mem_filter.mp hi).2⟩
    · intro hx
      obtain ⟨hxP, hxQ⟩ := mem_filter.mp hx
      let y : (privateGroup (G := G) I a : Set (Fin 67)) := ⟨x,hxP⟩
      refine mem_map.mpr ⟨e.symm y, ?_, ?_⟩
      · simp only [S, mem_filter, mem_univ, true_and]
        simpa [y] using hxQ
      · simp [j, y]
  have hc := congrArg Finset.card hMap
  simpa [S] using hc

open Classical in
/-- The numeric local-witness condition bounds the count of private indices
whose masks avoid the selected residual vertices. -/
theorem eleven_anchor_indexed_witness_budget
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67} {z n : Nat}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (e : Fin n ≃ (privateGroup (G := G) I a : Set (Fin 67)))
    (D : Finset (Fin z))
    (hTri : (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))).CliqueFreeOn
      (D : Set (Fin z)) 3)
    (hWitness : ∀ i ∈ D, ∀ j ∈ D, G.Adj (f i).1 (f j).1 →
      (∃ k : Fin z,
        (elevenResidualRow (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))) k).testBit i.val = true ∧
        (elevenResidualRow (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))) k).testBit j.val = true) ∨
      (∃ b ∈ I, (elevenAnchorLinkMask f b).testBit i.val = true ∧
        (elevenAnchorLinkMask f b).testBit j.val = true) ∨
      (∃ t : Fin n, (elevenPrivateMask f (e t).1).testBit i.val = true ∧
        (elevenPrivateMask f (e t).1).testBit j.val = true))
    (hBlocked : ∀ b ∈ I.erase a, ∀ i ∈ D, ∀ j ∈ D,
      G.Adj (f i).1 (f j).1 → ¬
        ((elevenAnchorLinkMask f b).testBit i.val = true ∧
         (elevenAnchorLinkMask f b).testBit j.val = true)) :
    D.card + ((univ : Finset (Fin n)).filter fun t =>
      ∀ i ∈ D, (elevenPrivateMask f (e t).1).testBit i.val = false).card ≤ 3 := by
  have hW : ∀ i ∈ D, ∀ j ∈ D, G.Adj (f i).1 (f j).1 →
      (∃ k : Fin z,
        (elevenResidualRow (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))) k).testBit i.val = true ∧
        (elevenResidualRow (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))) k).testBit j.val = true) ∨
      (∃ b ∈ I, (elevenAnchorLinkMask f b).testBit i.val = true ∧
        (elevenAnchorLinkMask f b).testBit j.val = true) ∨
      (∃ t ∈ privateGroup (G := G) I a, (elevenPrivateMask f t).testBit i.val = true ∧
        (elevenPrivateMask f t).testBit j.val = true) := by
    intro i hi j hj hij
    rcases hWitness i hi j hj hij with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨t, hti, htj⟩ := h
      exact Or.inr (Or.inr ⟨(e t).1, (e t).property, hti, htj⟩)
  have h := eleven_anchor_numeric_witness_budget hNo14 hI hSize ha f D hTri hW hBlocked
  dsimp only at h
  have hcard : ((univ : Finset (Fin n)).filter fun t =>
      ∀ i ∈ D, (elevenPrivateMask f (e t).1).testBit i.val = false).card =
      ((privateGroup (G := G) I a).filter fun t =>
        ∀ i ∈ D, (elevenPrivateMask f t).testBit i.val = false).card := by
    convert eleven_anchor_private_index_filter_card e
      (fun t => ∀ i ∈ D, (elevenPrivateMask f t).testBit i.val = false) using 1 <;>
      congr 1 <;> ext t <;> simp
  omega

end Erdos151.Order67
