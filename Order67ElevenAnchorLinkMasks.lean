import Order67ElevenAnchorResidualMasks

/-! Cardinality of the labeled anchor-contact masks. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_link_mask_card
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) (a : Fin 67) :
    (maskFinset (n := z) (elevenAnchorLinkMask f a)).card = (tenAnchorLink (G := G) I a).card := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let S : Finset (Fin z) := univ.filter fun i => G.Adj a (f i).1
  have hMap : S.map j = tenAnchorLink (G := G) I a := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨(f i).property, (mem_filter.mp hi).2⟩
    · intro hx
      obtain ⟨hxR, hax⟩ := mem_filter.mp hx
      let y : (residue (G := G) I : Set (Fin 67)) := ⟨x, hxR⟩
      refine mem_map.mpr ⟨f.symm y, ?_, ?_⟩
      · simp only [S, mem_filter, mem_univ, true_and]
        simpa [y] using hax
      · simp [j, y]
  have hc := congrArg Finset.card hMap
  simpa [elevenAnchorLinkMask, S] using hc

open Classical in
theorem eleven_anchor_link_mask_caps
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) {a : Fin 67} (ha : a ∈ I)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) :
    let p := (privateGroup (G := G) I a).card
    let m := (maskFinset (n := z) (elevenAnchorLinkMask f a)).card
    (p = 0 → m ≤ 8) ∧ (p = 1 → m ≤ 5) ∧
      (p = 2 → m ≤ 2) ∧ (p = 3 → m = 0) := by
  have h := eleven_anchor_link_caps hG hNo14 hI hSize ha
  dsimp only at h ⊢
  rw [← eleven_anchor_link_mask_card f a] at h
  exact h

end Erdos151.Order67
