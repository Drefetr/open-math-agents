import Order67ElevenAnchorReplayModel

/-! Counting transfers for labeled residual and anchor sets. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- Relabeling the residue preserves the size of every filtered subset. -/
theorem eleven_anchor_residue_filter_card
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) (P : Fin 67 → Prop) :
    ((univ : Finset (Fin z)).filter fun i => P (f i).1).card =
      ((residue (G := G) I).filter P).card := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let S : Finset (Fin z) := univ.filter fun i => P (f i).1
  have hMap : S.map j = (residue (G := G) I).filter P := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨(f i).property, (mem_filter.mp hi).2⟩
    · intro hx
      obtain ⟨hxR, hxP⟩ := mem_filter.mp hx
      let y : (residue (G := G) I : Set (Fin 67)) := ⟨x, hxR⟩
      refine mem_map.mpr ⟨f.symm y, ?_, ?_⟩
      · simp only [S, mem_filter, mem_univ, true_and]
        simpa [y] using hxP
      · simp [j, y]
  have hc := congrArg Finset.card hMap
  simpa [S] using hc

open Classical in
/-- Relabeling the anchors preserves the size of every filtered subset. -/
theorem eleven_anchor_anchor_filter_card
    {I : Finset (Fin 67)} (g : Fin 11 ≃ (I : Set (Fin 67))) (P : Fin 67 → Prop) :
    ((univ : Finset (Fin 11)).filter fun k => P (g k).1).card = (I.filter P).card := by
  let j : Fin 11 ↪ Fin 67 := g.toEmbedding.trans (Function.Embedding.subtype _)
  let S : Finset (Fin 11) := univ.filter fun k => P (g k).1
  have hMap : S.map j = I.filter P := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨(g i).property, (mem_filter.mp hi).2⟩
    · intro hx
      obtain ⟨hxI, hxP⟩ := mem_filter.mp hx
      let y : (I : Set (Fin 67)) := ⟨x, hxI⟩
      refine mem_map.mpr ⟨g.symm y, ?_, ?_⟩
      · simp only [S, mem_filter, mem_univ, true_and]
        simpa [y] using hxP
      · simp [j, y]
  have hc := congrArg Finset.card hMap
  simpa [S] using hc

end Erdos151.Order67
