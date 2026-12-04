import Order67ElevenAnchorResidualMasks

/-! Transport triangle-freeness of a labeled residual selection. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_labeled_triangle_free_map
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) (D : Finset (Fin z))
    (hTri : (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))).CliqueFreeOn
      (D : Set (Fin z)) 3) :
    G.CliqueFreeOn ((D.map (f.toEmbedding.trans (Function.Embedding.subtype _))) :
      Set (Fin 67)) 3 := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  intro S hS hCl
  obtain ⟨x,y,w,hxy,hxw,hyw,rfl⟩ := is3Clique_iff.mp hCl
  have hx : x ∈ D.map j := hS (by simp)
  have hy : y ∈ D.map j := hS (by simp)
  have hw : w ∈ D.map j := hS (by simp)
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨k, hk, rfl⟩ := mem_map.mp hy
  obtain ⟨l, hl, rfl⟩ := mem_map.mp hw
  have hCl' : (G.comap j).IsNClique 3 ({i,k,l} : Finset (Fin z)) :=
    is3Clique_iff.mpr ⟨i,k,l,hxy,hxw,hyw,rfl⟩
  apply hTri ?_ hCl'
  intro q hq
  simp only [mem_coe, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> assumption

end Erdos151.Order67
