import Order67ElevenAnchorResidualCheck
import Order67ElevenAnchorResidualNumeric

/-! Physical soundness of the residual-only replacement check. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_actual_residual_replacement_check
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) :
    let B := G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))
    elevenResidualReplacementCheck (elevenResidualRow B)
      (fun k => elevenAnchorLinkMask f (g k).1) = true := by
  let B := G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))
  let rows := elevenResidualRow B
  let anchor := fun k => elevenAnchorLinkMask f (g k).1
  change elevenResidualReplacementCheck rows anchor = true
  unfold elevenResidualReplacementCheck
  apply (eleven_all_fin_iff _ _).mpr
  intro d
  let D : Finset (Fin z) := maskFinset d.val
  change (if elevenLocalTriangleCheck rows D &&
    elevenLocalWitnessCheck rows anchor (fun t : Fin 0 => nomatch t) D &&
    elevenResidualBlockedCheck rows anchor D then decide (D.card ≤ 2) else true) = true
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hTri, hW⟩, hB⟩ := h
    have hTri' := (eleven_local_triangle_check_iff rows D).mp hTri
    have hW' := (eleven_local_witness_check_iff rows anchor (fun t : Fin 0 => nomatch t) D).mp hW
    have hB' := (eleven_residual_blocked_check_iff rows anchor D).mp hB
    have hGraphTri : B.CliqueFreeOn (D : Set (Fin z)) 3 := by
      intro S hS hCl
      obtain ⟨i,j,l,hij,hil,hjl,rfl⟩ := is3Clique_iff.mp hCl
      have hi : i ∈ D := hS (by simp)
      have hj : j ∈ D := hS (by simp)
      have hl : l ∈ D := hS (by simp)
      exact hTri' i hi j hj l hl
        ⟨(eleven_residual_row_bit B i j).mpr hij,
          (eleven_residual_row_bit B i l).mpr hil,
          (eleven_residual_row_bit B j l).mpr hjl⟩
    apply decide_eq_true
    apply eleven_anchor_residual_numeric_card_le_two hNo14 hI hSize f g D hGraphTri
    · intro i hi j hj hij
      rcases hW' i hi j hj ((eleven_residual_row_bit B i j).mpr hij) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · obtain ⟨t, _, _⟩ := h
        exact Fin.elim0 t
    · intro b i hi j hj hij
      exact hB' b i hi j hj ((eleven_residual_row_bit B i j).mpr hij)
  · rfl

end Erdos151.Order67
