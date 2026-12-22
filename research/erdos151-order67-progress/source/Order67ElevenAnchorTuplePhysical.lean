import Order67ElevenAnchorTupleSearch
import Order67ElevenAnchorPrivateMaskRules
import Order67ElevenAnchorReplayRealization

/-! Actual private groups occur in the finite tuple search. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_private_mask_is_allowed
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat} {a t : Fin 67}
    (hG : G.CliqueFree 4)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (ht : t ∈ privateGroup (G := G) I a) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    elevenPrivateMask f t ∈
      elevenAllowedPrivateMasks (elevenResidualRow (G.comap j)) (elevenAnchorLinkMask f a) := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (eleven_private_mask_bound f t), ?_⟩
  simp only [elevenPrivateMaskAllowed, Bool.and_eq_true]
  constructor
  · apply (eleven_all_fin_iff _ _).mpr
    intro i
    apply decide_eq_true
    intro hi
    exact eleven_anchor_private_mask_avoids_link f ht i hi
  · apply (eleven_local_triangle_check_iff _ _).mpr
    intro i hi k hk l hl htri
    have hi' : (elevenPrivateMask f t).testBit i.val = true := mem_maskFinset.mp hi
    have hk' : (elevenPrivateMask f t).testBit k.val = true := mem_maskFinset.mp hk
    have hl' : (elevenPrivateMask f t).testBit l.val = true := mem_maskFinset.mp hl
    exact eleven_anchor_private_mask_triangle_free hG f hi' hk' hl'
      ((eleven_residual_row_bit B i k).mp htri.1)
      ((eleven_residual_row_bit B i l).mp htri.2.1)
      ((eleven_residual_row_bit B k l).mp htri.2.2)

open Classical in
/-- The finite tuple generator includes the indexed masks of each actual
private group. -/
theorem eleven_anchor_actual_private_tuple_mem
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z n : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (k : Fin 11)
    (e : Fin n ≃ (privateGroup (G := G) I (g k).1 : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    let B := G.comap j
    let anchor := fun b => elevenAnchorLinkMask f (g b).1
    List.ofFn (fun t : Fin n => elevenPrivateMask f (e t).1) ∈
      elevenLocalPrivateChoices (n := n) (elevenResidualRow B) anchor k := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let anchor := fun b => elevenAnchorLinkMask f (g b).1
  let masks := fun t : Fin n => elevenPrivateMask f (e t).1
  have hAllowed : ∀ m ∈ List.ofFn masks, m ∈ elevenAllowedPrivateMasks (elevenResidualRow B) (anchor k) := by
    intro m hm
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hm
    exact eleven_anchor_private_mask_is_allowed hG f (e t).property
  have hTuple := eleven_mask_tuples_complete (elevenAllowedPrivateMasks (elevenResidualRow B) (anchor k))
    (List.ofFn masks) hAllowed
  have hLocal := eleven_anchor_actual_replay_local hNo14 hI hSize f g k e
  have hNumeric := eleven_replay_local_implies_numeric B (elevenResidualRow B) anchor k masks
    (eleven_residual_row_bit B) hLocal
  have hBool := (eleven_replay_numeric_local_check_iff (elevenResidualRow B) anchor k masks).mpr hNumeric
  have hAt : elevenTupleAt (n := n) (List.ofFn masks) = masks := by
    funext i
    simp [elevenTupleAt]
  apply List.mem_filter.mpr
  constructor
  · simpa using hTuple
  · change elevenReplayNumericLocalCheck (elevenResidualRow B) anchor k
      (elevenTupleAt (n := n) (List.ofFn masks)) = true
    rw [hAt]
    exact hBool

end Erdos151.Order67
