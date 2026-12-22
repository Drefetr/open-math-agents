import Order67ElevenAnchorReplayNumeric

/-! Realize the finite local replay variables from the physical graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- Every physical configuration has finite private-mask arrays satisfying all
numeric local witnessed-replacement tests. -/
theorem eleven_anchor_actual_numeric_locals
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    let B := G.comap j
    ∃ p : Fin 11 → Nat, ∃ masks : ∀ k, Fin (p k) → Nat,
      (∀ k, p k = (privateGroup (G := G) I (g k).1).card) ∧
      ∀ k, ElevenReplayNumericLocal (elevenResidualRow B)
        (fun b => elevenAnchorLinkMask f (g b).1) k (masks k) := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let P := fun k : Fin 11 => privateGroup (G := G) I (g k).1
  let p := fun k : Fin 11 => (P k).card
  let e : ∀ k : Fin 11, Fin (p k) ≃ (P k : Set (Fin 67)) := fun k =>
    (Fintype.equivFinOfCardEq (by simp [p])).symm
  refine ⟨p, (fun k t => elevenPrivateMask f (e k t).1), ?_, ?_⟩
  · intro k
    rfl
  · intro k
    apply eleven_replay_local_implies_numeric B (elevenResidualRow B)
      (fun b => elevenAnchorLinkMask f (g b).1) k
      (fun t => elevenPrivateMask f (e k t).1)
    · exact eleven_residual_row_bit B
    · exact eleven_anchor_actual_replay_local hNo14 hI hSize f g k (e k)

end Erdos151.Order67
