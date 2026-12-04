import Order67ElevenAnchorReplayMasks

/-! Necessary ordinary-contact constraints in the finite replay coordinates. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

/-- The first-stage mask conditions used by the eleven-anchor search. -/
structure ElevenAnchorReplayModel (z : Nat) (B : SimpleGraph (Fin z))
    (mask : Fin 11 → Nat) (p : Fin 11 → Nat) : Prop where
  maskBound : ∀ a, mask a < 2 ^ z
  privateBound : ∀ a, p a ≤ 3
  linkCaps : ∀ a,
    (p a = 0 → (maskFinset (n := z) (mask a)).card ≤ 8) ∧
    (p a = 1 → (maskFinset (n := z) (mask a)).card ≤ 5) ∧
    (p a = 2 → (maskFinset (n := z) (mask a)).card ≤ 2) ∧
    (p a = 3 → (maskFinset (n := z) (mask a)).card = 0)
  coverage : ∀ i : Fin z, ∃ a : Fin 11, (mask a).testBit i.val = true
  twoClique : ∀ a, p a = 2 → ∀ i j : Fin z, i ≠ j →
    (mask a).testBit i.val = true → (mask a).testBit j.val = true → B.Adj i j

open Classical in
/-- Relabeling the actual anchors and residue realizes the first-stage finite
mask conditions. -/
theorem eleven_anchor_actual_replay_model
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    ElevenAnchorReplayModel z (G.comap j)
      (fun k => elevenAnchorLinkMask f (g k).1)
      (fun k => (privateGroup (G := G) I (g k).1).card) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact eleven_anchor_link_mask_bound f (g k).1
  · intro k
    exact eleven_anchor_private_size_le_three hNo14 hI hSize (g k).property
  · intro k
    exact eleven_anchor_link_mask_caps hG hNo14 hI hSize (g k).property f
  · intro i
    obtain ⟨a, ha, hbit⟩ := eleven_anchor_mask_coverage hLocal f i
    obtain ⟨k, hk⟩ := g.surjective ⟨a,ha⟩
    refine ⟨k, ?_⟩
    have heq : (g k).1 = a := congrArg Subtype.val hk
    simpa [heq] using hbit
  · intro k hp i j hne hi hj
    exact eleven_anchor_size_two_mask_is_clique hG hNo14 hI hSize (g k).property hp f hne hi hj

end Erdos151.Order67
