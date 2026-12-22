import Order67ElevenAnchorReplayModel
import Order67ElevenAnchorUniqueCaps

/-! Unique-anchor supports in the finite mask coordinates. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
noncomputable def elevenReplayUnique {z : Nat} (mask : Fin 11 → Nat) (k : Fin 11) :
    Finset (Fin z) := univ.filter fun i =>
  (mask k).testBit i.val = true ∧ ∀ l, l ≠ k → (mask l).testBit i.val = false

open Classical in
theorem eleven_anchor_replay_unique_physical
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (k : Fin 11) {i : Fin z}
    (hi : i ∈ elevenReplayUnique (z := z) (fun t => elevenAnchorLinkMask f (g t).1) k) :
    (f i).1 ∈ ordinaryUnique (G := G) I (residue (G := G) I) (g k).1 := by
  have ⟨hbit, hrest⟩ := (mem_filter.mp hi).2
  apply (eleven_anchor_unique_mask_iff f (g k).property i).mpr
  refine ⟨hbit, ?_⟩
  intro b hb hne
  obtain ⟨l, hl⟩ := g.surjective ⟨b,hb⟩
  have heq : (g l).1 = b := congrArg Subtype.val hl
  have hlk : l ≠ k := by
    intro h
    subst l
    exact hne heq.symm
  simpa [heq] using hrest l hlk

open Classical in
theorem eleven_anchor_replay_unique_bounds
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (k : Fin 11) :
    let p := (privateGroup (G := G) I (g k).1).card
    let U := elevenReplayUnique (z := z) (fun t => elevenAnchorLinkMask f (g t).1) k
    p + U.card ≤ 3 ∧ U.card ≤ 2 ∧ (p = 2 → U.card ≤ 1) ∧ (p = 3 → U.card = 0) := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let U := elevenReplayUnique (z := z) (fun t => elevenAnchorLinkMask f (g t).1) k
  have hsub : U.map j ⊆ ordinaryUnique (G := G) I (residue (G := G) I) (g k).1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact eleven_anchor_replay_unique_physical f g k hi
  have hcard := card_le_card hsub
  rw [card_map] at hcard
  dsimp only [U] at hcard
  have h := eleven_anchor_unique_caps hG hNo14 hI hLocal hSize (g k).property
  dsimp only at h ⊢
  omega

open Classical in
theorem eleven_anchor_replay_unique_clique
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hLocal : OrdinaryLocal G I)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (k : Fin 11) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    (G.comap j).IsClique (elevenReplayUnique (z := z) (fun t => elevenAnchorLinkMask f (g t).1) k) := by
  dsimp only
  intro i hi l hl hne
  exact eleven_anchor_unique_is_clique hLocal (g k).property
    (eleven_anchor_replay_unique_physical f g k hi)
    (eleven_anchor_replay_unique_physical f g k hl)
    (fun h => hne (f.injective (Subtype.ext h)))

end Erdos151.Order67
