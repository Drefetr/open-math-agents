import Order67ElevenAnchorIndexedWitness
import Order67ElevenAnchorReplayModel

/-! Finite-coordinate local witness condition for one anchor group. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- A local numeric configuration obeys every witnessed replacement test. -/
noncomputable def ElevenReplayLocalCondition {z n : Nat} (B : SimpleGraph (Fin z))
    (anchor : Fin 11 → Nat) (k : Fin 11) (privateMask : Fin n → Nat) : Prop :=
  ∀ D : Finset (Fin z), B.CliqueFreeOn (D : Set (Fin z)) 3 →
    (∀ i ∈ D, ∀ j ∈ D, B.Adj i j →
      (∃ r : Fin z, (elevenResidualRow B r).testBit i.val = true ∧
        (elevenResidualRow B r).testBit j.val = true) ∨
      (∃ b : Fin 11, (anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true) ∨
      (∃ t : Fin n, (privateMask t).testBit i.val = true ∧ (privateMask t).testBit j.val = true)) →
    (∀ b : Fin 11, b ≠ k → ∀ i ∈ D, ∀ j ∈ D, B.Adj i j → ¬
      ((anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true)) →
    D.card + ((univ : Finset (Fin n)).filter fun t =>
      ∀ i ∈ D, (privateMask t).testBit i.val = false).card ≤ 3

open Classical in
theorem eleven_anchor_actual_replay_local
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z n : Nat}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (k : Fin 11)
    (e : Fin n ≃ (privateGroup (G := G) I (g k).1 : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    ElevenReplayLocalCondition (G.comap j)
      (fun b => elevenAnchorLinkMask f (g b).1) k
      (fun t => elevenPrivateMask f (e t).1) := by
  dsimp only [ElevenReplayLocalCondition]
  intro D hTri hWitness hBlocked
  apply eleven_anchor_indexed_witness_budget hNo14 hI hSize (g k).property f e D hTri
  · intro i hi j hj hij
    rcases hWitness i hi j hj hij with h | h | h
    · exact Or.inl h
    · obtain ⟨b, hbi, hbj⟩ := h
      exact Or.inr (Or.inl ⟨(g b).1, (g b).property, hbi, hbj⟩)
    · exact Or.inr (Or.inr h)
  · intro b hb i hi j hj hij hpair
    have hbI : b ∈ I := mem_of_mem_erase hb
    have hne : b ≠ (g k).1 := (mem_erase.mp hb).1
    obtain ⟨l, hl⟩ := g.surjective ⟨b,hbI⟩
    have heq : (g l).1 = b := congrArg Subtype.val hl
    have hlk : l ≠ k := by
      intro h
      subst l
      exact hne heq.symm
    apply hBlocked l hlk i hi j hj hij
    simpa [heq] using hpair

end Erdos151.Order67
