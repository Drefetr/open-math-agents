import Order67ElevenAnchorWitnessReplacement
import Order67ElevenAnchorResidualMasks

/-! Private-contact masks for the local witness search. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- A private vertex's ordinary contacts with the labeled residue. -/
noncomputable def elevenPrivateMask {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {z : Nat} (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (t : Fin 67) : Nat := rootMaskCode (univ.filter fun i => G.Adj (f i).1 t)

open Classical in
theorem eleven_private_mask_bit {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {z : Nat} (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (t : Fin 67) (i : Fin z) :
    (elevenPrivateMask f t).testBit i.val = true ↔ G.Adj (f i).1 t := by
  simp [elevenPrivateMask]

open Classical in
theorem eleven_private_mask_bound {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {z : Nat} (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (t : Fin 67) : elevenPrivateMask f t < 2 ^ z :=
  rootMaskCode_bound _

open Classical in
/-- The local search cannot retain four vertices assembled from a witnessed
residual selection and private vertices whose masks avoid that selection. -/
theorem eleven_anchor_private_mask_replacement_budget
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67} {z : Nat}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (D : Finset (Fin z))
    (hTri : G.CliqueFreeOn ((D.map (f.toEmbedding.trans (Function.Embedding.subtype _))) :
      Set (Fin 67)) 3)
    (hWitness : ∀ i ∈ D, ∀ j ∈ D, G.Adj (f i).1 (f j).1 →
      ∃ w, G.Adj w (f i).1 ∧ G.Adj w (f j).1)
    (hBlocked : ∀ b ∈ I.erase a, ∀ i ∈ D, ∀ j ∈ D,
      G.Adj (f i).1 (f j).1 → ¬ (G.Adj b (f i).1 ∧ G.Adj b (f j).1)) :
    let T := (privateGroup (G := G) I a).filter fun t =>
      ∀ i ∈ D, (elevenPrivateMask f t).testBit i.val = false
    D.card + T.card ≤ 3 := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let J := D.map j
  let T := (privateGroup (G := G) I a).filter fun t =>
    ∀ i ∈ D, (elevenPrivateMask f t).testBit i.val = false
  have hJsub : J ⊆ residue (G := G) I := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (f i).property
  have hTsub : T ⊆ privateGroup (G := G) I a := filter_subset _ _
  have hW : ∀ x ∈ J, ∀ y ∈ J, G.Adj x y → ∃ w, G.Adj w x ∧ G.Adj w y := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hy
    exact hWitness i hi k hk hxy
  have hMiss : ∀ x ∈ J, ∀ t ∈ T, ¬ G.Adj x t := by
    intro x hx t ht hxt
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    have hzero := (mem_filter.mp ht).2 i hi
    have hone := (eleven_private_mask_bit f t i).mpr hxt
    rw [hzero] at hone
    cases hone
  have hBlock : ∀ b ∈ I.erase a, ∀ x ∈ J, ∀ y ∈ J,
      G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y) := by
    intro b hb x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hy
    exact hBlocked b hb i hi k hk hxy
  have h := eleven_anchor_witness_replacement_budget hNo14 hI hSize ha
    hJsub hTsub hTri hW hMiss hBlock
  simpa [J] using h

end Erdos151.Order67
