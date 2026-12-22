import Order67ElevenAnchorResidualLabels
import Order67ResidualDensityRootAtlas

/-! Apply the checked triangle-free atlas to the complement of the residue. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- An atlas cover for the complement transports to any actual labeled
eleven-anchor residue. -/
theorem eleven_anchor_labeled_residue_atlas
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z count : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (level : Array (Array Nat)) (good : List Nat)
    (hCover : ∀ B : SimpleGraph (Fin z), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin count, i.val ∈ good ∧
        Nonempty (B ≃g atlasGraphOfRows (n := z) (level[i.val]?.getD #[]))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    ∃ i : Fin count, i.val ∈ good ∧
      Nonempty ((G.comap j)ᶜ ≃g atlasGraphOfRows (n := z) (level[i.val]?.getD #[])) := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  obtain ⟨hFree, hInd⟩ := eleven_anchor_labeled_residue_restrictions hG hNo14 hI hSize f
  have hTri : AtlasTriangleFree Bᶜ := by
    intro a b c hab hbc hca
    have hcl : Bᶜ.IsNClique 3 ({a,b,c} : Finset (Fin z)) :=
      is3Clique_iff.mpr ⟨a,b,c,hab,Bᶜ.adj_symm hca,hbc,rfl⟩
    have hi : B.IsIndepSet ({a,b,c} : Finset (Fin z)) := by
      simpa only [isClique_compl] using hcl.1
    have h := hInd _ hi
    rw [hcl.2] at h
    omega
  exact hCover Bᶜ hTri (by simpa only [compl_compl] using hFree)

end Erdos151.Order67
