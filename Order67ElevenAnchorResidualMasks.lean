import Order67ElevenAnchorResidualLabels
import Order67ElevenAnchorLinkCaps
import Order67HighMaskCode

/-! Little-endian residual adjacency rows for the finite replay. -/

namespace Erdos151.Order67

open Finset

open Classical in
/-- The ordinary-neighbor mask of one vertex of a labeled residue. -/
noncomputable def elevenResidualRow {z : Nat} (B : SimpleGraph (Fin z))
    (i : Fin z) : Nat := rootMaskCode (univ.filter (B.Adj i))

open Classical in
theorem eleven_residual_row_bit {z : Nat} (B : SimpleGraph (Fin z))
    (i j : Fin z) :
    (elevenResidualRow B i).testBit j.val = true ↔ B.Adj i j := by
  simp [elevenResidualRow]

open Classical in
theorem eleven_residual_row_bound {z : Nat} (B : SimpleGraph (Fin z))
    (i : Fin z) : elevenResidualRow B i < 2 ^ z :=
  rootMaskCode_bound _

open Classical in
theorem eleven_residual_row_loopless {z : Nat} (B : SimpleGraph (Fin z))
    (i : Fin z) : (elevenResidualRow B i).testBit i.val = false := by
  simp [elevenResidualRow]

open Classical in
theorem eleven_residual_row_symmetric {z : Nat} (B : SimpleGraph (Fin z))
    (i j : Fin z) :
    (elevenResidualRow B i).testBit j.val =
      (elevenResidualRow B j).testBit i.val := by
  simp [elevenResidualRow, B.adj_comm]

open Classical in
/-- The bits of an anchor mask record its ordinary contacts to the labeled
residue. -/
noncomputable def elevenAnchorLinkMask {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {z : Nat} (f : Fin z ≃ (TwelveAnchorFloor.residue (G := G) I : Set (Fin 67)))
    (a : Fin 67) : Nat := rootMaskCode (univ.filter fun i => G.Adj a (f i).1)

open Classical in
theorem eleven_anchor_link_mask_bit {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {z : Nat} (f : Fin z ≃ (TwelveAnchorFloor.residue (G := G) I : Set (Fin 67)))
    (a : Fin 67) (i : Fin z) :
    (elevenAnchorLinkMask f a).testBit i.val = true ↔ G.Adj a (f i).1 := by
  simp [elevenAnchorLinkMask]

open Classical in
theorem eleven_anchor_link_mask_bound {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {z : Nat} (f : Fin z ≃ (TwelveAnchorFloor.residue (G := G) I : Set (Fin 67)))
    (a : Fin 67) : elevenAnchorLinkMask f a < 2 ^ z :=
  rootMaskCode_bound _

open Classical in
/-- Two private vertices force the corresponding anchor-mask support to be a
clique in the labeled residual graph. -/
theorem eleven_anchor_size_two_mask_is_clique
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) {a : Fin 67} (ha : a ∈ I)
    (hp : (TwelveAnchorFloor.privateGroup (G := G) I a).card = 2)
    (f : Fin z ≃ (TwelveAnchorFloor.residue (G := G) I : Set (Fin 67)))
    {i j : Fin z} (hne : i ≠ j)
    (hi : (elevenAnchorLinkMask f a).testBit i.val = true)
    (hj : (elevenAnchorLinkMask f a).testBit j.val = true) :
    G.Adj (f i).1 (f j).1 := by
  have hi' : (f i).1 ∈ tenAnchorLink (G := G) I a :=
    mem_filter.mpr ⟨(f i).property, (eleven_anchor_link_mask_bit f a i).mp hi⟩
  have hj' : (f j).1 ∈ tenAnchorLink (G := G) I a :=
    mem_filter.mpr ⟨(f j).property, (eleven_anchor_link_mask_bit f a j).mp hj⟩
  exact eleven_anchor_size_two_link_clique hG hNo14 hI hSize ha hp hi' hj'
    (fun h => hne (f.injective (Subtype.ext h)))

end Erdos151.Order67
