import Order67ElevenAnchorPrivateMasks

/-! Structural restrictions on the private-contact masks. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- A private vertex has no residual contact in its anchor's link. -/
theorem eleven_anchor_private_mask_avoids_link
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a t : Fin 67} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (ht : t ∈ privateGroup (G := G) I a) (i : Fin z)
    (hi : (elevenAnchorLinkMask f a).testBit i.val = true) :
    (elevenPrivateMask f t).testBit i.val = false := by
  apply Bool.eq_false_iff.mpr
  intro hbit
  exact (privateGroup_bare ht).2
    ⟨(f i).1, ((eleven_anchor_link_mask_bit f a i).mp hi).symm,
      (eleven_private_mask_bit f t i).mp hbit⟩

open Classical in
/-- The support of any private-contact mask contains no residual triangle. -/
theorem eleven_anchor_private_mask_triangle_free
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {t : Fin 67} {z : Nat}
    (hG : G.CliqueFree 4)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    {i j k : Fin z}
    (hi : (elevenPrivateMask f t).testBit i.val = true)
    (hj : (elevenPrivateMask f t).testBit j.val = true)
    (hk : (elevenPrivateMask f t).testBit k.val = true)
    (hij : G.Adj (f i).1 (f j).1) (hik : G.Adj (f i).1 (f k).1)
    (hjk : G.Adj (f j).1 (f k).1) : False := by
  have h3 : G.IsNClique 3 ({(f i).1, (f j).1, (f k).1} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨(f i).1, (f j).1, (f k).1, hij, hik, hjk, rfl⟩
  apply hG _ (h3.insert (a := t) ?_)
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ((eleven_private_mask_bit f t i).mp hi).symm
  · exact ((eleven_private_mask_bit f t j).mp hj).symm
  · exact ((eleven_private_mask_bit f t k).mp hk).symm

end Erdos151.Order67
