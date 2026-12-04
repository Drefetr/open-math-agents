import Order67ElevenAnchorLinkMasks

/-! Coverage and unique-contact semantics for the anchor-mask replay. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_mask_coverage
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hLocal : OrdinaryLocal G I)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) (i : Fin z) :
    ∃ a ∈ I, (elevenAnchorLinkMask f a).testBit i.val = true := by
  obtain ⟨a, ha, hadj⟩ := hLocal.1 (f i).1 (mem_residue.mp (f i).property).1
  exact ⟨a, ha, (eleven_anchor_link_mask_bit f a i).mpr hadj.symm⟩

open Classical in
theorem eleven_anchor_unique_mask_iff
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    {a : Fin 67} (ha : a ∈ I) (i : Fin z) :
    (f i).1 ∈ ordinaryUnique (G := G) I (residue (G := G) I) a ↔
      (elevenAnchorLinkMask f a).testBit i.val = true ∧
        ∀ b ∈ I, b ≠ a → (elevenAnchorLinkMask f b).testBit i.val = false := by
  constructor
  · intro hx
    have heq := (mem_filter.mp hx).2
    have hadj : G.Adj a (f i).1 := by
      have h : a ∈ ordinaryNeighbors (G := G) I (f i).1 := by rw [heq]; simp
      exact ((mem_ordinaryNeighbors.mp h).2).symm
    refine ⟨(eleven_anchor_link_mask_bit f a i).mpr hadj, ?_⟩
    intro b hb hne
    apply Bool.eq_false_iff.mpr
    intro hbit
    have hbN : b ∈ ordinaryNeighbors (G := G) I (f i).1 :=
      mem_ordinaryNeighbors.mpr ⟨hb, ((eleven_anchor_link_mask_bit f b i).mp hbit).symm⟩
    exact hne (by simpa only [heq, mem_singleton] using hbN)
  · rintro ⟨hbit, hrest⟩
    refine mem_filter.mpr ⟨(f i).property, ?_⟩
    ext b
    constructor
    · intro hbN
      have ⟨hb, hadj⟩ := mem_ordinaryNeighbors.mp hbN
      by_contra hne
      have hne' : b ≠ a := by simpa only [mem_singleton] using hne
      have hfalse := hrest b hb hne'
      have htrue := (eleven_anchor_link_mask_bit f b i).mpr hadj.symm
      rw [hfalse] at htrue
      cases htrue
    · intro hb
      have hb' : b = a := mem_singleton.mp hb
      subst b
      exact mem_ordinaryNeighbors.mpr ⟨ha, ((eleven_anchor_link_mask_bit f a i).mp hbit).symm⟩

end Erdos151.Order67
