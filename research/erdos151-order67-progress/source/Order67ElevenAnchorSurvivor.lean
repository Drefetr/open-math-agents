import Order67ElevenAnchorResidualMasks

/-! Exclude the full-link survivor of the eleven-anchor finite replay. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- Five residual vertices all meeting one of two anchors, and meeting no
other anchor, give a safe fourteen after deleting those two anchors. -/
theorem eleven_anchor_full_link_survivor_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    {u v : Fin 67} (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v)
    (f : Fin 5 ≃ (residue (G := G) I : Set (Fin 67)))
    (hfull : ∀ i : Fin 5, (elevenAnchorLinkMask f u).testBit i.val = true)
    (hzero : ∀ a ∈ I, a ≠ u → a ≠ v → ∀ i : Fin 5,
      (elevenAnchorLinkMask f a).testBit i.val = false) : False := by
  let R := residue (G := G) I
  have hRcard : R.card = 5 := by
    have h := Fintype.card_congr f
    simpa [R] using h.symm
  have hIR : Disjoint I R := Finset.disjoint_left.mpr fun _ hi hr =>
    (mem_residue.mp hr).1 hi
  have hLink : ∀ r ∈ R, G.Adj u r := by
    intro r hr
    obtain ⟨i, hi⟩ := f.surjective ⟨r,hr⟩
    have heq : (f i).1 = r := congrArg Subtype.val hi
    rw [← heq]
    exact (eleven_anchor_link_mask_bit f u i).mp (hfull i)
  have hTri : G.CliqueFreeOn (R : Set (Fin 67)) 3 := by
    intro S hS hCl
    exact hG _ (hCl.insert (a := u) (fun r hr => hLink r (hS hr)))
  have hMiss : ∀ a ∈ (I.erase u).erase v, ∀ r ∈ R, ¬ G.Adj a r := by
    intro a ha r hr har
    have haI : a ∈ I := mem_of_mem_erase (mem_of_mem_erase ha)
    have hau : a ≠ u := (mem_erase.mp (mem_of_mem_erase ha)).1
    have hav : a ≠ v := (mem_erase.mp ha).1
    obtain ⟨i, hi⟩ := f.surjective ⟨r,hr⟩
    have heq : (f i).1 = r := congrArg Subtype.val hi
    have hbit : (elevenAnchorLinkMask f a).testBit i.val = true :=
      (eleven_anchor_link_mask_bit f a i).mpr (by simpa [heq] using har)
    rw [hzero a haI hau hav i] at hbit
    cases hbit
  obtain ⟨hSafe, hCard⟩ :=
    safe_fourteen_of_erase_two_and_link hI hSize hu hv hne hIR hRcard hTri hLink hMiss
  have h := hNo14 _ hSafe
  omega

end Erdos151.Order67
