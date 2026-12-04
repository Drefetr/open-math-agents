import Order67ElevenAnchorReplayMasks

/-! Canonical ordering of anchor types and link masks for the finite replay. -/

namespace Erdos151.Order67

open Finset TwelveAnchorFloor

open Classical in
/-- The anchors can be relabeled so their private-group sizes and link masks
are sorted together by a single numeric key. -/
theorem eleven_anchor_exists_sorted_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) :
    ∃ g' : Fin 11 ≃ (I : Set (Fin 67)),
      Monotone (fun k => (privateGroup (G := G) I (g' k).1).card * 2 ^ z +
        elevenAnchorLinkMask f (g' k).1) := by
  let key : Fin 11 → Nat := fun k =>
    (privateGroup (G := G) I (g k).1).card * 2 ^ z + elevenAnchorLinkMask f (g k).1
  let π := Tuple.sort key
  refine ⟨π.trans g, ?_⟩
  change Monotone (key ∘ π)
  exact Tuple.monotone_sort key

open Classical in
/-- Sorting the composite key sorts private-group sizes and sorts link masks
within each equal-size block. -/
theorem eleven_anchor_sorted_label_components
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67)))
    (hs : Monotone (fun k => (privateGroup (G := G) I (g k).1).card * 2 ^ z +
      elevenAnchorLinkMask f (g k).1)) :
    ∀ i j, i ≤ j →
      (privateGroup (G := G) I (g i).1).card ≤ (privateGroup (G := G) I (g j).1).card ∧
      ((privateGroup (G := G) I (g i).1).card = (privateGroup (G := G) I (g j).1).card →
        elevenAnchorLinkMask f (g i).1 ≤ elevenAnchorLinkMask f (g j).1) := by
  intro i j hij
  have hkey := hs hij
  dsimp only at hkey
  have hmi := eleven_anchor_link_mask_bound f (g i).1
  have hmj := eleven_anchor_link_mask_bound f (g j).1
  have hbase : 0 < 2 ^ z := pow_pos (by decide) _
  constructor
  · by_contra! h
    nlinarith
  · intro heq
    rw [heq] at hkey
    omega

end Erdos151.Order67
