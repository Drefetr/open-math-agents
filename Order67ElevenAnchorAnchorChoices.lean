import Order67ElevenAnchorReplayBoolean
import Order67ElevenAnchorLinkMasks

/-! Complete finite choice lists for ordinary anchor/residue masks. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenAnchorMaskCap : Nat → Nat
  | 0 => 8
  | 1 => 5
  | 2 => 2
  | _ => 0

/-- A size-two private group has a clique for its residual link. -/
def elevenAnchorCliqueCheck {z : Nat} (rows : Fin z → Nat) (m : Nat) : Bool :=
  elevenAllFin z fun i => elevenAllFin z fun j =>
    decide (i ∈ maskFinset (n := z) m → j ∈ maskFinset (n := z) m →
      i ≠ j → (rows i).testBit j.val = true)

theorem eleven_anchor_clique_check_iff {z : Nat} (rows : Fin z → Nat) (m : Nat) :
    elevenAnchorCliqueCheck rows m = true ↔
      ∀ i ∈ maskFinset (n := z) m, ∀ j ∈ maskFinset (n := z) m,
        i ≠ j → (rows i).testBit j.val = true := by
  simp only [elevenAnchorCliqueCheck, eleven_all_fin_iff, decide_eq_true_eq]
  aesop

/-- Anchor choices satisfy the link cap, triangle restriction, and the
size-two clique condition. -/
def elevenAnchorChoiceCheck {z : Nat} (rows : Fin z → Nat) (p m : Nat) : Bool :=
  decide ((maskFinset (n := z) m).card ≤ elevenAnchorMaskCap p) &&
    elevenLocalTriangleCheck rows (maskFinset (n := z) m) &&
      (if p = 2 then elevenAnchorCliqueCheck rows m else true)

def elevenAnchorChoices {z : Nat} (rows : Fin z → Nat) (p : Nat) : List Nat :=
  (List.range (2 ^ z)).filter (elevenAnchorChoiceCheck rows p)

open Classical in
/-- Every physical anchor mask appears in its finite choice list. -/
theorem eleven_anchor_actual_mask_mem_choices
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) {a : Fin 67} (ha : a ∈ I)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (rows : Fin z → Nat)
    (hRows : ∀ i j, (rows i).testBit j.val = true ↔ G.Adj (f i).1 (f j).1) :
    elevenAnchorLinkMask f a ∈
      elevenAnchorChoices rows (privateGroup (G := G) I a).card := by
  let p := (privateGroup (G := G) I a).card
  let m := elevenAnchorLinkMask f a
  have hp : p ≤ 3 := eleven_anchor_private_size_le_three hNo14 hI hSize ha
  have hCaps := eleven_anchor_link_mask_caps hG hNo14 hI hSize ha f
  change (p = 0 → (maskFinset (n := z) m).card ≤ 8) ∧
    (p = 1 → (maskFinset (n := z) m).card ≤ 5) ∧
    (p = 2 → (maskFinset (n := z) m).card ≤ 2) ∧
    (p = 3 → (maskFinset (n := z) m).card = 0) at hCaps
  have hCap : (maskFinset (n := z) m).card ≤ elevenAnchorMaskCap p := by
    have hCases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases hCases with h | h | h | h
    · simpa [h, elevenAnchorMaskCap] using hCaps.1 h
    · simpa [h, elevenAnchorMaskCap] using hCaps.2.1 h
    · simpa [h, elevenAnchorMaskCap] using hCaps.2.2.1 h
    · simpa [h, elevenAnchorMaskCap] using hCaps.2.2.2 h
  have hTri : elevenLocalTriangleCheck rows (maskFinset (n := z) m) = true := by
    apply (eleven_local_triangle_check_iff rows _).mpr
    intro i hi j hj l hl htriangle
    have hi' : G.Adj a (f i).1 := (eleven_anchor_link_mask_bit f a i).mp (mem_maskFinset.mp hi)
    have hj' : G.Adj a (f j).1 := (eleven_anchor_link_mask_bit f a j).mp (mem_maskFinset.mp hj)
    have hl' : G.Adj a (f l).1 := (eleven_anchor_link_mask_bit f a l).mp (mem_maskFinset.mp hl)
    have h3 : G.IsNClique 3 ({(f i).1, (f j).1, (f l).1} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨(f i).1, (f j).1, (f l).1,
        (hRows i j).mp htriangle.1, (hRows i l).mp htriangle.2.1,
        (hRows j l).mp htriangle.2.2, rfl⟩
    apply hG _ (h3.insert (a := a) ?_)
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hClique : p = 2 → elevenAnchorCliqueCheck rows m = true := by
    intro hp2
    apply (eleven_anchor_clique_check_iff rows m).mpr
    intro i hi j hj hne
    apply (hRows i j).mpr
    exact eleven_anchor_size_two_mask_is_clique hG hNo14 hI hSize ha hp2 f hne
      (mem_maskFinset.mp hi) (mem_maskFinset.mp hj)
  change m ∈ elevenAnchorChoices rows p
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (eleven_anchor_link_mask_bound f a), ?_⟩
  by_cases hp2 : p = 2
  · have hc : (maskFinset (n := z) m).card ≤ elevenAnchorMaskCap 2 := by
      simpa [hp2] using hCap
    simp [elevenAnchorChoiceCheck, hc, hTri, hp2, hClique hp2]
  · simp [elevenAnchorChoiceCheck, hCap, hTri, hp2]

end Erdos151.Order67
