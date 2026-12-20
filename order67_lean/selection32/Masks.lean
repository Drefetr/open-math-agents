import Init

namespace Erdos151.Order67.Selection32.Link

/- A mask names a nonempty set of bits by its binary value minus one.
   A template gives the two endpoint masks, the common mask for the
   remaining true positions, and the common mask for the false positions. -/
abbrev Mask := Fin 7
def readBit (a : Mask) (k : Fin 3) : Bool := (a.val + 1).testBit k.val
def wt (a : Mask) : Nat :=
  (if readBit a 0 then 1 else 0) + (if readBit a 1 then 1 else 0) +
    (if readBit a 2 then 1 else 0)

abbrev Compatible (r s e : Mask) :=
  ∀ k : Fin 3, ¬ (readBit r k = readBit e k ∧ readBit e k = readBit s k)

def pattern : Fin 14 → Mask × Mask × Mask × Mask
  | 0 => (0,1,2,3)
  | 1 => (1,0,0,5)
  | 2 => (3,2,5,0)
  | 3 => (4,3,4,1)
  | 4 => (1,3,3,2)
  | 5 => (3,5,5,0)
  | 6 => (1,0,1,4)
  | 7 => (0,4,4,1)
  | 8 => (5,0,2,3)
  | 9 => (2,1,2,3)
  | 10 => (3,2,4,1)
  | 11 => (0,1,3,2)
  | 12 => (0,3,1,4)
  | _ => (1,3,0,5)

abbrev Fits (r s t b e a d : Mask) :=
  Compatible r s e ∧ Compatible r b a ∧ Compatible s b d ∧
    (∀ k, readBit t k ≠ readBit b k) ∧
    wt r + wt s + wt t + 2 * wt b ≤ 7 ∧
    wt r + wt s + 2 * wt t + 2 * wt b ≤ 9

/-- First valid pattern in lexicographic order of the three input masks.
The kernel checks each entry against Fits. -/
private def choice : List (List (List (Fin 14))) :=
  [[[13,8,8,10,10,8,8],[5,5,5,2,5,2,5],[5,5,5,2,5,2,5],[4,4,4,4,4,4,4],[4,4,4,4,4,4,4],[5,5,5,2,5,2,5],[5,5,5,2,5,2,5]],
   [[3,8,3,10,3,8,3],[3,12,3,2,3,2,3],[3,8,3,2,3,2,3],[3,7,3,7,3,7,3],[3,7,3,7,3,7,3],[3,7,3,2,3,2,3],[3,7,3,2,3,2,3]],
   [[3,8,3,10,3,8,3],[3,5,3,2,3,2,3],[3,5,3,2,3,2,3],[3,4,3,4,3,4,3],[3,4,3,4,3,4,3],[3,5,3,2,3,2,3],[3,5,3,2,3,2,3]],
   [[1,1,1,1,1,1,1],[0,6,0,2,0,2,0],[0,6,0,2,0,2,0],[9,6,9,11,9,6,9],[1,1,1,1,1,1,1],[0,6,0,2,0,2,0],[0,6,0,2,0,2,0]],
   [[1,1,1,1,1,1,1],[0,6,0,2,0,2,0],[0,6,0,2,0,2,0],[4,4,4,4,4,4,4],[1,1,1,1,1,1,1],[0,6,0,2,0,2,0],[0,6,0,2,0,2,0]],
   [[1,1,1,1,1,1,1],[0,6,0,2,0,2,0],[0,6,0,2,0,2,0],[7,6,7,7,7,6,7],[1,1,1,1,1,1,1],[0,6,0,2,0,2,0],[0,6,0,2,0,2,0]],
   [[1,1,1,1,1,1,1],[0,6,0,2,0,2,0],[0,6,0,2,0,2,0],[4,4,4,4,4,4,4],[1,1,1,1,1,1,1],[0,6,0,2,0,2,0],[0,6,0,2,0,2,0]]]

private def pick (e a d : Mask) : Fin 14 :=
  (((choice.getD e.val []).getD a.val []).getD d.val 0)

private def works (e : Mask) := ∀ a d : Mask,
  let p := pattern (pick e a d)
  Fits p.1 p.2.1 p.2.2.1 p.2.2.2 e a d

set_option maxHeartbeats 2000000 in
private theorem template0 : works 0 := by unfold works; decide +kernel
set_option maxHeartbeats 2000000 in
private theorem template1 : works 1 := by unfold works; decide +kernel
set_option maxHeartbeats 2000000 in
private theorem template2 : works 2 := by unfold works; decide +kernel
set_option maxHeartbeats 2000000 in
private theorem template3 : works 3 := by unfold works; decide +kernel
set_option maxHeartbeats 2000000 in
private theorem template4 : works 4 := by unfold works; decide +kernel
set_option maxHeartbeats 2000000 in
private theorem template5 : works 5 := by unfold works; decide +kernel
set_option maxHeartbeats 2000000 in
private theorem template6 : works 6 := by unfold works; decide +kernel

theorem templates : ∀ e a d : Mask, ∃ z : Fin 14,
    Fits (pattern z).1 (pattern z).2.1 (pattern z).2.2.1 (pattern z).2.2.2 e a d := by
  intro e a d
  refine ⟨pick e a d,?_⟩
  have cases : ∀ i : Mask, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  rcases cases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact template0 a d
  · exact template1 a d
  · exact template2 a d
  · exact template3 a d
  · exact template4 a d
  · exact template5 a d
  · exact template6 a d

theorem nonempty : ∀ r : Mask, ∃ k, readBit r k = true := by decide +kernel

theorem encode (bits : Fin 3 → Bool) (h : ∃ k, bits k = true) :
    ∃ r, ∀ k, bits k = readBit r k := by
  have enum : ∀ a b d : Bool, (a = true ∨ b = true ∨ d = true) →
      ∃ r, a = readBit r 0 ∧ b = readBit r 1 ∧ d = readBit r 2 := by decide +kernel
  have idx : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  obtain ⟨k,hk⟩ := h
  obtain ⟨r,hr⟩ := enum (bits 0) (bits 1) (bits 2) (by
    rcases idx k with rfl|rfl|rfl <;> simp [hk])
  refine ⟨r,fun x => ?_⟩
  rcases idx x with rfl|rfl|rfl
  · exact hr.1
  · exact hr.2.1
  · exact hr.2.2

def unitMask : Fin 3 → Mask
  | 0 => 0
  | 1 => 1
  | _ => 3

theorem star_masks : ∀ a b : Mask, ∃ r s t : Mask, wt r = 1 ∧ wt s = 1 ∧ wt t = 1 ∧
    Compatible r s a ∧ Compatible r t b := by
  have h : ∀ a b : Mask, ∃ r s t : Fin 3, Compatible (unitMask r) (unitMask s) a ∧
      Compatible (unitMask r) (unitMask t) b := by decide +kernel
  have cost : ∀ r, wt (unitMask r) = 1 := by decide +kernel
  intro a b
  obtain ⟨r,s,t,hr,ht⟩ := h a b
  exact ⟨_,_,_,cost r,cost s,cost t,hr,ht⟩

end Erdos151.Order67.Selection32.Link
