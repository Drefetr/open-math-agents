import Order67ElevenAnchorReplayBoolean

/-! Exhaustive finite private-mask tuples for one replay group. -/

namespace Erdos151.Order67

open Finset

/-- All lists of a prescribed length over a finite list of allowed masks. -/
def elevenMaskTuples (allowed : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => allowed.flatMap fun m => (elevenMaskTuples allowed n).map (m :: ·)

theorem eleven_mask_tuples_complete (allowed xs : List Nat) :
    (∀ x ∈ xs, x ∈ allowed) → xs ∈ elevenMaskTuples allowed xs.length := by
  induction xs with
  | nil => simp [elevenMaskTuples]
  | cons m xs ih =>
    intro h
    have hm : m ∈ allowed := h m (by simp)
    have hxs : ∀ x ∈ xs, x ∈ allowed := by
      intro x hx
      exact h x (by simp [hx])
    simp only [List.length_cons, elevenMaskTuples, List.mem_flatMap]
    exact ⟨m, hm, List.mem_map.mpr ⟨xs, ih hxs, rfl⟩⟩

/-- A private mask avoids its anchor link and has triangle-free support. -/
def elevenPrivateMaskAllowed {z : Nat} (rows : Fin z → Nat) (link m : Nat) : Bool :=
  elevenAllFin z (fun i => decide (link.testBit i.val = true → m.testBit i.val = false)) &&
    elevenLocalTriangleCheck rows (maskFinset (n := z) m)

def elevenAllowedPrivateMasks {z : Nat} (rows : Fin z → Nat) (link : Nat) : List Nat :=
  (List.range (2 ^ z)).filter (elevenPrivateMaskAllowed rows link)

def elevenTupleAt {n : Nat} (xs : List Nat) (i : Fin n) : Nat :=
  xs[i.val]?.getD 0

def elevenTupleCost {z : Nat} (xs : List Nat) : Nat :=
  (xs.map fun m => (maskFinset (n := z) m).card).sum

/-- All allowed length-n tuples passing every local witness test. -/
def elevenLocalPrivateChoices {z n : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (k : Fin 11) : List (List Nat) :=
  (elevenMaskTuples (elevenAllowedPrivateMasks rows (anchor k)) n).filter fun xs =>
    elevenReplayNumericLocalCheck rows anchor k (elevenTupleAt (n := n) xs)

end Erdos151.Order67
