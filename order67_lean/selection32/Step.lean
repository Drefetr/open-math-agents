import order67_lean.selection32.Counts

namespace Erdos151.Order67.Selection32
open Reduction Exterior41

noncomputable def ell (G : Host) (v : V) := into (marked G) (inactive G) v

/-- The two starting-graph improvements apply only when all earlier marked
neighbours are inactive lows. -/
def qStep (i0 l s : Nat) : Nat :=
  if i0 ≤ 6 ∧ s = l then 0 else if s = 7 ∧ s = l then 4 else q s

theorem qStep_le (i0 l s : Nat) : qStep i0 l s ≤ q s := by
  unfold qStep
  split
  · exact Nat.zero_le _
  split
  · rename_i h
    rw [h.1]
    decide
  · exact Nat.le_refl _

end Erdos151.Order67.Selection32
