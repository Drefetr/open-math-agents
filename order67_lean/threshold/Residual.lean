import order67_lean.reduction.Host

/-! The obstruction keeps both hosts on the same labels. No numerical exclusion
or assumption on the original high count enters this step. -/

namespace Erdos151.Order67.Threshold

open Reduction

/-- The full output of `Reduction.reduce67` for the original G and completed F.
In particular the high counts satisfy h₀ ≤ h, in that direction only. -/
def Output (G F : Graph (Fin 67)) : Prop :=
  K4Free F ∧ Cap F ∧ ¬ Colourable (marked F) ∧
  (∀ ⦃x y⦄, Bare G x y → Bare F x y) ∧
  (∀ v, bareDegree G v ≤ bareDegree F v) ∧
  (∀ v, 6 ≤ bareDegree G v → 6 ≤ bareDegree F v) ∧
  highCount G ≤ highCount F ∧
  Sub (marked F) (marked G) ∧ (∀ S, Safe F S → Safe G S) ∧
  (∀ Q, Witness F Q ↔ Witness G Q) ∧
  NoSigning F ∧ Complete F ∧ (∀ v, 6 ≤ degree F v ∧ degree F v ≤ 13) ∧
  ∃ J, TrimTo G J ∧ NoSigning J ∧ FillTo J F

/-- The single remaining graph exclusion. Keeping G allows an original lower
bound to be used before transferring it to the completed host F. -/
def NoObstruction : Prop :=
  ¬ ∃ G F : Graph (Fin 67), K4Free G ∧ Cap G ∧ ¬ Colourable (marked G) ∧ Output G F

theorem exclude_original (exclude : NoObstruction) (G : Graph (Fin 67))
    (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G)) : False := by
  obtain ⟨F, out⟩ := reduce67 G h4 cap bad
  exact exclude ⟨G, F, h4, cap, bad, out⟩

end Erdos151.Order67.Threshold
