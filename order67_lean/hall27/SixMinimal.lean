import order67_lean.hall27.Six
import order67_lean.hall27.TrialMinimal

/-! The remaining six-position test may enumerate only minimal choices. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

def NoFourMinimal : Prop :=
  ∀ {F I W B}, Trial F I W B → Essential F I W B → count I = 4 → count W = 6 →
    6 ≤ twice (cut F W) → twice (cut F W) ≤ 10 →
    (∀ x, I x → count (B x) = 4) →
    (∀ x, I x → (∀ y, W y → 0 < into F (B x) y) ∧ 8 ≤ mass F W (B x)) → False

theorem noFour_of_minimal (test : NoFourMinimal) : NoFour := by
  intro F I W B tr n z lo hi sz inc
  obtain ⟨H,_,same,t,ess⟩ := minimise_trial tr
  rw [same.edges_eq] at lo hi
  apply test t ess n z lo hi sz
  intro x ix
  obtain ⟨hit,charge⟩ := inc x ix
  constructor
  · intro y wy
    rw [← same.row_eq (B x) y wy]
    exact hit y wy
  · have eq : mass F W (B x) = mass H W (B x) := by
      rw [mass_symm,mass_symm H]
      exact total_congr fun y => by rw [same.into_eq y]
    exact eq ▸ charge

end Erdos151.Order67.LocalHall
