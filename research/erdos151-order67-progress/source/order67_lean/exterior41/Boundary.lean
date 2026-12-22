import order67_lean.exterior41.Exterior41

/-! These are arithmetic boundary tests, with no graph realisability claim. -/

namespace Erdos151.Order67.Exterior41.Tests

theorem selection_threshold :
    (41 - 26 : Nat) = 15 ∧ ¬ (41 - 26 : Nat) < 15 ∧ (41 - 33 : Nat) < 9 ∧
      ¬ (41 - 32 : Nat) < 9 ∧ (41 - 42 : Nat) = 0 := by decide

theorem lower_at_eight : max (25 : Int) (2*25-40) = 5*8-15 := by decide

theorem improvement_needed :
    max (39 : Int) (2*39-24) ≤ 5*12-6 ∧
    ¬ max (39 : Int) (2*39-22) ≤ 5*12-5 ∧
    max (39 : Int) (2*39-22) = 5*12-4 := by decide

theorem no_thirteen : ¬ max (41 : Int) (2*41-13) ≤ 5*13 := by decide

theorem nine_bad : ¬ Caps 9 15 0 1 0 := by
  intro h
  have := (h.nine rfl).2 rfl
  omega

theorem ten_bad : ¬ Caps 10 13 2 1 0 := by
  intro h
  have := (h.ten rfl).2 rfl (by decide)
  omega

theorem eleven_bad : ¬ Caps 11 11 0 0 1 := by
  intro h
  have := (h.eleven rfl).2
  omega

theorem ten_tight : Caps 10 13 1 1 0 := by
  constructor <;> intros <;> omega

theorem edge_boundary :
    (13 : Int)*(2*123-8*26) = 19*26 ∧
    ¬ (13 : Int)*(2*124-8*26) ≤ 19*26 ∧
    (13 : Int)*(2*124-8*27) ≤ 19*27 := by decide

theorem loss_boundary : (123 : Int)-65 = 58 ∧ (123 : Int)-64 > 58 := by decide

theorem score_boundary : 0 < A + 6*C*(123-123) ∧ A + 6*C*(122-123) < 0 := by decide

theorem bare_boundary :
    (269 : Int)*34 + 514*2 ≤ 10623 ∧ (269 : Int)*34 + 514*3 > 10623 ∧
    (9 : Int) < 13+5 := by decide

end Erdos151.Order67.Exterior41.Tests
