import order67_lean.comparisonfloors.Survivors

/-! Numerical domain at H=32. A range has no graph-exclusion content by itself. -/
namespace Erdos151.Order67.ComparisonFloors

def priced32 (e t d : Nat) : Prop :=
  (e = 18 ∧ 34 ≤ d) ∨ (e = 20 ∧ 33 ≤ d) ∨ (e = 22 ∧ 32 ≤ d) ∨
  (e = 24 ∧ t ≤ 28 ∧ d ≤ 31) ∨ (e = 24 ∧ 32 ≤ d) ∨
  (e = 26 ∧ d ≤ 33) ∨ (e = 26 ∧ 34 ≤ d) ∨ e = 28 ∨
  (30 ≤ e ∧ e ≤ 32) ∨ (34 ≤ e ∧ e ≤ 38) ∨ (40 ≤ e ∧ e ≤ 46) ∨
  (48 ≤ e ∧ e ≤ 102)

def residual32 (e t d : Nat) : Prop :=
  (e = 18 ∧ (t ≤ 28 ∨ 32 ≤ t) ∧ d ≤ 33) ∨ (e = 20 ∧ d ≤ 32) ∨
  (e = 22 ∧ d ≤ 31) ∨ (e = 24 ∧ 29 ≤ t ∧ d ≤ 31)

theorem split32 {e t d : Nat} (lo : 18 ≤ e) (hi : e ≤ 102) (even : e % 2 = 0)
    (skip : e = 18 → t ≤ 28 ∨ 32 ≤ t) :
    ¬ priced32 e t d ↔ residual32 e t d := by
  unfold priced32 residual32
  omega

theorem remaining32 {e t d : Nat} (lo : 18 ≤ e) (hi : e ≤ 102) (even : e % 2 = 0)
    (lt : 27 ≤ t) (ut : t ≤ 35) (ld : e ≤ d) (ud : d ≤ 5*t)
    (skip : e = 18 → t ≤ 28 ∨ 32 ≤ t)
    (excluded : ∀ i j k : Nat, 18 ≤ i → i ≤ 102 → i % 2 = 0 →
      27 ≤ j → j ≤ 35 → i ≤ k → k ≤ 5*j → priced32 i j k → False) :
    residual32 e t d :=
  (split32 lo hi even skip).mp (excluded e t d lo hi even lt ut ld ud)

end Erdos151.Order67.ComparisonFloors
