import order67_lean.lowerprices.Interface

/-! Mode 0 at j=0. A word is the loss for one debt, indexed starting
at e. We check an affine upper bound at every debt used, without trusting
a prefix maximum or a hull. -/
namespace Erdos151.Order67.LowerPrices
namespace Loss

def get (data e d : Nat) := (data >>> (10*(d-e))) % 1024

def test (data t e : Nat) : Bool :=
  (List.range (5*t-e+1)).all fun i =>
    decide (7 * get data e (e+i) + 107 ≤ 3*t + 9*e + 7*(e+i))

theorem test_sound {data t e d : Nat} (ok : test data t e = true)
    (lo : e ≤ d) (hi : d ≤ 5*t) :
    7 * get data e d + 107 ≤ 3*t + 9*e + 7*d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr (by omega)))

def line (row : Nat → Nat) (t : Nat) : Bool :=
  (List.range 48).all fun j =>
    let e := 8+2*j
    decide (48*e < 14*t) || test (row e) t e

theorem line_sound {row : Nat → Nat} {t e d : Nat} (ok : line row t = true)
    (lb : 8 ≤ e) (ub : e ≤ 102) (even : e%2 = 0)
    (den : 14*t ≤ 48*e) (lo : e ≤ d) (hi : d ≤ 5*t) :
    7 * get (row e) e d + 107 ≤ 3*t + 9*e + 7*d := by
  have h := List.all_eq_true.mp ok (e/2-4) (List.mem_range.mpr (by omega))
  simp only [show 8+2*(e/2-4) = e by omega,Bool.or_eq_true,decide_eq_true_eq] at h
  exact test_sound (h.resolve_left (by omega)) lo hi

end Loss
end Erdos151.Order67.LowerPrices
