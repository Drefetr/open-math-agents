import order67_lean.selection32.Charges

namespace Erdos151.Order67.Selection32
open Reduction Exterior41

/-- The extension beyond 13 has the same last slope. -/
def theta (k : Nat) : Int :=
  if k ≤ 9 then 0 else if k = 10 then 6 else 14 * (k : Int) - 138

theorem theta_values : (List.range 14).map theta =
    [0,0,0,0,0,0,0,0,0,0,6,16,30,44] := by decide

theorem theta_range {a b : Nat} (h : a ≤ b) :
    theta a ≤ theta b ∧ theta b - theta a ≤ 14*((b : Int)-a) := by
  unfold theta
  split <;> split <;> repeat first | omega | split

theorem theta_nonneg (a : Nat) : 0 ≤ theta a := (theta_range (Nat.zero_le a)).1

theorem theta_mono {x y : Nat} (h : x ≤ y) : theta x ≤ theta y :=
  (theta_range h).1

theorem theta_step {x y : Nat} (h : x ≤ y + 1) : theta x ≤ theta y + 14 := by
  have := theta_mono h
  have := (theta_range (show y ≤ y + 1 by omega)).2
  omega

noncomputable def highPenalty (G : Host) (z : V → Fin 3 → Nat) : Int :=
  highSum G fun v => theta (bareDegree G v + z v 0) +
    theta (bareDegree G v + z v 1) + theta (bareDegree G v + z v 2)

noncomputable def highBare (G : Host) (x : V) : Nat :=
  count (fun v => highs G v ∧ Bare G x v)

/-- The exact quotient and remainder in Check32.penalty. -/
def phi (b j : Nat) : Int :=
  let u := (j + q j) / 3
  let r := (j + q j) % 3
  (3 - (r : Int)) * theta (b+u) + r * theta (b+u+1)

/-- Supporting lines of the discrete penalty. -/
private theorem lower (n : Nat) :
    0 ≤ theta n ∧ 6*(n : Int)-54 ≤ theta n ∧
    10*(n : Int)-94 ≤ theta n ∧ 14*(n : Int)-138 ≤ theta n := by
  unfold theta
  split <;> first | omega | split <;> omega

private theorem balanced (t r : Nat) (h : r ≤ 2) :
    let f := (3 - (r : Int)) * theta t + r * theta (t+1)
    let n := 3*(t : Int)+r
    f = 0 ∨ f = 6*n-162 ∨ f = 10*n-282 ∨ f = 14*n-414 := by
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp only [theta,Int.natCast_zero,Int.natCast_succ] <;>
    split <;> split <;> repeat first | omega | split

/-- Convexity and the 14-Lipschitz estimate in one step. In particular no
lower bound on the number of inserted copies is needed. -/
theorem local_charge (b j s a c d : Nat) (h : s ≤ j)
    (budget : (a : Int)+c+d-s ≤ q s) :
    let p := (a : Int)+c+d-s
    116*p - (theta (b+a) + theta (b+c) + theta (b+d)) ≤
      116*(q j : Int) - phi b j + 14*((j : Int)-s) - 102*((q j : Int)-p) := by
  have := q_mono h
  have ba := lower (b+a)
  have bc := lower (b+c)
  have bd := lower (b+d)
  have k := balanced (b + (j + q j)/3) ((j + q j)%3) (by omega)
  unfold phi
  dsimp only at k ⊢
  omega

noncomputable def profile (G : Host) (j : V → Nat) : Int :=
  highSum G fun v => 116*(q (j v) : Int) - phi (bareDegree G v) (j v)

theorem high_charge {G : Host} {s j : V → Nat} {z : V → Fin 3 → Nat} {MHH S : Int}
    (budget : ∀ v, highs G v → s v ≤ j v ∧ surplus s z v ≤ q (s v))
    (pair : highSum G (fun v => (j v : Int)-s v) = MHH)
    (save : S ≤ 102 * highSum G (fun v => (q (j v) : Int) - surplus s z v)) :
    116 * highSum G (surplus s z) - highPenalty G z ≤ profile G j + 14*MHH - S := by
  apply Int.le_trans _ (Int.sub_le_sub_left save _)
  rw [← pair]
  unfold highPenalty profile highSum
  rw [← total_mul, ← total_sub, ← total_mul, ← total_add, ← total_mul, ← total_sub]
  apply total_le
  intro v
  by_cases h : highs G v
  · simp only [keep,if_pos h]
    exact local_charge _ _ _ _ _ _ (budget v h).1 (budget v h).2
  · simp [keep,h]

end Erdos151.Order67.Selection32
