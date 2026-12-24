import Mathlib
import GeneralContactEstimates

/-! # General deletion recurrence interface

This module is the suggested first deliverable for the n-parametric generalisation.
It fixes the shape of the deletion recurrence used by the order-67 proof, but
does not instantiate any of the finite certificate checks.
-/

namespace Erdos151.GeneralRecurrence

set_option linter.unusedVariables false

/-- Small-order base range derived from the safe-set cap `C = H n - 1`.
At `n = 67` with `H 67 = 14` this is `13`, matching the small active orders
in the order-67 deletion argument. -/
noncomputable def baseOrder (n : ℕ) : ℕ :=
  Erdos151.GeneralContactEstimates.safeSetCap n

/-- High-count threshold, mirroring `Erdos151.General.h`: the corrected
cap-derived bound `N - 2 * (safeSetCap N + 4)` (with `safeSetCap N =
H N - 1`).  When `H 67 = 14` this is `67 - 2 * 17 = 33`. -/
noncomputable def highCountThreshold (n : ℕ) : ℕ :=
  Erdos151.GeneralContactEstimates.highCountThreshold n

/-- Provisional deletion step sizes.  These are intentionally simple and are
meant to be replaced by the n-dependent amounts from the order-67 proof. -/
def tStep (n : ℕ) : ℕ := 1
def eStep (n : ℕ) : ℕ := 1
def dStep (n : ℕ) : ℤ := 1

/-- State variables of a deletion process. -/
structure State (n : ℕ) where
  t : ℕ   -- active order
  e : ℕ   -- excess
  D : ℤ   -- debt
  highs : ℕ

/-- A colourable remainder is one whose active order has reached the small base
range. -/
def ColourableRemainder {n : ℕ} (s : State n) : Prop :=
  s.t ≤ baseOrder n

/-- Provisional debt offset used in the potential. -/
def debtOffset (n : ℕ) : ℤ := 0

/-- Potential for the deletion process. -/
def potential {n : ℕ} (s : State n) : ℤ :=
  s.D - debtOffset n

/-- A deletion step decreases the active order and excess by at least the fixed
step sizes, and decreases the potential by at least `dStep n`. -/
def DeletionStep {n : ℕ} (s s' : State n) : Prop :=
  s'.t + tStep n ≤ s.t ∧
    s'.e + eStep n ≤ s.e ∧
    potential s' + dStep n ≤ potential s

/-- Base-case assumption: small active orders are colourable remainders. -/
def SmallOrderBase (n : ℕ) : Prop :=
  ∀ s : State n, s.t ≤ baseOrder n → ColourableRemainder s

/-- If every deletion step decreases the active order by at least `tStep n`,
then a process starting at `s₀` reaches a colourable remainder after at most
`s₀.t + 1` steps.  The potential hypothesis records the monotonicity required
by the deletion interface. -/
theorem eventual_colourable_remainder
    (n : ℕ)
    (seq : ℕ → State n)
    (s₀ : State n)
    (h0 : seq 0 = s₀)
    (hstep : ∀ i, @DeletionStep n (seq i) (seq (i + 1)))
    (hpot : ∀ i, potential (seq (i + 1)) + dStep n ≤ potential (seq i))
    (base : SmallOrderBase n) :
    ∃ k ≤ s₀.t + 1, ColourableRemainder (seq k) := by
  by_contra hnone
  have hlarge : ∀ k ≤ s₀.t + 1, baseOrder n < (seq k).t := by
    intro k hk
    by_contra hle
    have hcr : ColourableRemainder (seq k) := by
      unfold ColourableRemainder
      omega
    exact hnone ⟨k, hk, hcr⟩
  have ht : ∀ k, (seq k).t + k * tStep n ≤ s₀.t := by
    intro k
    induction k with
    | zero =>
        simp [h0]
    | succ k ih =>
        have step := (hstep k).1
        calc
          (seq (k + 1)).t + (k + 1) * tStep n
              = (seq (k + 1)).t + tStep n + k * tStep n := by ring
            _ ≤ (seq k).t + k * tStep n := by omega
            _ ≤ s₀.t := ih
  have ht' := ht (s₀.t + 1)
  simp [tStep] at ht'
  omega

/-- The high-count lower bound for an obstruction, expressed as a property of a
state. -/
def HasHighCount (n : ℕ) (s : State n) : Prop :=
  s.highs ≥ highCountThreshold n

end Erdos151.GeneralRecurrence