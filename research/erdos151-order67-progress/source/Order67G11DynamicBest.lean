import Mathlib.Order.MinMax
import Order67G11DynamicSolve

/-! Each optimised rule must pay in both outcomes. The graph may become
colourable immediately or lose any feasible number of live vertices. -/
namespace Erdos151.Order67.G11Core.Dynamic

variable {z t T e u l d i b : Nat} {next : Nat → Nat}

private theorem suffix_last (n : Nat) : suffix z next n ≤ z := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (min_le_left _ _).trans ih

private theorem suffix_step (n c : Nat) (hc : 3 ≤ c) (le : c ≤ n+2) :
    suffix z next n ≤ next c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [suffix]
    by_cases h : c = n+3
    · rw [h]
      exact min_le_right _ _
    exact (min_le_left _ _).trans (ih (by omega))

theorem best_upper
    (ok : ∀ r later, r ≤ 2 → later ≤ z → (∀ c, r < c → 21+c ≤ T → later ≤ next c) →
      quoteAt r t e u l d i later ≤ b) :
    best t T e u l d i z next ≤ b := by
  let many := suffix z next (T-23)
  let pair := min many (next 2)
  let any := min pair (next 1)
  have h : many ≤ z := suffix_last _
  have j : pair ≤ many := min_le_left _ _
  have k : any ≤ pair := min_le_left _ _
  have a (c) (hc : 2 < c) (le : 21+c ≤ T) : many ≤ next c :=
    suffix_step _ _ hc (by omega)
  have p (c) (hc : 1 < c) (le : 21+c ≤ T) : pair ≤ next c := by
    by_cases two : c = 2
    · subst c
      exact min_le_right _ _
    exact j.trans (a c (by omega) le)
  refine max_le (ok 2 many le_rfl h a)
    (max_le (ok 1 pair (by decide) (j.trans h) p)
      (ok 0 any (by decide) (k.trans (j.trans h)) ?_))
  intro c hc le
  by_cases one : c = 1
  · subst c
    exact min_le_right _ _
  exact k.trans (p c (by omega) le)

#print axioms best_upper
end Erdos151.Order67.G11Core.Dynamic
