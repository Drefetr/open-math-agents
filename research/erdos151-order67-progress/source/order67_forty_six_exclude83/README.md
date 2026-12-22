# Order 67 · 46 highs · exclusion of 83 cut edges

Continuation of the 16 December 2026 snapshot in
`C:\Users\Drefetr\Downloads\Erdos151-Order67-46Highs\Erdos151-Order67-46Highs`.

* [`Order67Exclude83.md`](Order67Exclude83.md) proves that in the 46-high case,
  `m = 94, E = 83` is impossible. It uses the existing incidence bounds,
  degree-eight uniqueness, a four-high bundle forcing all low degrees at most
  ten, and a refined high-side coverage estimate that saves one unit for each
  exceptional `(8,8)` high.
* [`Order67Exclude83.lean`](Order67Exclude83.lean) checks the arithmetic in
  Lean 4.33.1 with Mathlib. It contains `p_gt_three_a`, `exclude83_capped`
  and the scaled sum theorem `coverage_sum`.

After this exclusion, the 46-high range is

    88 ≤ m ≤ 94,    77 ≤ E ≤ 273 − 2m,

and at `m = 94` only `E = 84` and `E = 85` remain. The full 46-high case is
still open.

## Check

From this directory, with the workspace Mathlib checkout available:

    lake env lean Order67Exclude83.lean

The three printed theorems depend only on standard Lean/Mathlib axioms
(`propext`, `Quot.sound`, and `Classical.choice` for the Finset sum theorem).
