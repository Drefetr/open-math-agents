# Hand-off: Derive a tail formula for comparisonFloor

## Starting point

The general allowance layer now has:

- `GeneralAllowance.lean`: recurrence and corrected constants.
- `comparisonFloor N m` currently uses the exact `strong13Table` for
  `m ≤ 67` and the fixed last entry `338` for `67 < m < N`.
- Enumerations pass for `N = 67, 68, 69, 70, 71`.
- The first failure is `N = 72, k = 0, g = 0`.

This is a failure of the generalized allowance lemma, not of Erdős 151.

## Objective

Replace the fixed tail value `338` with an `N`- and `m`-dependent formula that
continues the monotonicity of the comparison floor, then re-run the
enumerations.

## Required work

1. Inspect the order-67 comparison-floor identities:
   - `order67_lean/master/ComparisonFloors.lean` or equivalent
   - `order67_lean/master/Lower.lean`
   - any `strong13` usage in `Allowance.lean`

2. Determine the growth rate of the comparison floor as a function of `m`
   (remaining order) and `N`.

3. Derive a tail formula such that:
   - it agrees with `strong13Table` for `m ≤ 67`;
   - it is monotone in `m`;
   - it specializes correctly at `N = 67`.

4. Update `comparisonFloor` in `GeneralAllowance.lean`.

5. Re-run enumerations for `N = 67` through at least `N = 75`.

6. Record the first new failure, if any.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.

## Verification

- Compile `GeneralAllowance.lean`.
- Run restricted enumerations for at least `N = 67` through `N = 75`.
- Update `GeneralN_Checkpoint.md`.
