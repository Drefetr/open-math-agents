# Hand-off: Debug and correct the allowance constants until they generalize

## Starting point

The general layer contains:

- `GeneralAllowance.lean`: recurrence, `N = 67` sanity checks, and a
  newly added `N = 68` enumeration that compiles.
- `N = 69` and `N = 70` enumerations fail.
- `GeneralContactEstimates.lean`: incidence-derived contact coefficients.
- `GeneralIntegration.lean`: integration skeleton.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Find the correct `N`-dependent allowance constants so that the parametric
inequality holds for a nontrivial range beyond `N = 67`, and keep working
until that is achieved.

## Required work

1. Extract a concrete counterexample from the failed `N = 69` or `N = 70`
   enumeration:
   - identify the failing `k` and `g`;
   - identify which side of the inequality fails;
   - identify the allowance value at that point.

2. Compare the counterexample with the order-67 incidence identities:
   - check each constant against the corresponding quantity in
     `order67_lean/master/Allowance.lean`,
     `Budget.lean`, `Drop.lean`, `Debt.lean`,
     `LiveGain.lean`, and `Payment.lean`;
   - check whether `comparisonFloor` should depend on `N` as well as on `m`;
   - check whether `maxDebt` should use a different base order.

3. Correct one constant at a time and re-run the enumeration after each
   correction.  Do not change multiple constants simultaneously without
   recording which change fixed the failure.

4. After a correction makes `N = 69` pass, test `N = 70`, then `N = 71`,
   and so on, until a stable range is found.

5. Update `GeneralAllowance.lean` with the corrected constants and document
   the derivation and the tested range.

6. Update `GeneralN_Checkpoint.md`.

## Persistence requirement

This task is not complete until at least two consecutive values beyond `67`
pass the enumeration (for example `N = 68` and `N = 69`, or `N = 69` and
`N = 70`).  If a correction fixes one value but breaks another, continue
debugging rather than stopping.

## Constraints

- Do not modify `order67_lean/`.
- Do not edit generated price tables.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile `GeneralAllowance.lean`.
- Run restricted enumerations for at least two values beyond `67`.
- Update `GeneralN_Checkpoint.md`.
