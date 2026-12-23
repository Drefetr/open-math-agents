# Hand-off: Promote allowance_bound to a parametric proof

## Starting point

The general allowance layer now has:

- `GeneralAllowance.lean`: recurrence, incidence-derived constants, and a
  monotone tail formula for `comparisonFloor`.
- Verified finite enumerations for `N = 67` through `N = 75`, plus an
  exploratory scan through `N = 300`.
- `allowance_bound` still has a `sorry`.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge `allowance_bound` as a parametric theorem, at least for the range
where the tail formula and incidence identities are valid.

## Required work

1. Derive a closed-form expression for the tail growth rate of
   `comparisonFloor`.

2. Replace the table-plus-tail definition with a single closed-form formula
   (or prove equivalence between them).

3. Prove `allowance_bound` parametrically using the closed-form formula and
   the recurrence identities, rather than finite enumeration.

4. Keep the `N = 67` specialization exact.

5. Update `GeneralN_Checkpoint.md`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile `GeneralAllowance.lean`.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
