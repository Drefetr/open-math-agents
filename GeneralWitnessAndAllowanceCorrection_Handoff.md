# Hand-off: Bind witness accounting, unify late bounds, and correct allowance

## Starting point

The general layer now contains:

- `GeneralNoObstruction.lean`: `NoObstruction n` derived from the three
  structured hypotheses.
- `GeneralLower.lean`: structured `Lower n` with generalized `through32` and
  `lower33`.
- `GeneralContactEstimates.lean`: corrected cap-based incidence identities.
- `GeneralAllowance.lean`: parametric allowance bound, but still using old
  constants (`n/5`, `n/4`, fixed ten-step limit, cap-13 table).

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Address three identified inconsistencies:

1. Bind `ContactSources.active` to `GeneralLower.active G`.
2. Unify the late floor and upper bound via an individual witness floor
   `2C + 2`.
3. Derive allowance parameters from the safe-set cap `C` and the actual
   live-deletion walk.

## Work item 1: Bind accounting to the witness union

- Inspect `GeneralLower.ContactSources` and `GeneralLower.active`.
- Require `ContactSources.active` to agree with `GeneralLower.active G`.
- Update `contact_inputs` and all consumers to use the same support.
- Update `N = 67` specializations.

## Work item 2: Unify late floor and upper bound

- Prove an individual witness floor of `2C + 2`.
- Derive `highCount ≤ n - 2C - 2` directly from the support bound.
- This should imply the desired `h(n) + 6` upper endpoint and recover `28`
  at order `67`.
- Remove the separate `LateUpper` assumption if possible.

## Work item 3: Correct allowance parameters

- Replace `n/5`, `n/4`, fixed ten-step limit, and cap-13 table with
  quantities derived from `C` and the actual live-deletion walk.
- Update `GeneralAllowance.lean` and all enumerations.
- Re-run verification.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and
  `Quot.sound`.

## Verification

- Compile all affected general modules.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
