# Hand-off: Derive `NoObstruction n` from the other inputs

## Starting point

The general layer now contains:

- `GeneralN.lean`: `general` theorem with structured `Inputs n` and no
  `sorry`.
- `GeneralLower.lean`, `GeneralLocal.lean`, `GeneralLocal28.lean`: structured
  hypotheses.
- `GeneralContactEstimates.lean`: corrected cap-based incidence identities.
- `GeneralColourability.lean`: colourability, cap equivalence, and exclusion
  interfaces.
- `GeneralIntegration.lean`: integration bridges.

The order-67 proof in `order67_lean/` remains untouched. `Inputs n` still
carries `exclusion : NoObstruction n` as an explicit hypothesis.

## Objective

Derive `NoObstruction n` from the other three input groups (`Local`,
`Lower`, `Local28`) and the corrected incidence layer, rather than taking it
as a hypothesis.

## Required work

1. Inspect the order-67 sources:
   - `order67_lean/master/Core.lean`
   - `order67_lean/master/Reduced.lean`
   - `order67_lean/master/Endpoint.lean`
   - `order67_lean/master/Threshold.lean`

2. Formalize a parametric version of:
   - `coreReduced` / `noObstruction`;
   - the exclusion of a capped noncolourable host;
   - the connection to the deletion recurrence, allowance bound, and contact
     estimates.

3. Derive `NoObstruction n` from:
   - `GeneralLocal.Local n`
   - `GeneralLower.Lower n`
   - `GeneralLocal28.Local28 n`
   - the corrected contact incidence layer.

4. Update `Inputs n` to remove the explicit `exclusion` field once it is
   derived, or keep it as a derived field.

5. Update `GeneralN.lean`, `GeneralIntegration.lean`,
   `GeneralHypothesisEquivalence67.lean`, and smoke tests.

6. Keep the `N = 67` specialization exact.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and
  `Quot.sound`.

## Verification

- Compile all affected modules.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
