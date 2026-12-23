# Hand-off: Integrate a structured `GeneralLocal28.Local28`

## Starting point

The general layer now contains:

- `GeneralLower.lean`: structured `Lower n`, integrated into `Inputs n`.
- `GeneralLocal.lean`: structured `Local n`, integrated into `Inputs n`.
- `GeneralN.lean`: `general` theorem with no `sorry`.
- `GeneralIntegration.lean`: no `sorry`.

The order-67 proof in `order67_lean/` remains untouched. The `Local28`
hypothesis is still an abstract `Prop` field in `Inputs n`.

## Objective

Replace the abstract `local28 : «local» → Prop` field with a structured
parametric `GeneralLocal28.Local28 n`, mirroring the `Lower` and `Local`
integrations.

## Required work

1. Inspect `order67_lean/master/Local28`-related modules and late-region
   score tests.

2. Create `GeneralLocal28.lean` with:
   - parametric `Local28 n` structure;
   - generalized late-region obligations;
   - exact `n = 67` specialization to `Master.Local28`.

3. Update `GeneralN.lean`:
   - change `local28` to `GeneralLocal28.Local28 n`;
   - update `general`.

4. Update `GeneralIntegration.lean` and `GeneralHypothesisEquivalence67.lean`.

5. Update smoke tests and checkpoint.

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
