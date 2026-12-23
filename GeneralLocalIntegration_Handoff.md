# Hand-off: Integrate a structured `GeneralLocal.Local`

## Starting point

The general layer now contains:

- `GeneralLower.lean`: structured `Lower n` with generalized `through32` and
  `lower33`, integrated into `Inputs n`.
- `GeneralN.lean`: `general` theorem with no `sorry`.
- `GeneralIntegration.lean`: no `sorry`.

The order-67 proof in `order67_lean/` remains untouched. The `Local`
hypothesis is still an abstract `Prop` in `Inputs n`.

## Objective

Replace the abstract `«local» : Prop` field with a structured parametric
`GeneralLocal.Local n`, mirroring the `Lower` integration.

## Required work

1. Inspect `order67_lean/master/Local.lean` and related local-density modules.

2. Create `GeneralLocal.lean` with:
   - parametric `Local n` structure;
   - generalized local-density/comparison obligations;
   - exact `n = 67` specialization to `Master.Local`.

3. Update `GeneralN.lean`:
   - change `«local» : Prop` to `«local» : GeneralLocal.Local n`;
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
