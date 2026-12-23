# Hand-off: Integrate `GeneralLower.Lower` into the general theorem

## Starting point

The general layer now contains:

- `GeneralLower.lean`: parametric `Lower` structure with generalized
  `through32` and `lower33`.
- `GeneralN.lean`: conditional theorem with `Inputs n.lower : Prop`.
- `GeneralIntegration.lean`: integration skeleton.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Replace the abstract `lower : Prop` field in `Inputs n` with the structured
`GeneralLower.Lower n` hypothesis, and update all consumers.

## Required work

1. Update `GeneralN.lean`:
   - change `lower : Prop` to `lower : GeneralLower.Lower n`;
   - update `general` to consume the structured hypothesis.

2. Update `GeneralLower.lean` if needed to expose the required interface.

3. Update `GeneralIntegration.lean`:
   - update bridges to accept `GeneralLower.Lower n`;
   - remove any now-redundant abstract lower hypothesis.

4. Update `GeneralHypothesisEquivalence67.lean`:
   - translate between `GeneralLower.Lower 67` and `Master.Lower`.

5. Update `GeneralImportSmoke.lean` and `GeneralN_Checkpoint.md`.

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
