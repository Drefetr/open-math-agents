# Hand-off: Discharge the parametric path-rank inequality and room floor

## Starting point

The general layer now contains:

- `GeneralLocal.lean`: graph-indexed `PathRankContact` and `RoomContact`,
  with degree/order contact portions discharged from graph invariants.
- Exact `N = 67` constructions from `Master.Local`.
- `GeneralN.lean`: `general` theorem with no `sorry`.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge the residual parametric path-rank inequality and room floor for
arbitrary `n`.

## Required work

1. Inspect the order-67 sources:
   - `order67_lean/master/PathRank.lean`
   - `order67_lean/master/Room.lean`
   - related path-rank and room modules.

2. Derive parametric versions of:
   - the path-rank inequality;
   - the room floor.

3. Construct them from an ambient graph and its contact data.

4. Remove them as explicit residual obligations once proved.

5. Keep the `N = 67` specialization exact.

6. Update `GeneralLocal.lean`, `GeneralImportSmoke.lean`, and
   `GeneralN_Checkpoint.md`.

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
