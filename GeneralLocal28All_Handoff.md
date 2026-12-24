# Hand-off: Parameterise all remaining `Local28` obligations

## Starting point

The general layer now contains:

- `GeneralLocal.lean`: fully parameterised `Local` hypothesis with density,
  strictness, parity, price, spanning/deletion, live-deletion, crossing/cut,
  ring/shading/orientation, and packaged-result families.
- `GeneralLocal28.lean`: structured `Local28 n` with late-region obligations
  `LateLedger`, `LateCensus`, `LatePairs`, plus `LateFloor` and `LateUpper`.
- `GeneralN.lean`: `general` theorem with no `sorry`.

The order-67 proof in `order67_lean/` remains untouched. `Local28` is still a
parameter.

## Objective

Parameterise **all** remaining `Local28` obligations in a single pass, rather
than one small sub-task at a time.

## Required work

1. Inspect the order-67 late-region sources:
   - `order67_lean/master/LateLedger.lean`
   - `order67_lean/master/LateLedger*.lean` (if present)
   - `order67_lean/master/Late*.lean`
   - `order67_lean/master/Core.lean` (for late-region consumption)
   - `order67_lean/master/Reduced.lean`

2. Identify every theorem/lemma/structure in the `Local28` interface that is
   still an abstract obligation rather than a parametric proof.

3. For each such obligation, define a parametric version in
   `GeneralLocal28.lean`, using:
   - the already-parametric `Local` and `Lower` machinery;
   - the corrected cap-based incidence identities;
   - the unified late floor `2C + 2`.

4. Group the obligations by role, for example:
   - late ledger score tests;
   - late census completeness;
   - late pair projections;
   - large pivot placements;
   - late floor/upper transfers;
   - any remaining score/width bounds.

5. Add exact `N = 67` specializations for every new parametric theorem.

6. Update `GeneralImportSmoke.lean` with smoke tests covering the new
   declarations.

7. Update `GeneralN_Checkpoint.md`.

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
