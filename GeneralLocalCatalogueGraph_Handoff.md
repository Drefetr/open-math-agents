# Hand-off: Prove the graph-level `PathRankCatalogue` and `RoomCatalogue`

## Starting point

The general layer now contains:

- `GeneralLocal.lean`: `Local n` reduced to two explicit certificate
  interfaces:
  - `PathRankCatalogue n`
  - `RoomCatalogue n`
- Parametric theorems `pathRank` and `roomFloor`, plus exact
  `N = 67` specializations.
- `GeneralN.lean`: `general` theorem with no `sorry`.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge the two remaining finite-catalogue certificates at the graph level,
so they are not merely conditional inputs.

## Required work

1. Inspect the order-67 sources:
   - `order67_lean/master/PathRank.lean`
   - `order67_lean/master/Room.lean`
   - related local-density and path-rank modules.

2. Derive parametric versions of:
   - `PathRankCatalogue n`
   - `RoomCatalogue n`

3. Construct these certificates from an ambient graph and its contact data.

4. Remove them as explicit inputs once proved, or keep them as derived
   certificates.

5. Update `GeneralLocal.lean`, `GeneralImportSmoke.lean`, and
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
