# Hand-off: Parameterise the remaining `Local` sub-obligations

## Starting point

The general layer now contains:

- `GeneralLower.lean`: cap-derived allowance, witness accounting, unified
  late bounds, and discharged `witnessDegree`.
- `GeneralLocal.lean`: parametric `exc_le`, `pathFloor`, `densityFloors`,
  `individual14`, `atLeast18`, `order_J`, `individual18`, `LargeTests`,
  `weakPrice`, `individual`, `strict`, `proper_gain`, plus integration helpers.
- `GeneralN.lean`: `general` theorem with no `sorry`.

The order-67 proof in `order67_lean/` remains untouched. `Local` is still a
parameter.

## Objective

Parameterise the remaining `Local` sub-obligations, grouped by role, rather
than one at a time.

## Required work

Parameterise the following families (at minimum):

1. **Spanning and deletion transfer**
   - `span`, `span24`, `delete24`, `skipDirect`, `skipMiddle`
   - `deleteActive`, `deleteLive`

2. **Live-deletion machinery**
   - `liveTransfer`, `liveGain`, `liveWeak`, `liveSpan`, `liveOrder`,
     `liveInside`, `liveAlternatives`

3. **Crossing and cut bounds**
   - `crossingCharge`, `crossingGain`, `cutEight`

4. **Ring, shading, and orientation**
   - `ring`, `ring_count`, `orientation`
   - `Shade.*`, `Arrows.*`, `Feeds.*`

5. **Main packaged results**
   - `original`, `Tables.original`, `Tables.localTests`, `Tables.tests`,
     `Tables.density`, `Tables.live`

For each:
- define a parametric version in `GeneralLocal.lean`;
- use the already-parametric density/price lemmas where possible;
- add exact `N = 67` specializations;
- update smoke tests and checkpoint.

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
