# Hand-off: Generalise the remaining theorem obligations

## Starting point

The general layer now contains:

- `GeneralN.lean`: `general` theorem with no `sorry`, conditional on
  `GeneralLocal.Local n`, `GeneralLower.Lower n`, and
  `GeneralLocal28.Local28 n`.
- `GeneralLower.lean`: parametric `Lower` with generalized `through32`,
  `lower33`, `witnessDegree`, and cap-derived allowance.
- `GeneralLocal.lean`: parametric `Local` with density, strictness, parity,
  price, spanning/deletion, live-deletion, crossing/cut, ring/shading,
  orientation, and packaged-result families.
- `GeneralLocal28.lean`: parametric late-region score tests, census
  compatibility, pair projections, large pivot placements, floor/upper
  transfers.
- `GeneralContactEstimates.lean`, `GeneralAllowance.lean`,
  `GeneralColourability.lean`: no `sorry`.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge the remaining open obligations in `Local`, `Lower`, and `Local28`
so that the general theorem becomes unconditional (or at least has fewer
open hypotheses).

## Required work

1. Inspect the order-67 sources for each remaining obligation:
   - `order67_lean/master/Local.lean`
   - `order67_lean/master/Lower.lean`
   - `order67_lean/master/Local28`-related modules
   - `order67_lean/lowerdensity/*`

2. Identify any theorem/lemma in the three hypotheses that is still an
   abstract parameter rather than a parametric proof.

3. For each, define a parametric version in the corresponding general module,
   using the already-parametric machinery.

4. Add exact `N = 67` specializations.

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
