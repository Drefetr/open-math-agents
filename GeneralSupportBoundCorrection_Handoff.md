# Hand-off: Correct the high-degree threshold and support bound

## Obstruction found

The current general layer uses a fixed high-degree threshold of 6 and a
support bound `supportSize + graphHighCount ≤ n`. A construction based on an
edge-minimal K₄-free Folkman graph attached to copies of the order-67
circulant witness shows that this intermediate lemma is false for large `n`:
every vertex can be high while the original noncolourable witness persists.

This is **not** a counterexample to Erdős 151. It refutes the particular
intermediate parametrisation.

## Suggested correction

Parameterise the high-degree threshold by the actual safe-set cap, e.g.

```lean
highDegreeThreshold n := Erdos151.H n - 8
```

and replace the fixed support bound with one derived from that threshold and
the actual safe-set cap.

## Required work

1. Inspect `GeneralLower.lean` and `GeneralN.lean` for all uses of:
   - fixed high-degree `6`;
   - `supportSize + graphHighCount ≤ n`;
   - `baseOrder`, `activeBase`, and related bounds.

2. Replace the fixed threshold with `Erdos151.H n - 8` (or another
   incidence-derived function) throughout the general layer.

3. Derive the corrected support bound from the new threshold.

4. Update `h n`, `highCountThreshold`, and any high-count exclusion fields.

5. Preserve the `N = 67` specialization:
   - `Erdos151.H 67 = 14`, so the threshold becomes `6`, matching the
     order-67 proof.

6. Re-run the clean verification pass.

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
