# Hand-off: Correct the allowance comparison floor

## Counterexample found

At `C = 13`, `N = 67`, `k = 10`, the new comparison floor at `m = 56` gives
`5(56 + 10) = 330` edges.

The circulant on `Z/56Z` with differences `±{1,3,5,12,18} ∪ {28}` is
triangle-free, has exactly `308` edges, and independence number exactly `13`.
No independent 14-set exists. Therefore the proposed floor is not a universal
graph bound.

This is **not** a counterexample to Erdős 151. It refutes the particular
comparison-floor import.

## Objective

Replace or restrict the comparison floor so that it is either:
- a genuine comparison floor for the actual deletion remainder, or
- an additional restriction on the deletion remainder is made explicit.

## Required work

1. Inspect the order-67 comparison-floor identities:
   - `order67_lean/master/ComparisonFloors.lean`
   - `order67_lean/master/Lower.lean`
   - `order67_lean/master/Allowance.lean`

2. Determine the missing restriction on the deletion remainder that makes the
   floor valid.

3. Update the allowance parametrisation accordingly.

4. Re-run the finite enumerations and verification.

5. Update `GeneralN_Checkpoint.md`.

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
