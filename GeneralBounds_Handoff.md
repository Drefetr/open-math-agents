# Hand-off: Prove the parametric allowance bound and contact estimates

## Starting point

The general layer now contains:

- `GeneralN.lean`: conditional theorem skeleton.
- `GeneralRecurrence.lean`: deletion recurrence and proved `eventual_colourable_remainder`.
- `GeneralAllowance.lean`: generalized allowance recurrence with proved
  `allowance0_mono`, `allowance_pair`, `allowance_mono`, and `allowance_step`.
  The remaining target is `allowance_bound`.
- `GeneralContactEstimates.lean`: provisional `N`-dependent coefficients and
  targets `width_contact_inequality`, `contact_inequality`.
- `GeneralIntegration.lean`: integration skeleton consuming the above bridges.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Replace the remaining `sorry` / trivial targets in the parametric bound layer
with actual proof targets or proofs:

1. `GeneralAllowance.allowance_bound`
2. `GeneralContactEstimates.width_contact_inequality`
3. `GeneralContactEstimates.contact_inequality`

The goal is not to discharge the full finite enumeration, but to establish
parametric inequalities that can later be instantiated for each `n`.

## Work item 1: allowance bound

Current target:

```lean
theorem allowance_bound (N : ℕ) (hn : 14 ≤ N) (k : ℕ) (g : ℤ)
    (hk : k ≤ 10) (lo : 0 ≤ g) (hi : g ≤ 215) : True
```

Required changes:

- Replace `True` with a meaningful inequality mirroring `Allowance.allowance_bound`.
- The original inequality is:

```lean
7 * (1336 - 4 * val strong13 (67-(n+1)) - 36*(n+1) + 2*allowance n g)
  ≤ 3*(27+n) + 16*(18+8*n) + 7*g - (if n ≤ 9 then 107 else 57)
```

- In the general version, replace:
  - `67` by `N`;
  - `27+n` by the appropriate active-order expression;
  - `18+8*n` by the appropriate deletion-depth expression;
  - `1336`, `36`, `16`, `107`, `57` by functions of `N`;
  - `val strong13 (67-(n+1))` by a parametric comparison-floor function or an
    explicit hypothesis.
- Keep the checked ranges as parameters or hypotheses:
  - deletion depth `k ≤ K(N)`;
  - `0 ≤ g ≤ G(N)`.
- If the full inequality cannot yet be proved, state it as a theorem target with
  `sorry` and document the intended parametric form.

## Work item 2: width-contact inequality

Current target:

```lean
theorem width_contact_inequality (N : ℕ) (hn : 67 ≤ N) (W D e X : ℤ) :
    W + 2 * D ≤ widthBase N + e + 2 * X
```

Required changes:

- Derive or state the `N`-dependent version of the width/contact inequality.
- The original is `W + 2D ≤ 1206 + e + 2X`.
- Replace `1206` by a function of `N` derived from incidence identities.
- If the derivation is not yet available, keep the theorem as a target and
  document the intended formula and dependencies.

## Work item 3: contact inequality

Current target:

```lean
theorem contact_inequality (N : ℕ) (hn : 67 ≤ N) (X D : ℤ) :
    contactCoeffX N * X + contactCoeffD N * D ≤ contactRhs N
```

Required changes:

- Derive or state the `N`-dependent version of `26X + 17D ≤ 2856`.
- Replace the provisional linear scaling if a better incidence-based formula is
  available.
- Keep the coefficients positive (already proved by `coefficients_pos`).

## Constraints

- Do not modify `order67_lean/`.
- Do not edit generated price tables.
- Keep proofs conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile `GeneralAllowance.lean` and `GeneralContactEstimates.lean`.
- Update `GeneralN_Checkpoint.md` with the new status.
- Record any remaining hypotheses and provisional constants.

## Non-goals

- Discharging `Local`, `Lower`, or `Local28`.
- Proving the full finite enumeration.
- Replacing the order-67 circulant witness.
- Claiming an unconditional theorem.
