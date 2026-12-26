# Checkpoint: n-parametric general layer

> **Witness support.** [The order-93 link proof](#support-floor-24-from-host-order-93-after-530ea27b3c)
> gives a floor of 24 at literal cap 15 for n ≥ 93.
>
> **Cap 15.** For every K₄-free graph on n ≥ 94 vertices,
> τ(G) ≤ n − min(16,H(n)). From n ≥ 99 a safe 16-set always exists.
> See the [order-94 proof](Cap14Research/Cap94.md) and the
> [checkpoint after d31d70ef05](#order-94-after-d31d70ef05).
> The [order-101 shortcut](GeneralCap15Shortcut.lean) uses just the
> previous cap-14 results and a new width count. See the
> [proof notes](Cap14Research/Cap15.md) and the
> [cap-15 checkpoint](#literal-cap-15-after-d63fba2af6).
> The unrestricted Erdős 151 problem remains open here.
>
> **Latest cap-14 result.** For n≥85 and K₄-free hosts, the unconditional
> safe-set bound is now min(15,H n). The full bound follows when H n≤15.
> See the [proof and reproduction guide](Cap14Research/README.md) and the
> [checkpoint after c20e0954a4](#direct-cap-14-proof-after-c20e0954a4)
> for the scalar estimate, independent witness floors and axiom audits.
> Earlier entries record intermediate hypotheses.

## Completed in this pass

- `GeneralAllowance.lean`
  - Generalizes the `Allowance` recurrence with corrected `N`-dependent constants
    derived from the deletion incidence identities:
    `activeBase N = 2 * (N / 5) + 1`,
    `denominatorOffset N = activeBase N + 1`,
    `baseAllowance N = 5` (fixed low-degree threshold),
    `slackIncrement N = baseAllowance N + 8` (debt coefficient plus witness-eight),
    `maxDeletionDepth N = slackIncrement N - 3`,
    `maxDebt N = baseAllowance N * (N - activeBase N + 3)`,
    `massConstant N = 4 * (baseAllowance N * N - 1)`,
    `payPerDeletion N = 2 * (N / 4 + 2)`,
    `widthScale N = N / 4`,
    `cutoffHigh N = 4 * activeBase N - 1`,
    `cutoffLow N = 2 * activeBase N + 3`,
    `deletionDepthBase N = N / 4 + 2`, and the corrected comparison floor
    `comparisonFloor N m`: the table entry when `m ≤ 67`, the `eraseStep`
    tail `strong13Tail (m - 67)` when `67 < m < N`, and `0` otherwise.
  - Proves base-case monotonicity `allowance0_mono`.
  - Proves `allowance_pair`, `allowance_mono`, and `allowance_step`.
  - Proves the parametric bound `allowance_bound` for all `N ≥ 67`
    (mirroring `Allowance.allowance_bound`): finite checked base for
    `N = 67, …, 75` and an analytic proof for `N ≥ 76` using the closed-form
    floor tail and the allowance induction bound `allowance_upper`.
  - Proves `allowance_constants_at_67`, the reduction
    `allowance_bound_reduces`, and the `N = 67` corollary
    `allowance_bound_at_67` by finite enumeration.
  - Proves the restricted enumerations `allowance_bound_at_68` through
    `allowance_bound_at_75`, with the `eraseStep` comparison-floor tail.
    The verified range is `N = 67, 68, …, 75`; the general proof extends it
    past `76` parametrically.

- `GeneralContactEstimates.lean`
  - Derives `N`-dependent contact constants:
    `widthBase N = 18 * N`, `degreeCap N = N / 4 - 3`,
    `contactCoeffX N = 2 * (N / 5)`,
    `contactCoeffD N = N / 4 + 1`, and
    `contactRhs N = (N + 1) * (N - 2 * (N / 4) + 7)`.
    These specialize to `1206`, `13`, `26`, `17`, and `2856` at `N = 67`.
  - The former unconditional `width_contact_inequality` and
    `contact_inequality` targets were not theorems: both are refuted by
    explicit integer counterexamples at `N = 67`
    (`width_contact_inequality_unconditional_false`,
    `contact_inequality_unconditional_false`).  They have been corrected to
    conditional parametric interfaces:
    - `WidthIncidence` records the incidence mass identity and the nonactive
      pure-excess bound; `width_contact_inequality` derives
      `W + 2*D ≤ 18*N + e + 2*X` from them for every `N ≥ 67`.
    - `ContactPriceCertificate` records the vertex-indexed nonnegative
      decomposition of `X` and `D` together with local dual price bounds
      summing to `contactRhs N`; `contact_inequality` aggregates the local
      bounds.  Discharging this certificate from a general graph/contact
      incidence theory remains the open contact obligation.
  - Proves basic positivity `coefficients_pos`, the exact `N = 67`
    specializations and reductions (`constants_at_67`,
    `contact_inequality_reduces`, `width_contact_inequality_reduces`,
    `contact_inequality_at_67`, `width_contact_inequality_at_67`), and
    `contactCoeffD_eq_degreeCap_add_four` for `N ≥ 67`.
  - Proves parametric tail/arithmetic facts: coefficient monotonicity
    (`contactCoeffX_mono`, `contactCoeffD_mono`), residue-class increments
    (`contactCoeffX_add_five`, `contactCoeffD_add_four`), two-sided linear
    coefficient bounds, monotonicity of `contactRhs` on each residue class
    modulo `4` (`contactRhs_add_four_le`), quadratic bounds
    (`contactRhs_ge_quadratic`, `contactRhs_le_quadratic`), the analytic
    linear tail bound `41*(N+1) ≤ contactRhs N` for `N ≥ 68`, and the global
    lower bound `2829 ≤ contactRhs N` for `N ≥ 67`.
  - Records the finite-base values for `N = 67, …, 75`
    (`contactRhs_finite_base`, `contactCoefficients_finite_base`).

- `GeneralN.lean`
  - `Erdos151.General.h n` is now the refined, incidence-derived threshold
    `n - 2 * (n / 4 + 1)` (equivalently `n` minus two contact neighbourhoods
    of size `contactCoeffD n = n / 4 + 1`).  For `n = 67` this gives
    `33`, the lower end of the excluded high range `33, …, 39`; see the
    proved lemma `h_at_67`.
  - `Inputs n` now has a `highCount` field recording the hypothesis that a
    capped, noncolourable, completed `K₄`-free obstruction has at least `h n`
    highs.
  - `«local»` is used for the reserved field name `local`.
  - The conditional theorem `general` remains `sorry`.

- `GeneralRecurrence.lean`
  - Defines `State`, `baseOrder`, `highCountThreshold`, deletion step sizes,
    `ColourableRemainder`, `potential`, and `DeletionStep`.
  - Proves `eventual_colourable_remainder`: a deletion process whose active
    order decreases by at least one each step reaches a colourable remainder
    within `s₀.t + 1` steps.
  - `SmallOrderBase` records the base-case assumption.

- `GeneralIntegration.lean`
  - Assembles the general pieces into `general_of_upper`.
  - Provides bridges for colourable safe sets, exclusion, recurrence, allowance,
    and contact estimates.  The width-contact and contact bridges now take
    `WidthIncidence` and `ContactPriceCertificate` witnesses respectively,
    matching the corrected conditional theorems in `GeneralContactEstimates`.
  - Keeps all open obligations explicit (`sorry` / `Inputs n`).

## Allowance constant debug pass

### Extracted counterexamples (before correction)

- `N = 69, k = 0, g = 0`:
  - `comparisonFloor 69 (69 - 1) = comparisonFloor 69 68` evaluated to `0`
    because `68` was outside the 68-entry `strong13Table` (`List.getD`).
  - `allowance 69 0 0 = 5`.
  - `lhs = 7 * (1376 - 0 - 38 + 2 * 5) = 9436`.
  - `rhs = 3 * 27 + 17 * 19 + 0 - 107 = 297`.
  - The failing side is the left side (`lhs > rhs`, gap `9139`).
  - Total failing pairs: `226` out of `2486`.
- `N = 70, k = 0, g = 0`:
  - `comparisonFloor 70 69 = 0` for the same reason.
  - `allowance 70 0 0 = 5`.
  - `lhs = 7 * (1396 - 0 - 38 + 2 * 5) = 9576`.
  - `rhs = 3 * 29 + 17 * 19 + 0 - 115 = 295`.
  - The failing side is again the left side (`lhs > rhs`, gap `9281`).
  - Total failing pairs: `442` out of `2431`.

### Constant-by-constant comparison with `order67_lean/master`

- `activeBase = 2 * (N / 5) + 1`, `denominatorOffset = activeBase + 1`,
  `baseAllowance = 5`, `slackIncrement = baseAllowance + 8 = 13`,
  `maxDeletionDepth = slackIncrement - 3 = 10`: matched the order-67
  `Allowance.lean`/`Budget.lean` values (`27`, `28`, `5`, `13`, `10`).
- `massConstant = 4 * (baseAllowance * N - 1)`: matched `1336` at `N = 67`.
- `payPerDeletion`, `widthScale`, `deletionDepthBase`, `cutoffHigh`,
  `cutoffLow`: matched `36`, `16`, `18`, `107`, `57` at `N = 67`.
- `maxDebt = baseAllowance * (N - activeBase + 3)`: matched `debt_upper`
  (`5 * supportSize`) and the order-67 support bound `43` (`215` at `N = 67`).
  Writing it with `GeneralRecurrence.baseOrder N = N / 5` gives
  `N - 2 * baseOrder N + 2`, algebraically identical to
  `N - activeBase N + 3`.  Alternative base-order variants were tested and
  do not affect the failures because the failing minimum is at `g = 0`,
  which lies in every debt range; no `maxDebt` change was needed.
- `comparisonFloor`: the bug was ignoring `N` and performing an unclamped
  lookup in the order-67 table.  Corrected to use `N` as the host-order
  guard and, in the first pass, to extend remaining orders above `67` by
  the fixed verified entry `338`; the subsequent tail pass replaces the
  fixed value by the monotone `eraseStep` continuation described below.
  For `m ≤ 67` it is definitionally the same table lookup, preserving
  `N = 67` and `N = 68`.

### Correction order and re-run results

1. Only `comparisonFloor` was changed.  Re-running the restricted
   enumerations:
   - `N = 67`: passes (unchanged, `0` failures);
   - `N = 68`: passes (unchanged, `0` failures);
   - `N = 69`: passes (`0` failures, was `226`);
   - `N = 70`: passes (`0` failures, was `442`);
   - `N = 71`: passes (`0` failures, was `678`);
   - `N = 72`: first failure with the fixed value `338` at `k = 0, g = 0`,
     `comparisonFloor 72 71 = 338`, gap `46` (`7` failing pairs, all
     `k = 0, g = 0..6`).
2. No other constant was changed simultaneously.  `maxDebt` was checked
   separately as above and kept in its equivalent base-order form.

### Tail derivation (`GeneralAllowanceTail_Handoff`)

- Inspected `order67_lean/comparisonfloors/Erase.lean`: the governing
  identity is `eraseStep`, namely if `Floor 13 (n-1) c` then
  `Floor 13 n b` whenever `(n-2)*(b-1) < n*c`.  The sharpest integer
  continuation from order `n-1` with floor `c` is therefore
  `b = ceil(n*c/(n-2)) = (n*c + (n-2) - 1) / (n-2)`.
- Starting from `strong13Table[67] = 338`, this gives the tail at remaining
  order `m = 67 + t` by
  `strong13Tail 0 = 338` and
  `strong13Tail (t+1) = ceil((68+t)*strong13Tail t / (66+t))`.
  The telescoping factor is `n*(n-1)/(67*66)`, so the tail grows
  quadratically in `m`; the first increments are
  `11, 11, 11, 11, 11, 12, 12, 12, 12, …`.
- Tail values: `m = 67..75` give
  `338, 349, 360, 371, 382, 393, 405, 417, 429`.
- The exact `eraseStep` tail is kept as `strong13Tail`; its closed-form
  growth-rate lower bound is proved as
  `strong13Tail_ge_closed : 338 + 11 * t ≤ strong13Tail t`.
- `comparisonFloor N m` now uses the exact table for `m ≤ 67` and the
  closed-form linear tail `338 + 11 * (m - 67)` for `67 < m < N`; the
  host-order guard `m < N` keeps the `N`-dependence.
  `comparisonFloor_le_tail` proves this closed form is no larger than the
  exact `strong13Tail (m - 67)`, so it remains a valid comparison floor.
- Re-ran restricted enumerations for `N = 67, 68, 69, 70, 71, 72, 73,
  74, 75`: all pass (`0` failures).  The former `N = 72, k = 0, g = 0`
  failure is gone.  No new failure appeared through `N = 75` (an
  exploratory integer scan through `N = 300` also found none).

### Parametric proof pass

- Closed-form tail growth: the exact tail has the telescoping growth
  `338 * m*(m-1)/(67*66)` up to ceiling rounding, and the linear lower
  bound `338 + 11*(m - 67)` is proved by induction
  (`strong13Tail_ge_closed`).  This linear bound is what the parametric
  proof consumes; the exact table is retained for `m ≤ 67` so `N = 67`
  remains exact.
- Allowance recurrence bound:
  `allowance_upper` proves
  `allowance N k g ≤ 5 + 19*k + g / 2` for `N ≥ 67`, `k ≤ 10`, and
  `0 ≤ g ≤ maxDebt N + 13*(10-k)`.  The induction uses
  `maxDebt_add_117_lt : maxDebt N + 117 < 13*(activeBase N + 1)`, which
  keeps the quotient slack at most `12` at each deletion step.
- Parametric floor bound: `comparisonFloor_ge_linear` proves
  `11*m - 408 ≤ comparisonFloor N m` for `64 ≤ m < N` (checking the four
  table entries `64..67` and using the closed-form tail above `67`).
- Analytic bound: `allowance_bound_ge_76` proves `allowance_bound` for
  all `N ≥ 76` by combining the floor lower bound, the allowance upper
  bound, and the arithmetic bounds on `N / 4` and `N / 5`.
- `allowance_bound` now has no `sorry`: it splits `N ≤ 75` into the
  checked finite base `N = 67, …, 75` and `N ≥ 76` into
  `allowance_bound_ge_76`.  Its hypothesis is stated for the valid range
  `67 ≤ N` (previously the provisional `14 ≤ N`, which fails below 67).

### Verification

- `GeneralAllowance.lean` compiles with Lean 4.33.1 with no `sorry`
  warnings.
- `allowance_bound` is proved for all `N ≥ 67`.
- Proved kernel enumerations: `allowance_bound_at_67` through
  `allowance_bound_at_75` (`67, 68, 69, 70, 71, 72, 73, 74, 75`).
- Parametric lemmas: `allowance_upper`, `maxDebt_add_117_lt`,
  `strong13Tail_ge_closed`, `comparisonFloor_ge_linear`,
  `comparisonFloor_le_tail`, `allowance_bound_ge_76`.
- Comparison-floor lemmas: `strong13Tail_step_le`, `strong13Tail_mono`,
  `strong13Tail_erase_step`, `strong13Tail_values`,
  `comparisonFloor_of_le_67`, `comparisonFloor_of_gt_67`,
  `comparisonFloor_at_67_and_68`.
- Axiom reports for `allowance_bound`, `allowance_bound_ge_76`, and
  `allowance_upper` use only `propext`, `Classical.choice`, `Quot.sound`;
  enumeration
  theorems use only `propext` and `Quot.sound`.
- `order67_lean/` was not modified.

## Contact witness pass

### Vertex-indexed width witness (`WidthVertexData`)

- Added `WidthVertexData N W D e X`: a vertex-indexed incidence datum with
  `active`, `degree`, `widthTerm`, nonnegative `slack`, and `pureExcess`.
  The local bounds are:
  - `widthTerm v ≤ (if active v then 18 else 2 * degree v) + slack v`;
  - for inactive `v`, `degree v ≤ 9 + pureExcess v`.
- Derived the `N`-dependent incidence quantities
  `activeCount N active = |active|` and
  `inactiveDegreeSum N active degree = ∑_{inactive v} degree v`.
- Proved:
  - `activeCount_le : activeCount N active ≤ N`;
  - `inactiveDegreeSum_le_of_data :
      inactiveDegreeSum ≤ 9 * (N - activeCount) + X`;
  - `widthVertex_mass_identity :
      W + 2 * D ≤ 18 * activeCount + 2 * inactiveDegreeSum + e`.
- Packaged these as `WidthVertexData.toWidthIncidence :
    WidthIncidence N W D e X`, hence discharged the width witness
  parametrically from vertex-level incidence data:
  `width_contact_inequality_of_vertices`.
- The exact `N = 67` specialisation is
  `width_contact_inequality_of_vertices_at_67 :
    W + 2 * D ≤ 1206 + e + 2 * X`, and
  `widthVertex_constants_at_67` records `9 * 67 = 603` and `18 * 67 = 1206`.

### Scalar contact-price witness (`ContactScalarFeasible`)

- Added the `N`-dependent local capacities and canonical dual price:
  - `maxExcessPerVertex N = max 0 (degreeCap N - 9)`;
  - `maxDebtPerVertex N = 5`;
  - `excessCapacity N = N * maxExcessPerVertex N`;
  - `debtCapacity N = N * maxDebtPerVertex N`;
  - `contactLocalPrice N excess debt =
      contactCoeffX N * excess + contactCoeffD N * debt`.
- Added `ContactScalarFeasible N X D`, consisting of `0 ≤ X`, `0 ≤ D`,
  `X ≤ excessCapacity N`, `D ≤ debtCapacity N`, and
  `contactLocalPrice N X D ≤ contactRhs N`.
- Proved the vertex-indexed nonnegative decomposition from scalar feasibility
  by a quotient/remainder splitting (`exists_bounded_decomposition`,
  `exists_bounded_int_decomposition`), producing
  `contactPriceCertificate_of_scalar` and the equivalence
  `contactPriceCertificate_iff_scalar :
    Nonempty (ContactPriceCertificate N X D) ↔ ContactScalarFeasible N X D`.
- Proved local dual price facts:
  `contactLocalPrice_nonneg`, `contactLocalPrice_mono`,
  `contactLocalPrice_le_cap`, `contactLocalPrice_at_67 :
    contactLocalPrice 67 e d = 26 * e + 17 * d`.
- Finite base `N = 67, …, 75` and analytic tail `N ≥ 76`:
  - `contactScalar_finite_base` records the exact local caps and capacities
    for `N = 67, …, 75` (for example `maxExcessPerVertex 67 = 4`,
    `excessCapacity 67 = 268`, `debtCapacity 67 = 335`);
  - `maxExcessPerVertex_eq` proves the closed form `N / 4 - 12` for
    `N ≥ 67`;
  - `maxExcessPerVertex_ge_seven_tail` and
    `excessCapacity_ge_seven_mul_tail` prove the analytic tail bounds from
    `N = 76` on;
  - `maxExcessPerVertex_ge_four` and `excessCapacity_ge_four_mul` combine
    the checked finite base with the analytic tail for all `N ≥ 67`;
  - `excessCapacity_mono` proves monotonicity for `N ≥ 67`.
- Exact `N = 67` reduction:
  `contactScalarFeasible_at_67_iff` and
  `contactPriceCertificate_at_67_iff` identify the certificate conditions at
  order 67 with `0 ≤ X`, `0 ≤ D`, `X ≤ 268`, `D ≤ 335`, and
  `26 * X + 17 * D ≤ 2856`; `contact_inequality_of_scalar_at_67` extracts the
  order-67 inequality.

### Integration bridges

- `GeneralIntegration.lean` now also exports:
  - `width_contact_bridge_of_vertices` consuming `WidthVertexData`;
  - `contact_bridge_of_scalar` consuming `ContactScalarFeasible`;
  - `contact_certificate_iff_scalar` exposing the scalar/certificate
    equivalence.
- The original `width_contact_bridge` and `contact_bridge` remain available
  for callers that still supply the raw witnesses.

### Graph-incidence bridge (`SimpleGraph` → witnesses)

- Added ambient-graph definitions mirroring the order-67 quantities:
  - `graphBare`, `graphDegree`, `graphBareDegree`;
  - `graphWidth = ∑ (degree + bareDegree)`;
  - `graphDebt = 5 * |active| - ∑_{active} bareDegree`;
  - `graphWidthTerm`, `graphWidthSlack`, and `graphPureExcess`.
- Proved `graphWidthTerm_sum`:
  `∑ graphWidthTerm = graphWidth + 2 * graphDebt`.
- Built `graphWidthVertexData : WidthVertexData N (graphWidth G)
    (graphDebt G active) (∑ graphWidthSlack) (∑ graphPureExcess)` for any
  ambient graph and active-vertex predicate.
- Proved the graph-level width bridge
  `graph_width_contact_inequality` for an actual `K₄`-free
  `G : SimpleGraph (Fin N)`, with exact order-67 form
  `graph_width_contact_inequality_at_67`.
- Added `graphContactDebtAt` (nonnegative capped active debt) and
  `GraphContactData G`, whose `price_bound` field is the remaining explicit
  dual contact-price hypothesis.  `GraphContactData.toContactScalarFeasible`
  derives `ContactScalarFeasible` from the graph degree cap and this residual
  price bound, yielding `graph_contact_inequality` and
  `graph_contact_inequality_at_67`.
- `GeneralIntegration.lean` exposes the corresponding bridges
  `graph_width_contact_bridge`, `graph_width_contact_bridge_at_67`,
  `graph_contact_bridge`, `graph_contact_bridge_at_67`, and proves
  `graphBare_eq_order67Bare` relating the general bare predicate to
  `Erdos151.Order67.Bare`.

### Parametric contact objects and dual-price certificates

- Added parametric ambient-graph contact objects mirroring the order-67
  `ContactBridge` / `ContactBounds` definitions:
  - `graphContactB` (forbidden contacts into the root neighbourhood);
  - `graphCommonNeighbours`, `graphContactU`, `graphContactLambda2`;
  - `graphCoverOutsiders` and `graphContactFloorSum`.
- Proved basic contact bounds:
  `graphContactLambda2_le`, `graphContactLambda2_le_four`,
  `graphContactB_le_bareDegree`, `graphContactB_le_degree`,
  `graphContactU_le_common`.
- Proved `graphBare_symm` and the parametric pair-cancellation identity
  `sum_bare_charge_nonpos`: if a charge satisfies
  `charge x y + charge y x ≤ 0`, then its total over ordered bare edges is
  nonpositive.
- Added `ContactDualCertificate G`, packaging:
  - a vertex-indexed local price inequality
    `contactCoeffX N * excessAt x + contactCoeffD N * debtAt x ≤
      priceAt x + ∑_{bare xy} charge x y` (the generalized `ExcessDebt34`
    vertex inequality);
  - pairwise charge antisymmetry (the generalized `CapPrice34` pair check);
  - the aggregate row-price budget `∑ priceAt ≤ contactRhs N`.
- Proved `ContactDualCertificate.toGraphContactData`, yielding
  `contact_inequality_of_dual_certificate` and its exact order-67 form
  `contact_inequality_of_dual_certificate_at_67`.
- `GeneralIntegration.lean` now also exports
  `graph_contact_dual_bridge` and `graph_contact_dual_bridge_at_67`.

### Contact-floor / fuel incidence layer

- Added parametric graph fuel quantities:
  - `graphContactCost = 2 * graphContactB + graphContactU`;
  - `graphContactFuel = max 0 (graphContactCost - 4)`;
  - `graphContactFuelSum` over the root outsiders.
- Proved `graphContactFuel_le_cost` and the tight fuel identity
  `graphContactCost_eq_lambda2_add_fuel :
    graphContactCost = graphContactLambda2 + graphContactFuel`,
  the parametric analogue of the `FuelTight` cost/fuel split.
- Added `ContactFloorFuelCertificate G`, packaging:
  - `floor` bounded by `graphContactFloorSum`;
  - `fuel` bounded by `graphContactFuelSum`;
  - local price rows, pair-charge antisymmetry, and the aggregate row budget.
- Proved `ContactFloorFuelCertificate.toContactDualCertificate`,
  `contact_inequality_of_floor_fuel`, and
  `contact_inequality_of_floor_fuel_at_67`.
- `GeneralIntegration.lean` now also exports
  `graph_contact_floor_fuel_bridge` and
  `graph_contact_floor_fuel_bridge_at_67`.

### Actual graph repair/fuel incidence

- Added ambient-graph definitions mirroring `ContactFloor`, `Fuel`,
  `FuelAssignment`, and `FuelClean`:
  - `graphOutsider`, `graphTri`, `graphCentral`, `graphFits`, `graphRepair`;
  - `graphWeightAt`, `graphFullColumns`, `graphCleanSupports`.
- Proved `graphWeightAt_nonneg` and `graphRepair_outsider`.
- Added `ContactFloorFuelIncidence G`, using the actual graph contact-floor
  and contact-fuel sums as its `floor` and `fuel`, together with saturated
  repair columns, clean supports, local price rows, charge antisymmetry, and
  the aggregate budget.
- Proved `ContactFloorFuelIncidence.toContactFloorFuelCertificate`,
  `contact_inequality_of_floor_fuel_incidence`, and
  `contact_inequality_of_floor_fuel_incidence_at_67`.
- `GeneralIntegration.lean` now also exports
  `graph_contact_floor_fuel_incidence_bridge` and
  `graph_contact_floor_fuel_incidence_bridge_at_67`.

### Verification (contact witness pass)

- `GeneralContactEstimates.lean` compiles with Lean 4.33.1 and has no `sorry`.
- `GeneralIntegration.lean` compiles with Lean 4.33.1; only its three
  pre-existing open integration `sorry`s remain.
- Import smoke test for `GeneralContactEstimates` and `GeneralIntegration`
  passed.
- Axiom reports for the new witness/bridge theorems
  (`width_contact_inequality_of_vertices`,
  `width_contact_inequality_of_vertices_at_67`,
  `contact_inequality_of_scalar`, `contactPriceCertificate_iff_scalar`,
  `contactPriceCertificate_at_67_iff`, `maxExcessPerVertex_ge_four`,
  `excessCapacity_ge_four_mul`,
  `width_contact_bridge_of_vertices`, `contact_bridge_of_scalar`,
  `contact_certificate_iff_scalar`) use only `propext`,
  `Classical.choice`, and `Quot.sound`; `contactScalar_finite_base` uses no
  axioms.
- `order67_lean/` was not modified.

### Parametric price/construction pass

- `GeneralContactEstimates.lean` now contains a `PriceConstructionTheory`
  section mirroring the order-67 `Fuel`, `FuelAssignment`, `FuelClean`,
  `ActiveFive` and `HistoricContacts` layers.
  - Graph counting and safe-set API:
    `graphSupport`, `gcount` with monotonicity/partition/singleton lemmas,
    `graphSafe`, `graphCap`, `graphSafe_fit`, `graphSafe_neighbourhood`, and
    `graphDegree_le_of_cap` (the safe neighbourhood derives the degree cap).
  - Marked/high/price/fuel objects:
    `graphMarkedAdj`, `graphMarkedDegree`, `graphHigh`, `graphHighBare`,
    `graphHighMarked`, `graphHighCount`, `graphDegree_split`,
    `graphCharge`, `graphRebate`, `graphIncoming`, `graphOutgoing`,
    `graphSigma`, `graphTau`, `graphSlack`, `graphFuelAt`, `graphFuel`,
    `graphRawBare`, `graphRawSupply`, with nonnegativity, degree-cap price
    bounds, `graphRebate_exchange`, and `graphCharge_flow`.
  - Parametric repair/reverse-payment theory:
    `graphCliqueFour_false`, `graphFullRepair`, `graphRepairMate`,
    `graphPairAdj`, `graphRepairJoint`, `graphRepairClean`,
    `graphRepairTriangle`, `graphRepairTwice`, `graphRepairReverse`,
    `graphReverseTotal`, `graphReverseCheap`, `graphSplitRepairs`, and
    `graphFuelSplit_private`, `graphFuelSplit_or`, `graphFuelSplit_tight`.
    In particular `graphSplitRepairs` is the parametric `Fuel.split_repairs`:
    either every root neighbour has a private bare repair, or
    `6 ≤ graphOutgoing G v`.
  - Private repair / Hall matching:
    `finite_matching_of_option_fibres` (the Hall argument generalizing
    `G11.PrivatePath.match_pairs`), `GraphOptionFamily`,
    `graph_private_bare_matching`, and `GraphPrivateBareRepair`.
  - Active-five bare-vertex bound:
    `activeFiveArithmetic`, `graphActiveFiveBound`, and the exact order-67
    numeral gap `activeFiveGap_at_67` (`112 + 8*5 + 2*16 < 186`).  The graph
    theorem remains conditional on the floor, raw-supply comparison, and the
    finite marked-neighbour capacity `112`; it proves `3 ≤ graphHighBare G x`
    when `graphBareDegree G x = 5`.
  - Purity/contact bounds at higher bare degrees:
    `graphPureRoot`, `graphPure_allBare`, `graphPure_contactU_eq_zero`,
    `graphContactLambda2_eq_min4_of_pure`, `graphPure_highMarked_eq_zero`,
    `graphHighNeighbour_eq`, `graphHighCount_eq_out_add`,
    `graphRawBare`, `graphHistoric_raw`, `graphBareDegree_sub_highBare`,
    `graphClipBare`, `graphClipBare_eq_lowOut`, `graphClipSlack`,
    `graphPrivateContact`, `graphHistoric_clip`, `graphHistoric_clip_slack`,
    and the order-67 specialization `graphHistoric_raw_at_67`.
  - Incidence construction:
    `GraphContactConstruction` packages the graph safe-set cap, tight
    full-column/clean-support outputs at saturated roots, and the dual price
    rows with pair-charge antisymmetry and aggregate budget.
    `GraphContactConstruction.toContactFloorFuelIncidence` builds the
    corresponding `ContactFloorFuelIncidence` (deriving the degree cap from the
    safe-set cap), yielding `contact_inequality_of_construction` and the exact
    order-67 form `contact_inequality_of_construction_at_67`.

- `GeneralIntegration.lean` exports the new bridges:
  `graph_fuel_split_bridge`, `graph_private_matching_bridge`,
  `graph_active_five_bridge`, `graph_historic_raw_bridge`,
  `graph_historic_clip_bridge`, `graph_contact_construction_bridge`, and
  `graph_contact_construction_bridge_at_67`.  The three pre-existing `sorry`
  obligations (`safe_of_colourable_general`, `safe_of_exclusion_general`,
  `general_of_upper`) remain unchanged.

- Verification of this pass:
  - `GeneralContactEstimates.lean` compiles under Lean 4.33.1 with no `sorry`.
  - `GeneralIntegration.lean` compiles under Lean 4.33.1; only the three
    pre-existing integration `sorry`s remain.
  - `GeneralImportSmoke.lean` (imports the general layer through
    `GeneralSpecialization67`) compiles.
  - Axiom reports for `graphSplitRepairs`, `graphRepairReverse`,
    `graphFuelSplit_private`, `graphFuelSplit_or`,
    `finite_matching_of_option_fibres`, `graph_private_bare_matching`,
    `activeFiveArithmetic`, `graphActiveFiveBound`, `graphPure_allBare`,
    `graphHistoric_raw`, `graphHistoric_clip`, `graphHistoric_clip_slack`,
    `contact_inequality_of_construction`,
    `contact_inequality_of_construction_at_67`, and the new integration
    bridges use only `propext`, `Classical.choice`, and `Quot.sound`.
  - `order67_lean/` was not modified.

## Lower contact-inputs generalization pass

### New module: `GeneralLower.lean`

- Added `Erdos151.GeneralLower` with a parametric `n`-vertex mirror of the
  order-67 lower facts and retained-link input layer.
- `FactsParams n` exposes the four requested parameters:
  - `orderFloor` (order floor on every witness);
  - `supportFloor` (lower bound on `supportSize`);
  - `excessBound` (lower bound on individual and `J` excess);
  - `rankBound` (a graph-dependent rank-bound proposition).
- `Facts G P` extends `Bad G` and mirrors the order-67 `Facts` fields:
  `floor`, `size`, `top`, `rank`, `individual`, `bottom`, `even`, `strict`,
  `span`, and `skip`.  The auxiliary thresholds retain the order-67 offsets
  `supportFloor + 10`, `excessBound + 6`, `supportFloor + 1`, and
  `supportFloor + 5`.
- Defined general graph-level versions of:
  - `GraphColourable`, `Minimal`, `Witness`, `order`, `twice`/`exc`,
    `OrderFloor`, `active`, `supportSize`, `J`, and `RankBound`;
  - `Complete` (diameter-two completion), `Saturated`, `Retains`, `Links`,
    `Retained`, `Links.units`, `Links.u`, and `Links.income`, mirroring the
    order-67 lower-price layer on `SimpleGraph (Fin n)`;
  - the retained-cardinality bound `Retained.retains_le_markedDegree`.
- Defined `ContactSources n G r` and `ContactInputs L` to package the
  completed-graph contact rows.  `ContactSources.ofConstruction` and
  `ContactSources.ofResiduals` connect the package to the existing
  `GraphContactConstruction` / `GraphContactResiduals` residual layer.
- Generalized `contact_inputs`: on a completed graph, given a retained link
  assignment and the explicit `ContactSources` (the remaining local
  contact-row obligations), it produces `ContactInputs L`;
  `contact_inputs_certificate` produces the
  parametric `ContactFloorFuelCertificate` using the safe-set cap through
  `graphDegree_le_of_cap` and the actual graph floor/fuel sums.
- `contact_inputs_inequality` invokes the already-parametric
  `GeneralContactEstimates.contact_inequality_of_floor_fuel` to pay every
  contact row and derive the general contact estimate.
- Exact order-67 specialization:
  - `factsParams67_values` verifies `27`, `27`, `18`, `37`, `24`, `28`,
    `32`, and the rank tuple `(26, 31, 18, 64, 102)` is carried by
    `factsParams67`;
  - `contact_inputs_inequality_at_67` gives the exact
    `26 * X + 17 * D ≤ 2856` form;
  - `contact_inputs_coefficients_at_67` records the exact coefficients.
- The conditional structure is preserved: the analogues of the local order-67
  obligations (`heavy_residuals`, `physical_floor`, `active_five`,
  `fuel_split`, `pure_lifts`, `pure_floors`, `pure_eleven`, and the small
  link census) remain explicit in `ContactSources`; no `sorry` or global axiom
  was added.  `Trimming` was inspected but was not generalized in this pass.

### Verification of this pass

- `GeneralLower.lean` compiles with Lean 4.33.1 without `sorry` or warnings.
- `GeneralImportSmoke.lean` now imports `GeneralLower` and compiles.
- Axiom reports for the new declarations use only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `order67_lean/` was not modified.

## Remaining hypotheses / open obligations

- Discharging `Local`, `Lower`, and `Local28` for general `n`.
- Proving the general colourable safe-set bridge (`safe_of_colourable_general`).
- Proving the general exclusion/capped-host bridge (`safe_of_exclusion_general`).
- Refining the deletion step sizes and connecting allowance/contact estimates.
- Constructing a general `WidthVertexData` from the completed host incidence
  layer (active vertices, local width terms, slack, and inactive pure excess).
  The mass identity and nonactive pure-excess bound are now discharged
  parametrically once this vertex datum is supplied; for an ambient
  `SimpleGraph (Fin N)`, `graphWidthVertexData` now builds the datum directly
  from the active predicate and graph quantities.
- Constructing a general `GraphContactData` datum, or equivalently a
  `ContactDualCertificate` / `ContactFloorFuelCertificate`, from the
  contact/price incidence theory.  The contact objects
  (`graphContactB`, `graphContactU`, `graphContactLambda2`), the cost/fuel
  split (`graphContactCost_eq_lambda2_add_fuel`), the contact floor/fuel sums,
  the ambient repair/fits/weight objects, the repair-column/support predicates,
  the local nonnegativity/capacity bounds, and pair-charge cancellation are now
  formalized parametrically.  The new `GraphContactConstruction` datum isolates
  the remaining graph-level residual inputs (safe-set cap, tight-root
  full-column/clean-support outputs, local price rows, pair-charge
  antisymmetry, and aggregate price budget) and
  `GraphContactConstruction.toContactFloorFuelIncidence` constructs the
  `ContactFloorFuelIncidence` fields from them.  The graph-level discharge of the genuinely combinatorial price/census fields
  remains open, but the residual layers are now separated and assembled
  explicitly (`GraphContactResiduals`, `GraphContactConstruction.ofResiduals`,
  `GraphContactConstruction.ofIncidence`); the structural repairs, reverse
  payments, Hall matching, purity bounds, and active-five arithmetic are
  proved parametrically.
- `h n` is now incidence-derived (`n - 2 * (n / 4 + 1)`); `baseOrder n`
  and the deletion step sizes remain provisional.
- Instantiating the recurrence for the order-67 finite checks.
- Replacing the order-67 circulant witness with a general Ramsey construction.

## Verification

- `GeneralN.lean` compiles with Lean 4.33.1 (only the expected `sorry` warning).
- `GeneralRecurrence.lean` compiles with Lean 4.33.1.
- `GeneralAllowance.lean` compiles with Lean 4.33.1.
- `GeneralAllowance.lean` now includes the restricted enumerations
  `allowance_bound_at_68` through `allowance_bound_at_75`, verifying the
  corrected constants and the closed-form comparison-floor tail for
  `N = 67` through `N = 75`, and proves `allowance_bound` parametrically
  for all `N ≥ 67` via `allowance_bound_ge_76`.
- `GeneralContactEstimates.lean` compiles with Lean 4.33.1 and no `sorry`.
  - Unconditional counterexamples are kernel-checked
    (`width_contact_inequality_unconditional_false`,
    `contact_inequality_unconditional_false`).
  - Parametric conditional targets `width_contact_inequality` and
    `contact_inequality` are proved, with the missing incidence/price inputs
    exposed as `WidthIncidence` and `ContactPriceCertificate`.
  - Tail/base arithmetic is proved: `contactRhs_add_four_le`,
    `contactRhs_ge_quadratic`, `contactRhs_le_quadratic`,
    `contactRhs_ge_linear_tail`, `contactRhs_ge_2829`,
    `contactRhs_finite_base`, `contactCoefficients_finite_base`, plus
    coefficient monotonicity, residue-step, degree-cap and linear-bound
    lemmas.
  - Axiom reports for `width_contact_inequality`, `contact_inequality`,
    `contactRhs_ge_linear_tail`, and `contactRhs_ge_2829` use only `propext`,
    `Classical.choice`, and `Quot.sound` (the finite scans depend on no
    axioms).
- `GeneralIntegration.lean` compiles with Lean 4.33.1.  Its
  `width_contact_bridge` and `contact_bridge` now take `WidthIncidence` and
  `ContactPriceCertificate` witnesses respectively and depend only on
  `propext`, `Classical.choice`, and `Quot.sound`; the existing integration
  skeleton warnings for `safe_of_colourable_general`,
  `safe_of_exclusion_general`, and `general_of_upper` are unchanged.
  - An import smoke test covering `GeneralContactEstimates` and
    `GeneralIntegration` passed under Lean 4.33.1.
- `GeneralSpecialization67.lean` (recompiled against the updated contact and
  integration interfaces)
  - Instantiates `Erdos151.General.general` at `n = 67` as `general67`.
  - Records `general_of_upper_67`, with the same conclusion as
    `Erdos151.Order67.Master.master67`.
  - Proves the recurrence, allowance, and contact constants reduce to the
    order-67 values (`13`, `27`, `13`, `27`, `107`, `57`, `26`, `17`,
    `2856`, `1206`).
  - Keeps `Local`, `Lower`, and `Local28` undischarge and all open
    obligations conditional.

- `GeneralHypothesisEquivalence67.lean`
  - Imports `GeneralSpecialization67` and `order67_lean.master.Master`.
  - Defines `Corresponds`, relating an `Inputs 67` value to an order-67
    hypothesis triple `(catalogues : Local) (lower : Lower)
    (local28 : Local28 catalogues)`.
  - Defines `toInputs` (order-67 triple to `Inputs 67`) and `fromInputs`
    (reverse direction), including the high-count hypothesis.
  - States that the translations are inverses up to the open obligations
    (`toInputs_rightInverse` is `sorry`; `fromInputs_leftInverse` is proved).
  - Proves `general_of_upper_67_same_as_master67`: `general_of_upper 67`
    with translated inputs has the same conclusion as `Master.master67`.
  - Keeps all open obligations conditional (`sorry` only for
    `toInputs_rightInverse`).
- `order67_lean/` was not modified.

## Contact construction residual pass

### Order-67 source inspection

- Safe-set cap: `order67_lean/adapters/Graph.lean` (`Cap`, `cap_iff_no_fourteen`)
  and `order67_lean/reduction/Degrees.lean` (`safe_neighbourhood`,
  `degree_le_of_cap`); no separate `master/SafeSet` file exists.  The cap is an
  input hypothesis in the order-67 reduction, not a consequence of `K₄`-freeness.
- Tight-root outputs: `order67_lean/master/Fuel.lean` (`FullColumns`,
  `CleanSupports`), `FuelTight.lean` (`tight_columns`, `clean_supports`,
  `tight_fuel`), `FuelAssignment.lean` (`fuel_assignment`), and `FuelClean.lean`.
- Local price rows: `order67_lean/master/ContactBounds.lean`
  (`physical_floor`, `pure_floors`), `HistoricContacts.lean`
  (`historic_raw`, `historic_clip`), and `ExcessDebt34.lean` (`vertex`).
- Pair-charge antisymmetry: `order67_lean/master/CapPrice34.lean` (pair check
  against `charge`) and `ContactBridge.lean` (`contactB_eq`, `contactU_eq`,
  `contact_total`).
- Aggregate price budget: `order67_lean/master/Fuel.lean` (`split_repairs`,
  `reverse_total`), `ActiveFive.lean` (`active_five`, `five_marked`), and the
  `term_total` aggregation used by `ExcessDebt34`.

### Parametric residual structures and assembly

- `GeneralContactEstimates.lean` now defines the five separated residual layers:
  - `GraphSafeSetCapResidual G` with `cap : graphCap G (degreeCap N)`,
    equivalently `¬ ∃ A, graphSafe G A ∧ degreeCap N < gcount A`
    (`graphCap_iff_no_largeSafe`, `ofNoLarge`) and degree cap
    `degree_le` via the safe neighbourhood;
  - `GraphFullColumnResidual`, `GraphCleanSupportResidual`, and
    `GraphTightRootResidual` with `tightRoots`, `toFullColumnResidual`,
    `toCleanSupportResidual`, `ofComponents`, and `ofIncidence`;
  - `GraphLocalPriceResidual G active charge` with constructors from actual
    `ContactFloorFuelIncidence`, from `ContactFloorFuelCertificate` (using
    monotonicity of the actual floor/fuel sums), and from
    `ContactDualCertificate` when its row prices are dominated by the floor/fuel
    sums;
  - `GraphChargeAntisymResidual G charge` with constructors from incidence,
    zero charge, skew-symmetric charge, and symmetric nonpositive charge, plus
    `bare_sum_nonpos` reproducing the ordered-bare-pair cancellation;
  - `GraphAggregateBudgetResidual G` with constructors from incidence and from
    summed row-wise upper budgets (`ofRowBudget`).
- `GraphContactResiduals G` packages the shared `active` predicate and `charge`
  together with the five residual layers.  `GraphContactResiduals.toConstruction`
  assembles `GraphContactConstruction`; `GraphContactConstruction.toResiduals`
  forgets the decomposition and `toResiduals_toConstruction` proves the
  round-trip.
- `GraphContactResiduals.ofIncidence` and
  `GraphContactConstruction.ofIncidence` build the construction datum from an
  ambient graph with a safe-set cap and actual `ContactFloorFuelIncidence` data.
  `contact_inequality_of_residuals` and `contact_inequality_of_cap_incidence`
  reprove the contact bridge from these packages, with exact order-67 forms
  `contact_inequality_of_residuals_at_67` and
  `contact_inequality_of_cap_incidence_at_67`.
- Exact order-67 specializations:
  `degreeCap_at_67 : degreeCap 67 = 13`,
  `GraphSafeSetCapResidual.degree_le_at_67`,
  `GraphContactConstruction.cap_at_67`, and
  `GraphContactConstruction.tightRoots_at_67`.
- The combinatorial inputs that are not unconditional for an arbitrary graph
  (safe-set cap, saturated-root tightness, local price rows, pair-charge
  antisymmetry, and aggregate budget) remain explicit residual fields; no new
  `sorry` or axiom is introduced.

### Integration and verification of this pass

- `GeneralIntegration.lean` exports the new residual bridges:
  `graph_safe_cap_degree_bridge`, `graph_tight_root_bridge`,
  `graph_local_price_residual_bridge`, `graph_charge_antisym_bridge`,
  `graph_aggregate_budget_bridge`, `graph_contact_residuals_bridge`,
  `graph_contact_residuals_bridge_at_67`,
  `graph_contact_cap_incidence_bridge`, and
  `graph_contact_cap_incidence_bridge_at_67`.
- `GeneralContactEstimates.lean` compiles with Lean 4.33.1 with no `sorry`.
- `GeneralIntegration.lean` compiles with Lean 4.33.1; only the three
  pre-existing integration `sorry`s remain (`safe_of_colourable_general`,
  `safe_of_exclusion_general`, `general_of_upper`).
- `GeneralImportSmoke.lean` compiles under Lean 4.33.1.
- Axiom reports for the new residual and bridge theorems use only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `order67_lean/` was not modified.

## Colourability, cap equivalence, and exclusion pass

### Order-67 source inspection

- `order67_lean/threshold/Threshold.lean`:
  - `safe_of_colourable` uses the comparison graph from a good colouring and
    the attainment of `Erdos151.H n`.
  - `not_colourable_of_cap` and `safe_fourteen_of_exclusion` use the cap as the
    negation of a large safe set and invoke the exclusion function.
  - `close_of_noObstruction` converts `Threshold.NoObstruction` into that
    exclusion function.
- `order67_lean/adapters/Graph.lean` and `Host.lean`:
  - `SafeOn`, `Cap`, `cap_iff_no_fourteen`, and the equivalence between
    `SafeOn G S` and `Reduction.Safe (ofSimple G) (predOf S)`.
- `order67_lean/master/Core.lean`, `Reduced.lean`, `Endpoint.lean`, and
  `Master.lean`:
  - `NoObstruction` is the remaining capped noncolourable obstruction
    exclusion; `Master.of_upper` consumes it as an explicit parameter.
  - The order-67 `of_upper` divides on colourable, already-large-safe, and
    capped noncolourable hosts, then applies `close_of_noObstruction` in the
    last branch.

### New parametric module: `GeneralColourability.lean`

- Graph-level colourability:
  - `markedGraph G`: the nonbare/marked graph whose edges lie in an ambient
    triangle (the general analogue of `Residual.nonbareGraph` on the identity
    embedding).
  - `GoodColouring H c`: symmetric two-colouring with no monochromatic
    triangle, matching `RootedColoring.GoodEdgeColoring`.
  - `Colourable G := ∃ c, GoodColouring (markedGraph G) c`.
  - `comparisonGraph G c hsymm keep`: keeps every bare edge and one colour of
    every marked edge.
  - Proved `comparisonGraph_cliqueFree`: every comparison graph is
    triangle-free.
  - Proved `comparisonGraph_indep_safe`: an independent set in a comparison
    graph is an `Erdos151.Order67.Safe` set in `G`.
  - Proved `exists_indep_H` and `H_le_general`: attainment and upper bound for
    `Erdos151.H n` from its `sSup` definition.
  - Proved `safe_of_colourable`: a colourable graph has a safe set of exact
    cardinality `Erdos151.H n`.
- Cap equivalence:
  - `graphSafe_iff_order67Safe`: predicate-indexed `graphSafe` agrees with the
    finset predicate `Erdos151.Order67.Safe`.
  - `gcount_mem_eq_card`: `gcount (· ∈ S) = S.card`.
  - `graphCap_iff_order67Cap`: `graphCap G C` is equivalent to every
    `Order67.Safe` finset having cardinality at most `C`.
  - `cap_iff_no_largeSafe`: `graphCap G C ↔ ¬ ∃ S, Safe G S ∧ C < S.card`.
  - `cap_iff_no_fourteen_at_67`: exact `N = 67` form
    `graphCap G 13 ↔ ¬ ∃ S, 14 ≤ S.card ∧ Safe G S`, matching
    `Adapters.cap_iff_no_fourteen`.
- Exclusion interface:
  - `GeneralCapped G := 0 < H n ∧ graphCap G (H n - 1)`.
  - `NoObstruction n := ∀ G, G.CliqueFree 4 → GeneralCapped G → ¬ Colourable G → False`.
  - `not_colourable_of_cap`: a cap at `H n - 1` with `0 < H n` rules out
    colourability.
  - `empty_safe`, `safe_of_exclusion`: parametric `safe_fourteen_of_exclusion`
    using the cap equivalence and an explicit close function.
  - `close_of_noObstruction`: parametric `close_of_noObstruction`.
  - `noObstruction_of_safe_bound` and `noObstruction_of_transversal_bound`:
    convert a safe-set or transversal bound into `NoObstruction n`, giving the
    exact `N = 67` bridge from `Master.master67` if needed.

### Integration changes

- `GeneralN.lean`:
  - Imports `GeneralColourability`.
  - `Inputs n` now carries an explicit `exclusion : NoObstruction n` field
    alongside `«local»`, `lower`, `local28`, and `highCount`.
  - The conditional theorem `Erdos151.General.general` is now proved without
    `sorry`: it follows the order-67 `of_upper` split, using
    `safe_of_colourable`, the cap equivalence, and `inputs.exclusion`.
- `GeneralIntegration.lean`:
  - Replaced the provisional `Colourable := True` placeholder by the real
    parametric `Erdos151.General.Colourable`.
  - `safe_of_colourable_general` is proved from
    `Erdos151.General.safe_of_colourable`.
  - `safe_of_exclusion_general` is proved from
    `Erdos151.General.safe_of_exclusion` with the explicit `GeneralCapped`
    close hypothesis.
  - Exported parametric cap results: `cap_iff_no_largeSafe`,
    `graphCap_iff_order67Cap`, and exact order-67
    `cap_iff_no_fourteen_at_67`.
  - Exported `close_of_noObstruction` and `noObstruction` (projection of
    `Inputs.exclusion`).
  - Added exact order-67 safe bridges
    `safe_fourteen_of_colourable_at_67` and
    `safe_fourteen_of_exclusion_at_67`.
  - Discharged the exclusion branch of `general_of_upper` without `sorry`;
    the branch derives positivity of `H n`, constructs `GeneralCapped G` from
    the absence of a large safe set using `graphCap_iff_order67Cap`, rules out
    colourability via `not_colourable_of_cap`, and applies
    `close_of_noObstruction` to `inputs.exclusion`.
  - Added `exclusion_recurrence_bridge` and `allowance_bound_bridge` alongside
    the existing contact bridges so the exclusion interface sits next to the
    parametric recurrence, allowance, and contact estimates.
  - `GeneralIntegration.lean` now has no `sorry`.
- `GeneralHypothesisEquivalence67.lean`:
  - `Corresponds` records `exclusionEq`, and `toInputs` supplies the
    `exclusion` field at `n = 67` using
    `Erdos151.General.noObstruction_of_transversal_bound` and
    `Master.master67`.
  - `toInputs_rightInverse` is now proved by structural induction on the
    `Inputs 67` record and the correspondence, using `funext` for the dependent
    `local28` field and proof irrelevance for the `exclusion` field.  There are
    no remaining `sorry`s in the general-layer files.

### Verification of this pass

- Compiled under Lean 4.33.1:
  - `GeneralRecurrence.lean`;
  - `GeneralContactEstimates.lean` (pre-existing linter warning only);
  - `GeneralAllowance.lean`;
  - `GeneralColourability.lean` (no `sorry`, no warnings);
  - `GeneralN.lean` (no `sorry`);
  - `GeneralIntegration.lean` (no `sorry`, no warnings);
  - `GeneralSpecialization67.lean`;
  - `GeneralImportSmoke.lean` (imports the general layer through
    `GeneralSpecialization67`).
- Axiom reports for `safe_of_colourable`, `safe_of_exclusion`,
  `cap_iff_no_largeSafe`, `noObstruction_of_safe_bound`,
  `safe_of_colourable_general`, `safe_of_exclusion_general`,
  `cap_iff_no_fourteen_at_67`, `safe_fourteen_of_colourable_at_67`,
  `safe_fourteen_of_exclusion_at_67`, `close_of_noObstruction`, `noObstruction`,
  `general_of_upper`, `Erdos151.General.general`, `general67`, and
  `general_of_upper_67` use only `propext`, `Classical.choice`, and
  `Quot.sound`.
- The proof of `toInputs_rightInverse` was checked against an isolated copy of
  the `Inputs`/`Corresponds` record shapes (the same dependent field and proof
  irrelevance argument).  The full `GeneralHypothesisEquivalence67` module
  imports `order67_lean.master.Master`, whose oleans are not present in the
  flat general-layer cache, so no full order-67 rebuild was run here.
- `order67_lean/` was not modified.

## Full clean verification pass

### Clean general-layer build

- Built from a fresh output directory `.local/general-clean-verify/olean`
  (deleted and recreated first), with `LEAN_PATH` containing only that output
  directory, the official Formal Conjectures library, and the package
  libraries.  The flat `.local/olean-flat-cache` was not on `LEAN_PATH`.
- Freshly compiled prerequisites `Order67BareEdges` and `Order67Reduction`,
  followed by all general-layer modules in dependency order:
  `GeneralAllowance`, `GeneralRecurrence`, `GeneralContactEstimates`,
  `GeneralColourability`, `GeneralN`, `GeneralIntegration`,
  `GeneralSpecialization67`, and `GeneralImportSmoke`.
- All modules compiled with Lean 4.33.1.  The only diagnostic was the
  pre-existing linter warning at `GeneralContactEstimates.lean:2882` suggesting
  `simp` instead of `simpa`.

### Real `order67_lean.master.Master` rebuild

- Compiled the actual `order67_lean.master.Master` source and its full local
  import closure into a hierarchical `.olean` tree at
  `.local/order67-master-olean/obj` (2735 modules total, including the
  generated price/grid modules).  No flat cache was used.
- Generated price/grid Lean modules into the external temp directory
  `C:\Users\Drefetr\AppData\Local\Temp\opencode\order67-generated` using the
  repository generators; no tracked generated price table under
  `order67_lean/` was edited.
- Because current Lean/Mathlib rejects a few legacy proof tactics in
  dependency sources, eight proof-only compatibility patches were applied to
  shadow copies under `.local/verify-order67-master/shadow/` without modifying
  `order67_lean/`:
  - `Search.lean`: replaced two `simp` steps with explicit `rw`/`simp`;
  - `PureCut.lean`, `CaseData.lean`, `Rho34.lean`, `InsideCounts.lean`,
    `BusyLinkMass35.lean`, `TriangleSlack35.lean`: qualified `Graph.ext` as
    `Reduction.Graph.ext`;
  - `PureDebt34.lean`: renamed the `intro over` binder to `hgt`.
  - `Master.lean` itself was compiled unchanged from the repository source.
- Rebuilt `GeneralHypothesisEquivalence67.lean` against the resulting
  `Master.olean` hierarchy (plus the fresh general-layer output directory), and
  it compiled successfully.  `toInputs_rightInverse`,
  `fromInputs_leftInverse`, and `general_of_upper_67_same_as_master67` are all
  present and checked against the actual order-67 master oleans.

### Axiom audit and token scan

- Collected `#print axioms` for all 284 public theorem/lemma declarations in the
  general layer (including `Erdos151.General.general`,
  `Erdos151.GeneralIntegration.general_of_upper`,
  `Erdos151.GeneralSpecialization67.general67`,
  `Erdos151.GeneralSpecialization67.general_of_upper_67`, and all three
  `GeneralHypothesisEquivalence67` theorems).
- All 284 reports were parsed and passed: every reported axiom set is contained
  in `{propext, Classical.choice, Quot.sound}`.  There were 28 reports with no
  axioms and no `sorryAx` reports.  Across reports, the observed axioms were
  `propext` (255), `Quot.sound` (249), and `Classical.choice` (220).
- `rg -n --glob "General*.lean" "\b(sorry|admit|native_decide)\b" .` found no
  executable occurrences.  The only matches are the existing prose mentions in
  comments/docstrings in `GeneralContactEstimates.lean`,
  `GeneralHypothesisEquivalence67.lean`, and `GeneralIntegration.lean`; a
  comment-stripped scan returned no matches in any `General*.lean` file.
- `order67_lean/` was not modified (no tracked diffs).
## Lower facts theorem generalization pass

### New declarations in `GeneralLower.lean`

- Added parametric graph-level `triangleHasColor` and `NoSigning` mirroring the
  order-67 adapter `NoSigning` on the marked graph.
- Defined `Fixed G P` extending `Bad G`, with `stop : NoSigning G`,
  `done : Complete G`, `low : P.orderFloor - 1 ≤ graphHighCount G`, and
  `high : graphHighCount G ≤ P.supportFloor + 5`.  At `factsParams67` these
  bounds are exactly `26` and `32`
  (`fixedParams67_values`, `Fixed.low_at_67`, `Fixed.high_at_67`).
- Proved two generic lower-layer facts:
  - `even_exc : exc Q % 2 = 0` on every finite simple graph, via the handshaking
    identity `SimpleGraph.sum_degrees_eq_twice_card_edges`;
  - `internal_even : exc (J G) % 2 = 0`;
  - `Witness.order_le_supportSize : order Q ≤ supportSize G`.
- Defined a parametric `Local P` hypothesis exposing the remaining local and
  comparison obligations as explicit fields:
  - `supportFloor_le_orderFloor`, `rank`, `supportBound`;
  - `pathFloor` and `largeFloor` for the two branches of the individual excess
    floor;
  - `noncolourableWitness`, `excLe`, `omittedGain`;
  - `transfer`, `skipMiddle`, and `fixedFloor` (the generalized `room26` /
    `order27` floor derivation).
  No new `sorry` or global axiom is introduced; every open local-density input
  remains a field of `Local`.
- Generalized the order-67 `facts` theorem:
  `facts (a : Local P) (b : Bad G) (fl : OrderFloor G P.orderFloor) : Facts G P`.
  Its proof mirrors the order-67 proof: it forms the individual excess floor,
  spanning argument, witness-derived size/bottom bounds, internal parity,
  strict transfer, and skipped middle interval.
- Generalized `fixed_facts`:
  `fixed_facts (a : Local P) (b : Fixed G P) : Facts G P`, using
  `Local.fixedFloor` on `b.low`.
- Added exact order-67 specializations and bound checks:
  `fixedParams67_values`, `facts_at_67`, `fixed_facts_at_67`,
  `Fixed.low_at_67`, and `Fixed.high_at_67`.

### Updated files

- `GeneralLower.lean`: added `NoSigning`, `Fixed`, `Local`, the generic parity
  and witness-order lemmas, generalized `facts` / `fixed_facts`, and exact
  order-67 specializations.
- `GeneralImportSmoke.lean`: now exercises `facts`, `fixed_facts`,
  `facts_at_67`, and `fixed_facts_at_67`.
- `GeneralN_Checkpoint.md`: this section.

### Verification of this pass

- Compiled `GeneralLower.lean` and `GeneralImportSmoke.lean` under Lean 4.33.1
  both in the flat general-layer cache and against the fresh hierarchical
  general-layer olean directory `.local/general-clean-verify/olean`; both
  compiled without errors or warnings.
- Axiom reports for `facts`, `fixed_facts`, `facts_at_67`,
  `fixed_facts_at_67`, `even_exc`, `internal_even`,
  `Witness.order_le_supportSize`, and `fixedParams67_values` use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Comment-stripped scan of `General*.lean` found no executable `sorry`,
  `admit`, or `native_decide` occurrences.
- `order67_lean/` was not modified.

## Exclusion endpoint generalization pass: `through32` and `lower33`

### New declarations in `GeneralLower.lean`

- Imported `GeneralAllowance` and added `AllowanceBound`, a packaged form of
  the proved parametric allowance inequality, together with the re-export
  `allowanceBound` instantiating `GeneralAllowance.allowance_bound`.
- Added `Completed G`, packaging a completed link assignment `r`, `L`,
  retained data `ret`, and completed-graph contact sources `src`.
- Added `StageData L`, the common data for every high-count exclusion stage:
  - the derived `Facts G P`;
  - `NoSigning G` and `Complete G`;
  - parametric `ContactInputs L`;
  - the parametric contact estimate obtained through
    `contact_inputs_inequality`;
  - the parametric allowance estimate obtained through
    `GeneralAllowance.allowance_bound`.
- Added `stageData`, constructing `StageData` from `Facts`, `Retained`, and
  `ContactSources` via `contact_inputs`, `contact_inputs_inequality`, and
  `allowanceBound`.
- Added the parametric `Lower P` hypothesis, mirroring the order-67 `Lower`
  role at the endpoint.  It carries:
  - `hn : 67 ≤ n`;
  - `completed`, supplying completed link/contact data for every free, capped,
    completed graph;
  - seven explicit high-count exclusion fields `exclude26` through
    `exclude32`, corresponding to the order-67 endpoint branches at high
    counts `26, 27, 28, 29, 30, 31, 32`.
  The finite exclusion certificates remain explicit fields; no global axiom
  or `sorry` is introduced.
- Added the generalized stage chain:
  - `through26` and `through27`;
  - `pair26_27` (the paired 26/27 endpoint);
  - `through28`, `through29`, `through30`, `through31`, and `through32`;
  - `fixed`, concluding `False` from `Local`, `Lower`, and `Fixed`;
  - `lower33`, concluding `P.supportFloor + 6 ≤ graphHighCount G` from a
    `Bad` host with `P.orderFloor - 1 ≤ graphHighCount G` highs.
- Added exact order-67 specializations and threshold checks:
  - `through_thresholds_at_67` (`26, 27, 28, 29, 30, 31, 32, 33`);
  - `through32_at_67`;
  - `fixed_at_67`;
  - `lower33_at_67` (`26 ≤ high` implies `33 ≤ high`).

### Updated files

- `GeneralLower.lean`: added the endpoint stage data, `Lower`, the
  `through26`--`through32` chain, `fixed`, `lower33`, and their exact order-67
  specializations.
- `GeneralImportSmoke.lean`: now exercises `through32`, `through32_at_67`,
  `lower33`, and `lower33_at_67` in addition to the lower-facts examples.
- `GeneralN_Checkpoint.md`: this section.

### Verification of this pass

- Compiled `GeneralLower.lean` and `GeneralImportSmoke.lean` under Lean 4.33.1
  both in the flat general-layer cache and against the fresh hierarchical
  general-layer olean directory `.local/general-clean-verify/olean`; both
  compiled without errors or warnings.
- Axiom reports for `allowanceBound`, `stageData`, `through26`,
  `through27`, `pair26_27`, `through28`, `through29`, `through30`,
  `through31`, `through32`, `fixed`, `lower33`, `through_thresholds_at_67`,
  `through32_at_67`, `fixed_at_67`, and `lower33_at_67` use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Comment scan of `General*.lean` found no executable `sorry`, `admit`, or
  `native_decide` occurrences.
- `order67_lean/` was not modified.

## Lower integration pass: structured `Inputs.lower`

### Changes in `GeneralLower.lean`

- Added canonical parameter tuple `defaultParams n` (definitionally equal to
  `factsParams67` at `n = 67`) and `defaultParams_at_67`.
- Split the structured lower hypothesis into:
  - `Endpoints P`: the explicit general endpoint obligations `hn`,
    `completed`, and `exclude26` through `exclude32`;
  - `LowerWithParams P`: extends `Endpoints P` with `order67Floors :
    n = 67 ? Erdos151.Order67.Master.FloorSeeds`;
  - `Lower n := LowerWithParams (defaultParams n)`, the order-indexed structured
    hypothesis consumed by `Inputs n`.
- Added `Endpoints.withFloors` to package endpoint obligations with comparison
  floor data.
- Updated the generalized `through26`--`through32`, `fixed`, and `lower33`
  theorems to consume `LowerWithParams P`; the exact order-67 specializations
  now consume `Lower 67`.

### Changes in consumers

- `GeneralN.lean`:
  - imports `GeneralLower`;
  - `Inputs n.lower` is now `GeneralLower.Lower n` instead of `Prop`;
  - added `Inputs.lower_hn : 67 = n` and made `general` consume the structured
    lower hypothesis through that projection.
- `GeneralIntegration.lean`:
  - imports `GeneralLower` and exports `lower` (projection from `Inputs n`);
  - exports `through32_bridge`, `lower33_bridge`, and
    `inputs_lower33_bridge` for the structured lower hypothesis;
  - no abstract lower hypothesis remains.
- `GeneralHypothesisEquivalence67.lean`:
  - added `toMasterLower : GeneralLower.Lower 67 ? Master.Lower` through the
    `order67Floors` interface;
  - added `ofMasterLower` combining an order-67 master lower hypothesis with
    the explicit general `Endpoints factsParams67` obligations;
  - proved the round trips `toMasterLower_ofMasterLower` and
    `ofMasterLower_toMasterLower`;
  - `Corresponds.lowerEq` now records
    `toMasterLower inputs.lower = lower`;
  - `toInputs` takes the endpoint package and builds the translated lower
    hypothesis; `toInputs_rightInverse`, `fromInputs_leftInverse`,
    `general_of_upper_67_same_as_master67`, and the smoke examples were updated
    accordingly.
- `GeneralImportSmoke.lean`:
  - now imports `GeneralHypothesisEquivalence67`;
  - exercises `defaultParams_at_67`, `LowerWithParams`, `Lower 67`,
    `GeneralIntegration.lower`, `inputs_lower33_bridge`, and the lower
    translation round trip.

### Verification

- Compiled under Lean 4.33.1 with no `sorry` or errors:
  - `GeneralLower.lean`;
  - `GeneralN.lean`;
  - `GeneralIntegration.lean`;
  - `GeneralSpecialization67.lean`;
  - `GeneralHypothesisEquivalence67.lean`;
  - `GeneralImportSmoke.lean`.
- Import smoke test passed.
- Axiom reports for `Erdos151.General.general`, `Inputs.lower_hn`,
  `general_of_upper`, `lower`, `through32_bridge`, `lower33_bridge`,
  `inputs_lower33_bridge`, `defaultParams_at_67`, `through32_at_67`,
  `lower33_at_67`, `general67`, `general_of_upper_67`, `toMasterLower`,
  `ofMasterLower`, both translation round trips, `toInputs_rightInverse`,
  `fromInputs_leftInverse`, and `general_of_upper_67_same_as_master67` use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- No executable `sorry`, `admit`, or `native_decide` in the general layer.
- `order67_lean/` was not modified.

## Local integration pass: structured `Inputs.local`

### New module: `GeneralLocal.lean`

- Added `Erdos151.GeneralLocal` with a parametric structured local
  hypothesis mirroring the lower integration:
  - `Obligations n := GeneralLower.Local (defaultParams n)` exposes the
    generalized local-density and comparison obligations;
  - `LocalWithParams P` packages `density : GeneralLower.Local P` together
    with `order67Local : n = 67 ? Erdos151.Order67.Master.Local`;
  - `Local n := LocalWithParams (defaultParams n)` is the order-indexed
    structured local hypothesis.
- Proved the exact order-67 specialization:
  - `toMasterLocal : Local 67 ? Master.Local`;
  - `ofMasterLocal` reconstructs a structured order-67 local hypothesis from
    a master catalogue and an explicit package of generalized local
    obligations;
  - round trips `toMasterLocal_ofMasterLocal` and
    `ofMasterLocal_toMasterLocal`;
  - `obligations_at_67` records the reduction of `Obligations 67` to
    `GeneralLower.Local factsParams67`.

### Updated consumers

- `GeneralN.lean`:
  - imports `GeneralLocal`;
  - `Inputs n.«local»` is now `GeneralLocal.Local n`;
  - `Inputs n.local28` now takes structured local data as its argument;
  - added `Inputs.local_obligations` projecting the generalized local
    obligations, and `general` now consumes both the structured local and
    lower fields.
- `GeneralIntegration.lean`:
  - imports `GeneralLocal`;
  - added `localData` projection from `Inputs n`;
  - updated `through32_bridge`, `lower33_bridge`, and
    `inputs_lower33_bridge` to consume structured `GeneralLocal.Local`
    hypotheses; `inputs_lower33_bridge` now reads the local hypothesis
    directly from `Inputs n`.
- `GeneralHypothesisEquivalence67.lean`:
  - `Corresponds.localEq` now records
    `GeneralLocal.toMasterLocal inputs.local = catalogues`;
  - `toInputs` takes the generalized local obligations in addition to the
    lower endpoint package and builds the translated local hypothesis via
    `GeneralLocal.ofMasterLocal`;
  - updated `local28Eq`, `toInputsCorresponds`, `toInputs_rightInverse`,
    `fromInputs_leftInverse`, `general_of_upper_67_same_as_master67`, and the
    smoke examples.
- `GeneralImportSmoke.lean`:
  - imports `GeneralLocal` and exercises `Local 67`, `GeneralLocal` round
    trips, `GeneralIntegration.localData`, `Inputs.local_obligations`, and
    the updated `inputs_lower33_bridge`.

### Verification

- Compiled under Lean 4.33.1 with no `sorry` or errors:
  - `GeneralLower.lean`;
  - `GeneralLocal.lean`;
  - `GeneralN.lean`;
  - `GeneralIntegration.lean`;
  - `GeneralSpecialization67.lean`;
  - `GeneralHypothesisEquivalence67.lean`;
  - `GeneralImportSmoke.lean`.
- Import smoke test passed.
- Axiom reports for the new local translations and all updated general,
  integration, specialization, and equivalence declarations use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- No executable `sorry`, `admit`, or `native_decide` in the general layer.
- `order67_lean/` was not modified.

## Local28 integration pass: structured `Inputs.local28`

### New module: `GeneralLocal28.lean`

- Added `Erdos151.GeneralLocal28` with a parametric structured late-region
  hypothesis mirroring the previous Lower and Local integrations:
  - generalized late-region obligation predicates `LateLedger`, `LateCensus`,
    and `LatePairs`, packaged as `Obligations n`;
  - `Local28WithParams P` extends `Obligations n` with
    `order67Local28 : n = 67 ? ? a, Master.Local28 a`;
  - `Local28 n := Local28WithParams (defaultParams n)` is the order-indexed
    structured late-region hypothesis.
- Added exact order-67 translations:
  - `toMasterLocal28` and `toMasterLocal28Family`;
  - `ofMasterLocal28`, reconstructing a structured order-67 late-region
    hypothesis from generalized obligations and a family of order-67 master
    late-region hypotheses;
  - round trips `toMasterLocal28_ofMasterLocal28` and
    `ofMasterLocal28_toMasterLocal28`.

### Updated consumers

- `GeneralN.lean`:
  - imports `GeneralLocal28`;
  - `Inputs n.local28` is now `GeneralLocal28.Local28 n`;
  - added `Inputs.local28_obligations`, and `general` now consumes all three
    structured fields `local`, `lower`, and `local28`.
- `GeneralIntegration.lean`:
  - imports `GeneralLocal28` and exports `local28Data` from `Inputs n`.
- `GeneralHypothesisEquivalence67.lean`:
  - `Corresponds.local28Eq` now records
    `GeneralLocal28.toMasterLocal28 inputs.local28 catalogues = local28`;
  - `toInputs` and `toInputsCorresponds` take the structured general
    late-region hypothesis together with its projection proof, as well as the
    generalized local/lower obligation packages;
  - updated `toInputs_rightInverse`, `fromInputs_leftInverse`,
    `general_of_upper_67_same_as_master67`, and the smoke examples.
- `GeneralImportSmoke.lean`:
  - imports `GeneralLocal28` and exercises `Inputs.local28_obligations`,
    `GeneralIntegration.local28Data`, and both `GeneralLocal28` round trips.

### Verification

- Compiled under Lean 4.33.1 with no `sorry` or errors:
  - `GeneralLower.lean`;
  - `GeneralLocal.lean`;
  - `GeneralLocal28.lean`;
  - `GeneralN.lean`;
  - `GeneralIntegration.lean`;
  - `GeneralSpecialization67.lean`;
  - `GeneralHypothesisEquivalence67.lean`;
  - `GeneralImportSmoke.lean`.
- Import smoke test passed.
- Axiom reports for all new late-region translations and updated general,
  integration, specialization, and equivalence declarations use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- No executable `sorry`, `admit`, or `native_decide` in the general layer.
- `order67_lean/` was not modified.

## High-degree threshold and support-bound correction pass

### Correction applied

- `GeneralContactEstimates.lean` now derives the high-degree threshold from the
  actual safe-set cap `H n - 1` instead of a fixed bare-degree threshold `6`:
  - `safeSetCap n := Erdos151.H n - 1`;
  - `highDegreeThreshold n := Erdos151.H n - 8`;
  - `highCountThreshold n := n - 2 * (safeSetCap n + 4)`;
  - `graphHigh G x` is now `highDegreeThreshold N <= graphBareDegree G x`.
  - `highDegreeThreshold_eq_safeSetCap_sub_seven` records the cap relation, and
    `graphHigh_iff_six_at_67` shows the criterion is `6 <= graphBareDegree G x`
    when `H 67 = 14` (matching the order-67 proof).
- `graphHistoric_clip` / `graphHistoric_clip_slack` now take the corrected
  high-degree condition `graphHigh G v` rather than the order-67-specific
  `9 <= graphBareDegree G v`; the bridge in `GeneralIntegration.lean` was
  updated to the threshold form.
- `GeneralLower.lean`:
  - `Bad` carries the degree cap `degreeCap n` and the actual safe-set cap
    `safeSetCap n` as separate fields.
  - The fixed `Local.supportBound` field was replaced by `witnessDegree`, the
    witness minimum-degree-eight obligation under `safeSetCap n`.
  - Added `active_not_high_of_cap`: under the safe-set cap `H n - 1`, active
    witness vertices have bare degree at most `H n - 9 < H n - 8`, hence are
    not high.
  - Added `supportSize_add_highCount_le`, deriving
    `supportSize G + graphHighCount G <= n` from active/high disjointness.
  - `facts` now derives `Facts.top` through these two lemmas instead of
    assuming the old fixed support bound.
  - `Fixed`, `Endpoints`, `through26`--`through32`, `fixed`, and `lower33`
    are parameterised by `highCountThreshold n` offsets instead of the fixed
    order-67 floor offsets; at `H 67 = 14` these are exactly
    `26, ..., 33` (`through_thresholds_at_67`).
- `GeneralLocal28.lean`: the late-region obligations now use `safeSetCap n`;
  `LatePairs` is the corrected support-bound obligation under that cap.
- `GeneralRecurrence.lean` and `GeneralN.lean`:
  - `highCountThreshold` and `Erdos151.General.h n` are aliases of the
    cap-derived `GeneralContactEstimates.highCountThreshold`.
  - `h_at_67` and the low/high endpoint specializations now explicitly take
    the order-67 Ramsey value `H 67 = 14`; `Erdos151.GeneralSpecialization67`
    records the corresponding `safeSetCap 67 = 13` and threshold `6` lemmas.
- `GeneralIntegration.lean` and `GeneralImportSmoke.lean` were updated to the
  new `highCountThreshold` and high-degree signatures.

### Verification

- Fresh clean compilation (Lean 4.33.1, fresh olean directory) of:
  `GeneralContactEstimates.lean`, `GeneralColourability.lean`,
  `GeneralAllowance.lean`, `GeneralLower.lean`, `GeneralRecurrence.lean`,
  `GeneralLocal.lean`, `GeneralLocal28.lean`, `GeneralN.lean`,
  `GeneralIntegration.lean`, `GeneralSpecialization67.lean`,
  `GeneralHypothesisEquivalence67.lean`, and `GeneralImportSmoke.lean`.
- Import smoke test passed via `GeneralImportSmoke.lean` and the
  `GeneralHypothesisEquivalence67.lean` order-67 master-olean check.
- Generated and checked `#print axioms` reports for all 345 public
  theorem/lemma declarations in the general layer: every report uses only
  `propext`, `Classical.choice`, and `Quot.sound` (or no axioms); no
  `sorryAx` report was produced.
- Comment-stripped scan of `General*.lean` found no executable `sorry`,
  `admit`, or `native_decide`.
- `order67_lean/` was not modified.

## Witness-degree discharge pass

### Parametric witness minimum-degree theorem

- `GeneralLower.lean` now imports `order67_lean.witness.Core` read-only and
  transports the order-67 witness-core minimum-degree theorem to arbitrary
  `SimpleGraph (Fin n)`:
  - `toOrderGraph` / `ofOrderGraph` convert between the general simple-graph
    presentation and the order-67 relation presentation on the same `Fin n`;
  - `orderMinimal_of_minimal` transports edge-minimal non-colourability;
  - `orderK4Free_of_witness` transports `K₄`-freeness using the already-proved
    `graphCliqueFour_false`;
  - `orderCount_eq_gcount` identifies the order-67 predicate count with
    `gcount`;
  - `witnessDegree` proves
    `8 ≤ graphDegree Q v` for every edge `Q.Adj v y` of a witness `Q` in a
    `K₄`-free host.
- `active_not_high_of_cap` no longer takes a witness-degree obligation; it uses
  `witnessDegree` directly and derives that active vertices are below
  `highDegreeThreshold n = H n - 8` under `safeSetCap n = H n - 1`.
- Removed the `Local.witnessDegree` field.  `facts` now consumes the proved
  theorem directly and derives `Facts.top` from `active_not_high_of_cap` and
  `supportSize_add_highCount_le`; no support/witness-degree obligation remains
  in `Local`.
- `GeneralImportSmoke.lean` now exercises `witnessDegree` and the fully
  discharged cap-to-support-bound implication.

### Verification

- Fresh clean compilation (Lean 4.33.1, fresh olean directory) of all twelve
  general-layer modules passed.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- Generated and checked `#print axioms` reports for all 346 public
  theorem/lemma declarations in the general layer: every report uses only
  `propext`, `Classical.choice`, and `Quot.sound` (or no axioms); no
  `sorryAx` report was produced.
- Comment-stripped scan of `General*.lean` found no executable `sorry`,
  `admit`, or `native_decide`.
- `order67_lean/` was not modified.

## Local density sub-obligation pass

### Discharged `exc_le` obligation

- `GeneralLower.lean` now proves the parametric excess comparison
  `exc_le : G.CliqueFree 4 → Witness G Q → exc Q ≤ exc (J G)` directly from
  the discharged `witnessDegree` theorem, without the local census:
  - `witness_sub_J` places every witness edge inside the marked active-support
    graph `J G`;
  - `support_J_iff_active` identifies the support of `J G` with `active G`;
  - `active_degree_J` proves the parametric analogue of `Lower33.minJ`
    (`8 ≤ graphDegree (J G) v` at every active vertex) using `witnessDegree`;
  - `exc_eq_sum` rewrites excess as a sum of per-vertex excess terms, and
    `exc_le` compares those terms vertexwise.
- Removed the `Local.excLe` field.  `facts` now uses `exc_le b.free w`
  directly to derive `Facts.bottom`; no excess-comparison field remains in
  `GeneralLower.Local`.

### Discharged small density lemmas in `GeneralLocal.lean`

- Added parametric versions of the small order-67 density ingredients from
  `order67_lean/lowerdensity/`, all without the full local census:
  - `GeneralLocal.exc_le`: the `GeneralLocal` presentation of the discharged
    excess comparison obligation;
  - `GeneralLocal.pathFloor`: the `LowerDensity.pathFloor` path-floor transfer
    from order floor `27`, rank bound `(26, 31, 18, 64, 102)`, and witness
    order at most `31` to `18 ≤ exc Q`, using `even_exc` and the rank bound;
  - `GeneralLocal.densityFloors`: the strictness/parity floor consequence
    `LowerDensity.floors`, deriving excess floors `14, 16, 18, 20` at orders
    `24, 28, 32, 36`;
  - exact order-67 specializations `pathFloor_at_67` and
    `densityFloors_at_67` with the order-67 constants `26, 31, 18, 64, 102`.
- The exact specialization `obligations_at_67 : Obligations 67 =
  GeneralLower.Local factsParams67` remains definitional (`rfl`), and the
  `GeneralLocal`/`Master.Local` round trips are unchanged.

### Updated smoke tests

- `GeneralImportSmoke.lean` now imports and exercises `GeneralLocal.exc_le`,
  `GeneralLocal.pathFloor`, `GeneralLocal.densityFloors`,
  `GeneralLocal.pathFloor_at_67`, and `GeneralLocal.obligations_at_67`.

### Verification

- Fresh compilation under Lean 4.33.1 of
  `GeneralLower.lean`, `GeneralLocal.lean`, `GeneralLocal28.lean`,
  `GeneralN.lean`, `GeneralIntegration.lean`,
  `GeneralSpecialization67.lean`, `GeneralHypothesisEquivalence67.lean`, and
  `GeneralImportSmoke.lean` succeeded with no errors or `sorry`.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- Generated and checked `#print axioms` reports for all 355 public
  theorem/lemma declarations in the general layer: every report uses only
  `propext`, `Classical.choice`, and `Quot.sound` (or no axioms); no
  `sorryAx` report was produced.
- Comment-stripped scan of `General*.lean` found no executable `sorry`,
  `admit`, or `native_decide`.
- `order67_lean/` was not modified.
## Debt and contact incidence identity correction pass

### Cap-corrected definitions

The general layer now parameterises the contact and width identities uniformly
by the actual safe-set cap `C = safeSetCap N = H N - 1`:

- `degreeCap N` is now the safe-set cap `C` itself; `capWidthCoeff N = 2*C - 8`
  and `widthBase N = (2*C - 8)*N` (as an integer, avoiding Nat-subtraction
  artefacts).
- `graphContactDebtAt G active v` is the **unclipped** cap expression
  `C - 8 - bareDegree` on active vertices (and `0` otherwise).
- `graphDebt G active` is definitionally the sum of `graphContactDebtAt G active`,
  hence both debt definitions use the same `C - 8 - b` formula.  The old fixed
  `5 - b` formula and the clipping at zero have been removed.
- `graphPureExcess G active v` is `0` on active vertices and
  `max 0 (degree - (C - 4))` on inactive vertices, i.e. the stated `X` term.
- `graphMarkedExcess G active = sum over active vertices of (markedDegree - 8)`
  is the stated full ambient marked excess `E`.
- Added `graphInducedExcess` and `graphCrossingMarks` together with
  `graphMarkedExcess_eq_induced_add_crossing : E = e + crossing`.  The crossing
  term is retained explicitly in every induced-excess form.
- `contactCoeffD N = C + 4` (was `N / 4 + 1`), and `contactRhs N =
  (N + 1) * (N - 2*C + 1)` (was the corresponding `N / 4` expression).
- `maxExcessPerVertex N = 4 = C - (C - 4)` and
  `maxDebtPerVertex N = max 0 (C - 8)` replace the old fixed `N / 4`-based
  and `5`-based capacities.
- The obsolete `N / 4`-based finite-base and tail arithmetic lemmas for
  `contactCoeffD`, `contactRhs`, and `maxExcessPerVertex` (which are not valid
  for a cap `C = H N - 1` not assumed to track `N / 4`) were replaced by
  cap-based statements and exact `N = 67` statements under `H 67 = 14`.

### Width incidence identity

- `WidthIncidence` now carries the cap-based mass identity
  `W + 2D <= E + (2C - 8)|active| + nonactiveWidthSum` and the nonactive bound
  `nonactiveWidthSum <= (2C - 8)(N - |active|) + 2X`.
- `width_contact_inequality` proves
  `W + 2D <= (2C - 8)N + E + 2X`.
- `WidthVertexData` now records the ambient marked degree and proves the local
  active bound `widthTerm <= (2C - 8) + (markedDegree - 8)` and the inactive
  bound `widthTerm <= (2C - 8) + 2*pureExcess`.
- Added the induced-excess forms
  `width_contact_inequality_of_vertices_induced` and
  `width_contact_inequality_of_vertices_induced_at_67`, which explicitly keep
  `E = e + crossing` and conclude with `e + crossing` (never dropping the
  crossing-mark term).
- The graph-level bridges `graph_width_contact_inequality`,
  `graph_width_contact_inequality_induced`,
  `graph_width_contact_inequality_at_67`, and
  `graph_width_contact_inequality_induced_at_67` expose the same identities;
  `GeneralIntegration.lean` exports the corresponding
  `graph_width_contact_bridge*` bridges.

### `N = 67` specializations

Under `H 67 = 14` (hence `C = 13`):

- `contactCoeffX 67 = 26`, `contactCoeffD 67 = 17`,
  `contactRhs 67 = 2856`, and `widthBase 67 = 1206`
  (`constants_at_67`, `width_base_at_67`).
- `contact_inequality_reduces` and `contact_inequality_at_67` recover
  `26 X + 17 D <= 2856`.
- `width_contact_inequality_reduces` and the induced variant recover
  `W + 2D <= 1206 + E + 2X` and `W + 2D <= 1206 + e + crossing + 2X`.
- `contactScalarFeasible_at_67_iff`, `contactPriceCertificate_at_67_iff`,
  `contact_inequality_of_scalar_at_67`, and the certificate/construction
  `_at_67` corollaries all take the explicit `H 67 = 14` hypothesis.
- `graphContactDebtAt_at_67` and `graphDebt_at_67` verify that the corrected
  `C - 8 - b` terms recover the order-67 `5 - b` debt when `C = 13`.

### Conditional obligations and structure updates

- The unclipped debt `C - 8 - b` is not unconditionally nonnegative.  Added the
  marked-degree lower bound `active_marked_ge_eight` (`8 <= graphMarkedDegree`
  on active vertices) to the contact certificate/construction/residual
  structures (`GraphContactData`, `ContactDualCertificate`,
  `ContactFloorFuelCertificate`, `ContactFloorFuelIncidence`,
  `GraphContactConstruction`, `GraphLocalPriceResidual`, and
  `GeneralLower.ContactSources`).  `graphContactDebtAt_nonneg` now takes the
  degree cap and this lower bound explicitly, and
  `GraphContactData.toContactScalarFeasible` consumes them; no false global
  nonnegativity claim remains.

### Updated consumers and smoke tests

- `GeneralLower.lean`: `ContactSources`, `ContactSources.ofConstruction`,
  `ContactInputs.toContactFloorFuelCertificate`, and the order-67 contact
  specializations were updated; `contact_inputs_inequality_at_67` takes
  `H 67 = 14`.
- `GeneralIntegration.lean`: all graph width/contact bridges were updated to
  the cap-based identities, including the explicit induced/crossing bridges;
  order-67 bridges take `H 67 = 14`.
- `GeneralSpecialization67.lean`: contact coefficient and width-base
  specializations take `H 67 = 14`.
- `GeneralImportSmoke.lean`: now exercises the cap debt formula,
  `graphDebt_at_67`, `graphContactDebtAt_at_67`, the `E = e + crossing`
  decomposition, the induced order-67 width inequality, and the
  `26 X + 17 D <= 2856` reduction.

### Verification

- Fresh compilation under Lean 4.33.1 of all affected modules
  (`GeneralAllowance`, `GeneralContactEstimates`, `GeneralRecurrence`,
  `GeneralColourability`, `GeneralLower`, `GeneralLocal`, `GeneralLocal28`,
  `GeneralN`, `GeneralIntegration`, `GeneralSpecialization67`,
  `GeneralHypothesisEquivalence67`, and `GeneralImportSmoke`) passed after the
  correction.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- All generated `#print axioms` reports use only `propext`,
  `Classical.choice`, and `Quot.sound` (or no axioms); no `sorryAx` report was
  produced.
- Comment-stripped scan of `General*.lean` found no executable `sorry`,
  `admit`, or `native_decide`.
- `order67_lean/` was not modified.
## No-obstruction derivation pass (`GeneralNoObstruction`)

### Parametric reduction and core reduction

- Added `GeneralNoObstruction.lean` with:
  - `ReductionOutput G F`: the parametric counterpart of the order-67
    reduction output (`Kâ‚„`-freeness, cap `safeSetCap n`, noncolourability,
    no-signing, completion, high-count monotonicity, and bare-edge
    monotonicity);
  - `reduction_exists`: for every `Kâ‚„`-free graph `G` capped at
    `safeSetCap n = H n - 1`, every capped noncolourable host reduces to some
    `F` with `ReductionOutput G F`.  The proof reuses the generic sign-trimming
    and gap-completion stages `Order67.Reduction.sign_until_stable` and
    `complete_gaps`, with no fixed order-67 cap or table constant;
  - `graphSafe_iff_reductionSafe`, `graphBare_iff_reductionBare`,
    `graphCap_iff_reductionCap`, `colourable_iff_reductionColourable`,
    `noSigning_iff_adapters`, `gcount_eq_reduction_count`, and
    `graphHighCount_mono` as the transport lemmas;
  - `dispatch`: the parametric version of `Master.dispatch`, splitting the
    high-count window `h, h+1, â€¦, h+6`;
  - `coreReduced` / `noObstruction`: the parametric counterpart of
    `Master.coreReduced` / `Master.noObstruction`, deriving
    `Erdos151.General.NoObstruction n` from
    `GeneralLocal.Local n`, `GeneralLower.Lower n`, and
    `GeneralLocal28.Local28 n` by reduction, the reduced endpoint,
    `lower33`, the late-region floor/upper bounds, `Facts`, `Completed` links,
    and `StageData`.
- Added explicit connection theorems:
  - `core_stage_contact_estimate`: the stage data built by the core proof
    carries the corrected cap-based contact estimate;
  - `core_stage_allowance_bound`: the same stage data carries the parametric
    allowance bound;
  - `core_hasHighCount`: a core high-count lower bound is the recurrence
    `HasHighCount` condition;
  - `coreReduced_with_recurrence`: bundles derived `NoObstruction n` with the
    deletion-recurrence eventual colourable-remainder theorem.

### Structured input extensions

- `GeneralLower.lean`:
  - added `ReducedEndpoint n := âˆ€ {G}, Bad G â†’ NoSigning G â†’ Complete G â†’
    graphHighCount G â‰¤ highCountThreshold n - 8 â†’ False`;
  - added `Endpoints.endpoint : ReducedEndpoint n`;
  - added the seven parametric dispatch exclusion fields
    `Endpoints.excludeHigh0` through `Endpoints.excludeHigh6`, each consuming
    `StageData (P := P) L`, `OrderFloor G (P.orderFloor + 1)`, and the exact
    high-count equality at offsets `0` through `6` above
    `highCountThreshold n`;
  - all exclusions receive the `Facts`, contact estimate, and allowance
    estimate packaged in `StageData`.
- `GeneralLocal28.lean`:
  - added `LateFloor n` (the one-step late-region witness order floor above
    `defaultParams n`'s order floor after `lower33`) and `LateUpper n`
    (`graphHighCount G â‰¤ highCountThreshold n + 6`, mirroring `high39`);
  - added `Obligations.floor` and `Obligations.upper`;
  - updated `ofMasterLocal28` and preserved the round-trip lemmas.

### Consumers and `N = 67` specialization

- `GeneralN.lean`:
  - removed the explicit `exclusion : NoObstruction n` field from `Inputs n`;
  - added `Inputs.noObstruction` deriving `NoObstruction n` from
    `inputs.Â«localÂ»`, `inputs.lower`, and `inputs.local28` via
    `GeneralNoObstruction.coreReduced`;
  - updated `general` to use `inputs.noObstruction`.
- `GeneralIntegration.lean`:
  - `noObstruction` now calls `Erdos151.General.Inputs.noObstruction`;
  - re-exported `reduction_exists` and `coreReduced`;
  - updated `general_of_upper` and module documentation; no `sorry` remains.
- `GeneralSpecialization67.lean`:
  - added `core_bounds_at_67`: when `H 67 = 14`, the reduced endpoint bound is
    `25`, the dispatch upper end is `39`, and the late floor is `28`;
  - added `noObstruction67` from `Inputs 67`.
- `GeneralHypothesisEquivalence67.lean`:
  - `Corresponds.exclusionEq` now records equality of the derived
    `Inputs.noObstruction` with the order-67 exclusion obtained from
    `Master.master67` (proof irrelevance);
  - `toInputs` no longer supplies an `exclusion` field;
  - updated `toInputs_rightInverse` for the four-field `Inputs n`.
- `GeneralImportSmoke.lean`:
  - exercises `Inputs.noObstruction`, `GeneralIntegration.noObstruction`,
    `GeneralNoObstruction.coreReduced`, `reduction_exists`,
    `core_stage_contact_estimate`, `core_bounds_at_67`, and
    `noObstruction67`.

### Verification

- Clean compilation under Lean 4.33.1 of all general-layer modules including
  `GeneralNoObstruction.lean`, from a fresh olean directory with only the
  order-67 master hierarchy, Mathlib, and dependencies on `LEAN_PATH`.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- Axiom reports for all new and updated declarations checked to use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Comment-stripped scan found no executable `sorry`, `admit`, or
  `native_decide` in the general layer.
- `order67_lean/` was not modified.



## Witness-union accounting, unified late bound, and cap-derived allowance

### Work item 1: Bind contact accounting to the witness union

- `GeneralLower.ContactSources` now carries
  `active_eq : active = GeneralLower.active G`, requiring its support to
  agree with the union of all witness supports.
- Added `ContactSources.active_eq_active`, `ContactSources.active_iff`,
  `ContactSources.pureExcess_sum_congr`, and
  `ContactSources.contactDebt_sum_congr`.
- `ContactSources.ofConstruction` and `ContactSources.ofResiduals` take the
  agreement proof explicitly.
- `ContactInputs.toContactFloorFuelCertificate`,
  `GeneralLower.contact_inputs_inequality`, the order-67 specialization,
  `StageData.contact_estimate`,
  `GeneralNoObstruction.core_stage_contact_estimate`, and the smoke tests now
  all use the same support `GeneralLower.active G`.

### Work item 2: Unify the late floor and upper bound

- `GeneralContactEstimates.individualWitnessFloor N = 2 * safeSetCap N + 2`,
  with exact order-67 value `28` under `H 67 = 14`
  (`individualWitnessFloor_at_67`).
- `GeneralLocal28.lateFloorOrder n = max (orderFloor + 1) (2 * C + 2)`.
  `LateFloor.individual` recovers the individual witness floor `2C + 2`;
  `LateFloor.shift` recovers the one-step floor needed by dispatch; at order
  67 both are `28` (`lateFloorOrder_at_67`).
- Removed the separate `LateUpper` field from `Obligations`.
  `highCount_le_sub_individualFloor` proves
  `highCount G <= n - (2C + 2)` directly from the support bound, and
  `lateUpper_of_individualFloor` derives `highCount G <= h(n) + 6`.
  `Obligations.upper` preserves the projection name as a derived theorem
  taking an explicit witness.
- `GeneralNoObstruction.coreReduced` now derives the late upper bound from
  the unified floor and the witness supplied by
  `Local.noncolourableWitness`; `GeneralSpecialization67.core_bounds_at_67`
  records the `28` endpoint.

### Work item 3: Correct the allowance parameters

- `GeneralAllowance.lean` now derives every parameter from the actual
  safe-set cap `C = safeSetCap N = H N - 1` and the live-deletion walk:
  `activeBase = 2C + 1`, `denominatorOffset = 2C + 2`,
  `baseAllowance = C - 8`, `slackIncrement = C`,
  `maxDeletionDepth = C - 3`, `liveSupportReserve = 2C + 17`,
  `maxDebt = (C - 8)(2C + 17)`, `massConstant = 4((C - 8)N - 1)`,
  `deletionDepthBase = 2C - 8`, `payPerDeletion = 2(2C - 8)`,
  `widthScale = 2 * 8`, `cutoffHigh = 4(2C + 1) - 1`,
  `cutoffLow = 2(2C + 1) + 3`.
- Replaced the fixed cap-13 table and tail with the cap-and-walk floor
  `comparisonFloor N m = (C - 8) * (m + maxDeletionDepth N)` for `m < N`.
- Replaced the fixed ten-step cutoff condition `k <= 9` by
  `k < maxDeletionDepth N` in `AllowanceBound` and all bridges.
- Proved the recurrence bound `allowance_upper` and the allowance inequality
  `allowance_bound` analytically for every `N` with `13 <= safeSetCap N`.
  The quotient in one deletion step is bounded by
  `quotientCap N = floor(3C / 2)`, which closes the induction without a
  finite order-67 table. Callers expose the cap condition explicitly through
  `allowanceBound`, `StageData.allowance_estimate`, and the integration
  bridge.
- Updated `GeneralContactEstimates.contactCoeffX` from `2 * (N / 5)` to
  `2 * C` (still `26` at order 67), updated obsolete `N / 5` derivative
  lemmas to cap-monotonicity statements, and changed
  `GeneralRecurrence.baseOrder` from `n / 5` to `safeSetCap n`.
- All `N = 67, ..., 75` allowance specializations are retained as corollaries
  of the uniform theorem under explicit `H N = 14` hypotheses; order-67
  constants remain `27, 28, 13, 5, 10, 215, 1336, 36, 16, 107, 57, 18`
  (`allowance_constants_at_67`).

### Verification

- Fresh clean compilation under Lean 4.33.1 of all thirteen general-layer
  modules (`GeneralContactEstimates`, `GeneralAllowance`,
  `GeneralRecurrence`, `GeneralColourability`, `GeneralLower`,
  `GeneralLocal`, `GeneralLocal28`, `GeneralNoObstruction`, `GeneralN`,
  `GeneralIntegration`, `GeneralSpecialization67`,
  `GeneralHypothesisEquivalence67`, `GeneralImportSmoke`) from a fresh olean
  directory succeeded.
- Import smoke test passed via `GeneralImportSmoke.lean`, including the new
  active-support, witness-floor, late-upper, and N=67 bound checks.
- Axiom reports for the updated allowance, contact, late-bound, exclusion,
  integration, specialization, and equivalence declarations depend only on
  `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears.
- Comment-stripped scan of `General*.lean` found no executable `sorry`,
  `admit`, or `native_decide`.
- `order67_lean/` was not modified.

## Local strictness/parity sub-obligation pass

### Discharged strictness/parity transfer in `GeneralLocal.lean`

- Added the parametric active-support order identity
  `GeneralLocal.order_J : order (J G) = supportSize G`.
- Generalized `LowerDensity.fourteen` as
  `GeneralLocal.individual14`: from the order floor `27` and strict density
  on every witness (`order Q < 2 * exc Q`), derive `14 ≤ exc Q` using
  `GeneralLocal.densityFloors`.
- Generalized the `Lower33.atLeast18` / `LowerDensity.atLeast18`
  strictness/parity transfer as `GeneralLocal.atLeast18`: under the order
  floor `27`, the comparison rank bound `(26, 31, 18, 64, 102)`, an explicit
  witness, and strict density on `J G`, derive `18 ≤ exc (J G)` by combining
  `densityFloors` on `J G`, `exc_le`, `pathFloor`, and `even_exc`.
- Added exact order-67 specializations `individual14_at_67` and
  `atLeast18_at_67` with the same constants; the definitional equality
  `Obligations 67 = GeneralLower.Local factsParams67` is unchanged.
- The remaining local/census obligations stay explicit parameters; no new
  axiom or `sorry` was introduced.

### Updated smoke tests and verification

- `GeneralImportSmoke.lean` now exercises `order_J`, `individual14`,
  `atLeast18`, `individual14_at_67`, and `atLeast18_at_67`.
- Fresh compilation under Lean 4.33.1 of `GeneralLocal.lean` and all
  affected downstream modules (`GeneralLocal28`, `GeneralNoObstruction`,
  `GeneralN`, `GeneralIntegration`, `GeneralSpecialization67`,
  `GeneralHypothesisEquivalence67`, and `GeneralImportSmoke`) succeeded.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- Axiom reports for the new declarations depend only on `propext`,
  `Classical.choice`, and `Quot.sound`; no `sorryAx` appears.
- Comment-stripped scan of the updated general modules found no executable
  `sorry`, `admit`, or `native_decide`.
- `order67_lean/` was not modified.
## Local individual-witness excess-floor pass

### Discharged individual-witness bound in `GeneralLocal.lean`

- Inspected `order67_lean/lowerdensity/Main.lean` (`individual18`) and the
  related strictness/density modules.
- Added the parametric `GeneralLocal.LargeTests G` hypothesis, the analogue
  of the upstream large-witness price-test obligation: on witnesses with
  order at least `32` and excess at most `16`, strict density is available.
- Added `GeneralLocal.individual18`: under the order floor `27`, the
  comparison rank bound `(26, 31, 18, 64, 102)`, and `LargeTests G`, every
  witness satisfies `18 ≤ exc Q`.
  - Small witnesses (`order Q ≤ 31`) use `GeneralLocal.pathFloor`.
  - Large witnesses use the strictness test together with
    `GeneralLocal.densityFloors`; when the excess is already larger than
    `16`, parity (`even_exc`) gives the same floor.
- Added the exact order-67 specialization `individual18_at_67` with the same
  constants `26, 31, 18, 64, 102`.
- The proof remains conditional on `LargeTests`; no local census is assumed
  globally and no new `sorry` or axiom was introduced.

### Updated smoke tests and verification

- `GeneralImportSmoke.lean` now exercises `LargeTests` through
  `individual18` and `individual18_at_67`.
- Fresh compilation under Lean 4.33.1 of `GeneralLocal.lean` and all
  affected downstream modules (`GeneralLocal28`, `GeneralNoObstruction`,
  `GeneralN`, `GeneralIntegration`, `GeneralSpecialization67`,
  `GeneralHypothesisEquivalence67`, and `GeneralImportSmoke`) succeeded.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- Axiom reports for `individual18`, `individual18_at_67`, `LargeTests`, and
  the prior density lemmas depend only on `propext`, `Classical.choice`, and
  `Quot.sound`; no `sorryAx` appears.
- Comment-stripped scan of the updated general modules found no executable
  `sorry`, `admit`, or `native_decide`.
- `order67_lean/` was not modified.

## Parametric strictness, individual, weak-price, and proper-gain pass

### Parametric price-test interface and four density/price obligations

- Inspected the order-67 sources:
  - `order67_lean/lowerdensity/Density.lean` for `individual` and `strict`;
  - `order67_lean/lowerdensity/Main.lean` and `lowerdensity/Prices.lean` for
    `weakPrice`, `LocalTests`/`PriceTests`, and the `individual18` price-test
    flow;
  - `order67_lean/master/Lower.lean` and `master/LiveGain.lean` for the
    `proper_gain` usage in `facts`.
- Added the conditional price-test interface in `GeneralLocal.lean`:
  - `GeneralLocal.PriceTests Q` records the order-67 local-price
    consequences used by strictness: the weak numeric inequality
    `760 * order Q ≤ 1524 * exc Q` and the small-order non-equality
    `order Q ≠ 2 * exc Q` for `order Q ≤ 37`;
  - `GeneralLocal.LocalTests G` requires `PriceTests` on every witness;
  - `GeneralLocal.WeakPrice G`, `GeneralLocal.NoEquality G`,
    `GeneralLocal.Strict G`, and `GeneralLocal.ProperGain G` expose the
    corresponding global obligations explicitly.
  These fields keep the unformalized general local price census conditional;
  no global axiom or `sorry` is introduced.
- Added the four parametric transfers in `GeneralLocal.lean`:
  - `GeneralLocal.weakPrice`: local price tests at a witness yield the weak
    price inequality;
  - `GeneralLocal.individual`: at a witness of order at most `37`, the weak
    price inequality plus the small-order non-equality yields
    `order Q < 2 * exc Q`;
  - `GeneralLocal.strict`: support size at most `37` plus `LocalTests G`
    yields `Strict G` on every witness, using `individual` and
    `Witness.order_le_supportSize`;
  - `GeneralLocal.proper_gain`: an individual witness below the active
    support size gains `8` on `J G` from `ProperGain G`.
  - Added companion projections `localTests_weakPrice` and
    `localTests_noEquality`, and `properGain_of_local` connecting
    `GeneralLower.Local.omittedGain` to `ProperGain`.
  - Added the integration corollaries `individual14_of_localTests` and
    `individual18_of_localTests`, connecting the new price interface to the
    already-parametric `individual14` and `individual18` transfers (and hence
    to `exc_le`, `pathFloor`, `densityFloors`, `atLeast18`, and `order_J`).
- Added exact order-67 specializations for all four:
  - `GeneralLocal.weakPrice_at_67`;
  - `GeneralLocal.individual_at_67`;
  - `GeneralLocal.strict_at_67`;
  - `GeneralLocal.proper_gain_at_67`.

### Updated smoke tests

- `GeneralImportSmoke.lean` now exercises `weakPrice`, `individual`,
  `strict`, `proper_gain`, all four `_at_67` specializations,
  `individual14_of_localTests`, `individual18_of_localTests`, and
  `properGain_of_local`.

### Verification

- Compiled under Lean 4.33.1 from a fresh olean directory with the general
  layer rebuilt from source in dependency order: all modules through
  `GeneralImportSmoke.lean` passed.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- Axiom reports for the new declarations use only `propext`,
  `Classical.choice`, and `Quot.sound`; no `sorryAx` appears.
- Comment-stripped scan of the updated general modules found no executable
  `sorry`, `admit`, or `native_decide`.
- `order67_lean/` was not modified.


## Remaining Local sub-obligations pass

### Inspected order-67 sources

- `order67_lean/lowerdensity/Density.lean` and `Transfer.lean` for spanning,
  deletion, live transfer, individual-excess, and crossing transfers.
- `order67_lean/lowerdensity/Main.lean` for `span24`, `delete24`,
  `skipDirect`, `original`, and `Tables.*`.
- `order67_lean/lowerdensity/Cut.lean` for `cutEight`, `crossingCharge`, and
  `crossingGain`; `Arrows.lean`, `Ring.lean`, `Count.lean`, `Shade.lean`,
  `FeedDefs.lean`, `Feed.lean`, `Orientation.lean`, and `Links.lean` for the
  ring/shading/feed and table layers.
- `order67_lean/master/Lower.lean` and `LiveGain.lean` for the `proper_gain`
  and live-transfer usage.

### New parametric infrastructure in `GeneralLocal.lean`

- Graph/restriction layer:
  - `Sub`, `graphDegree_mono`, `support`, `order_support_eq`,
    `supportSize_eq_gcount_active`, `support_iff_degree_pos`, `Supported`,
    `restrictGraph`, `inherited`, `sub_inherited_iff`,
    `graphColourable_mono`, `noncolourable_inherited_of_witness`.
  - `live`, `liveJ`, `liveOrder`, `liveInside`, `support_liveJ_iff`,
    `terminal_iff_hit`, `colourable_compl_iff_hit`.
  - `InheritedWitness` and `WitnessExistence` expose the remaining
    restricted/noncolourable witness-existence obligations explicitly.
- Ambient sums and crossing layer:
  - `total`, `keep`, `total_congr`, `total_le`, `total_add`, `total_sub`,
    `total_mul`, `transpose`, `total_keep`, `total_indicator`, `take_out`,
    `weight`, `sum_weight`, `into`, `mass`, `MinEight`, `twice_mono`.
  - `crossingCharge` is proved from `sum_weight` and vertexwise degree
    disjointness.
  - `CutEight` packages the explicit cut-eight obligation; `cutEight` and
    `crossingGain` are derived conditionally on it.
- Spanning and deletion transfers:
  - `Individual14`, `support_eq`, `span`, `deleteActive`, `span24`,
    `delete24`, `skipMiddle`, `skipDirect`, `transfer`, `smallExcess`.
  - These compose the already-parametric `proper_gain`, `individual14`,
    `individual18`, `pathFloor`, `exc_le`, and `RankBound` interfaces.
- Live-deletion transfers:
  - `live_degree`, `liveGain`, `liveSpan`, `deleteLive`,
    `liveAlternatives`, `liveTransfer`, `liveWeak`.
- Ring, shading, and feeder layer:
  - `Arrows` with `turn`, `banStar`, `four_ne`, `next_ne`, `three_ne`, and
    `closed_size`; `Ring`, `Ring.unique`, and `ring`.
  - `Shade` with `pos`, `unique`, `rule`, `mono`, `paints`; `paint`,
    `paint_root`, `paint_inv`, `paint_adj`, `paint_rule`, `on_ring`,
    `shade_next`, and `unshaded`.
  - `Feeds`, `Paid`, `Feeds.pos`, `Feeds.tail`, `Feeds.unique`, `paid_le`,
    and `pay`.
  - `ring_count` is stated conditionally from the explicit `RingCountBound`
    oblique cut-counting obligation; `edges`, `triangles`,
    `OrientationAtEquality`, and `orientation` provide the orientation
    interface conditionally.
- Main packaged results:
  - `Tables` packages the local price-test census in its explicit `testData`
    field; `Tables.tests`, `Tables.localTests`, `Tables.density`,
    `Tables.live`, `Tables.original`, and `original` are proved from it
    together with the earlier density and live-transfer lemmas.
- Exact `N = 67` specializations were added for all listed families and for
  the key `Arrows`, `Shade`, `Feeds`, `Ring`, `Tables`, and `original`
  declarations.

### Updated smoke tests

- `GeneralImportSmoke.lean` now exercises `span`, `span_at_67`, `liveInside`,
  `liveInside_at_67`, `liveAlternatives`, `crossingCharge_at_67`,
  `ring_at_67`, `orientation_at_67`, `shade_next_at_67`,
  `Feeds.pos_at_67`, `Tables.density_at_67`, and `original_at_67`.

### Verification

- Compiled under Lean 4.33.1 from the fresh olean directory
  `.local/general-local-price-olean`: `GeneralLocal`, `GeneralLocal28`,
  `GeneralNoObstruction`, `GeneralN`, `GeneralIntegration`,
  `GeneralSpecialization67`, `GeneralHypothesisEquivalence67`, and
  `GeneralImportSmoke` all passed without errors or warnings in the new code.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- Axiom reports for the new parametric declarations and their order-67
  specializations use only `propext`, `Classical.choice`, and `Quot.sound`;
  no `sorryAx` appears.
- Comment-stripped scan of `General*.lean` found no executable `sorry`,
  `admit`, or `native_decide`.
- `order67_lean/` was not modified.

## Complete `Local28` late-region parameterisation pass

### Inspected order-67 sources

- `order67_lean/master/LateLedger.lean`, `LateFinal.lean`, `LatePass.lean`,
  `LateLimits.lean`, `LateGuards.lean`, `LateTicket.lean`, `LateJoint.lean`,
  `LateBare.lean` for the score-ledger and link-audit layer;
- `order67_lean/master/LateRegion.lean`, `LateRegionTests.lean`,
  `LateCaps.lean`, `LateCores.lean`, `LateSaturate.lean`, `LatePanel.lean`,
  `LateChallenge.lean`, `LateCap.lean`, `LateMax.lean`, `LateBounds.lean` for
  the fourteen-set census and catalogue encodings;
- `order67_lean/master/LateMatching.lean`, `LateQuad.lean`, `LateTrial.lean`,
  `LatePlan.lean`, `LateTree.lean` for two-bare matching and pair projections;
- `order67_lean/master/LatePlaces.lean`, `LateInputs.lean`,
  `LateLocal.lean`, `LateScreen.lean`, `LateUpper.lean`, `PathWindow.lean`,
  `Local.lean` for large-pivot placement and late-window bounds;
- `order67_lean/master/Core.lean`, `Reduced.lean`, `Endpoint.lean`,
  `Master.lean` for the late-region consumption path
  `chartInputs` -> `order28` -> `Local28`.

### New `GeneralLocal28` parametric families

All new declarations live in `GeneralLocal28.lean`; the order-67 files were
left untouched.

- **Cap-derived constants and discharged basic obligations**
  - `lateRegionSize n = safeSetCap n + 1`,
    `lateRegionCap n = safeSetCap n - 6`,
    `lateDeepCap n = safeSetCap n - 5`,
    `lateLinkMin = 8`,
    `lateLinkMax n = safeSetCap n - 1`,
    `lateScoreLimit n = lateFloorOrder n`.
  - `gcount_le_card` bounds every vertex predicate count by `n`.
  - `lateLedger_all`, `lateCensus_all`, and `latePairs_all` discharge the
    pre-existing `LateLedger`, `LateCensus`, and `LatePairs` obligations
    parametrically.  `latePairs_all` uses the corrected cap incidence
    `active_not_high_of_cap` and `supportSize_add_highCount_le`.
  - `obligationsOfFloor : LateFloor n -> Obligations n` reduces the structured
    late-region package to the unified late floor alone; `obligationsOfFloor_at_67`
    is the exact specialization.

- **Late ledger score tests**
  - Added `LateTicket`, `LateLimit`, `latePublish`, `lateSeen`,
    `lateSmallOK`, `latePass`, `LateLedgerRows`, and `lateLocalOK`.
  - Proved projections `lateLocalOK.small`, `.one`, `.two`, `.three`, and
    `.covered`.
  - Added `LateLedgerTests n`, whose `audit` covers the cap-derived link
    window `lateLinkMin <= d <= lateLinkMax n` (at order 67 this is `8..12`),
    with proofs `LateLedgerTests.local`, `.publish_small`, `.publish_one`,
    `.publish_two`, `.publish_three`, and `.covered`.

- **Late census completeness and region caps**
  - Added graph-level region primitives `LateBareFree`, `LateNoTriangle`,
    `LateRegionSafeCap`, `lateAdd`, `lateDiff`, `lateErase`,
    `lateBareEdges`, with subset/count/monotonicity lemmas
    `LateBareFree.mono`, `graphSafe_subset`, `LateRegionSafeCap.mono`,
    `LateRegionSafeCap.ofGraphCap`, `LateRegionSafeCap.position`,
    `lateDiff_split`, `lateAdded`, `lateErase_count`,
    `lateErase_count_two`, `lateBareEdges_mono`,
    `lateBareEdges_eq_zero_of_bareFree`,
    `lateBareFree_of_bareEdges_eq_zero`, and `lateBareEdges_erase_lt`.
  - Generalized the `Region14.missing` bound as `late_missing` and
    `LateFifteen.missing`.
  - Added `LateTrial`, `LatePair`, `LatePanel`, `LatePanelExcluded`,
    `LateFifteen`, `LateFourteen`, `LateRegionCaps`, and `LateCensusData`.
  - Proved `catalogue_of_census`, `LateCensusData.fourteen`,
    `LateCensusData.fifteen_exclusion`, `finalCaps`, and `fromTests`.

- **Late pair projections**
  - Added `LateJointlyBare`, `LateMatching`, `lateEraseTwo`,
    `LateProjection`, `LateDouble`, `LateDisjointCase`, and
    `LatePairCensus`.
  - Proved `lateAfter`, `lateMatching`, `lateTurn`, `lateProject`, and
    `disjoint_of_census`.
  - The two-bare matching argument and the projection size/cleanliness/cap
    transfer are proved parametrically; the finite four-projection census
    itself remains the explicit `LatePairCensus n` field.

- **Large pivot placements**
  - Added `lateResidual`, `LatePivotWindow`, `LatePivotPlacement`, and
    `LateLargePivots`.
  - The cap-derived pivot window specializes at `C = 13` to the three
    order-67 alternatives `(18,9,8)`, `(19,10,8)`, `(19,9,9)`
    (`latePivotWindow_at_67`).
  - Proved `LatePivotWindow.degree` (degree at least `lateRegionCap n + 2`),
    `LatePivotWindow.residual_pos` under `13 <= safeSetCap n`,
    `LatePivotPlacement.degree`, `lateLargePivots_of_cap`, and the exact
    order-67 specialization `lateLargePivots_at_67`.

- **Late floor/upper and score/width transfers**
  - Added `LateScoreBound := LateFloor`, its conversions `LateFloor.toScore`
    and `LateScoreBound.toFloor`, and the pointwise transfer
    `LateScoreBound.order_le` (`lateFloorOrder n <= order Q`).
  - Added `lateWidth_bound` and `lateWidth_bound_induced` from the corrected
    cap-based graph width-contact identity, keeping the crossing term
    explicit in the induced form.
  - Added exact order-67 transfers `LateFloor.order_at_67 : ... -> OrderFloor G 28`,
    `lateUpper_at_67 : ... -> graphHighCount G <= 39`,
    `LateScoreBound.order_le_at_67`, `lateWidth_bound_at_67`,
    `lateWidth_bound_induced_at_67`, `lateWidthCoeff_at_67` (`18`), and
    `lateWidthBase_at_67` (`1206`).

- **Exact `N = 67` specializations**
  - Added `_at_67` forms for all new parametric theorem families, including
    the constant checks `lateRegionSize_at_67` (`14`),
    `lateRegionCap_at_67` (`7`), `lateDeepCap_at_67` (`8`),
    `lateLinkMax_at_67` (`12`), and `lateScoreLimit_at_67` (`28`), plus
    `latePairs_at_67`, `gcount_le_card_at_67`, `lateDiff_split_at_67`,
    `lateAdded_at_67`, `lateErase_count_at_67`, `lateErase_count_two_at_67`,
    `lateBareEdges_mono_at_67`, `late_missing_at_67`, `lateAfter_at_67`,
    `lateMatching_at_67`, `lateTurn_at_67`, `lateProject_at_67`,
    `catalogue_of_census_at_67`, `LateCensusData.fourteen_at_67`,
    `finalCaps_at_67`, `fromTests_at_67`, `LateFifteen.missing_at_67`,
    `LatePivotWindow.degree_at_67`, `LatePivotWindow.residual_pos_at_67`,
    `LatePivotPlacement.degree_at_67`, `obligationsOfFloor_at_67`, and the
    ledger-test at-67 projections.

### Smoke tests and verification

- `GeneralImportSmoke.lean` now exercises the discharged late ledger/census/pair
  obligations, `obligationsOfFloor`, the cap-derived at-67 constants, the
  count/erase identities, bare-edge monotonicity and missing bound, late
  after/matching/projection, ledger audit projections, census/catalogue/region
  caps, large-pivot placement, width bounds, and the exact `28`/`39` late
  floor/upper specializations.
- Fresh compilation under Lean 4.33.1 from the olean directory
  `.local/general-late28-olean` succeeded for `GeneralContactEstimates`,
  `GeneralAllowance`, `GeneralRecurrence`, `GeneralColourability`,
  `GeneralLower`, `GeneralLocal`, `GeneralLocal28`, `GeneralNoObstruction`,
  `GeneralN`, `GeneralIntegration`, `GeneralSpecialization67`,
  `GeneralHypothesisEquivalence67`, and `GeneralImportSmoke`.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- `#print axioms` reports for all declarations in `GeneralLocal28` use only
  `propext`, `Classical.choice`, and `Quot.sound` (or no axioms); no
  `sorryAx` appears.
- Comment-stripped scan found no executable `sorry`, `admit`, or
  `native_decide` in the updated general modules.
- `order67_lean/` was not modified.

### Remaining genuinely open obligations

- `LateFloor n` (the unified `2C + 2` late witness order floor) remains the
  single explicit floor obligation; `LateUpper` is derived from it plus a
  witness and the support bound.
- The concrete finite ledgers/censuses are exposed as explicit data fields
  (`LateLedgerTests`, `LateCensusData`, `LatePairCensus`) rather than proved
  unconditionally for arbitrary `n`; the order-67 specializations remain
  available through `order67Local28` and the `Master.Local28` translation
  round trips.

## Remaining Obligations Discharge Pass (Local, Lower, Local28)

### Inspected order-67 sources

- `order67_lean/reduction/Finite.lean` (`noncolourable_iff_witness`,
  `exists_minimal`, ordered-pair minimisation).
- `order67_lean/witness/Restriction.lean` (`noncolourable_inherited_iff`,
  `surviving_iff`, `Supported`).
- `order67_lean/witness/SmallLink.lean` (`split_of_le_seven`,
  `extend_independent`, `move_middle`).
- `order67_lean/lowerdensity/Cut.lean` (`cutEight`, `Crossing.join`,
  `Crossing.extend`, `Crossing.shore`).
- `order67_lean/lowerdensity/Double.lean`, `Arrows.lean`, `Ring.lean`,
  `Feed.lean`, `Count.lean` (`ring_count`, `square_bound`, paid ring count).
- `order67_lean/master/Lower.lean` and `order67_lean/lowerdensity/Main.lean`
  (`facts`, `contact_inputs`, `pathFloor`, `skipMiddle`, and the
  `LocalTests`/`LargeTests`/`proper_gain` transfer usage).
- `order67_lean/master/Local.lean`, `LateLedger.lean`, `LateRegion.lean`,
  `LateFinal.lean`, `Core.lean` for the catalogue/late-region interfaces.

### Discharged witness-existence and restricted witness obligations

- `GeneralLower.noncolourable_iff_witness` was proved for arbitrary ambient
  order `n` by transporting the order-67 finite-minimisation theorem through
  the relation presentation `toOrderGraph`/`ofOrderGraph`:
  `¬ Colourable G ↔ ∃ Q, Witness G Q`.
- Removed the `Local.noncolourableWitness` field from
  `GeneralLower.Local`; `facts` and the general exclusion path now consume
  the proved theorem directly.
- `GeneralLocal.noncolourable_inherited_iff` was proved:
  `¬ GraphColourable (inherited G S) ↔ ∃ Q, Witness G Q ∧ Supported Q S`.
- Consequently `GeneralLocal.inheritedWitness_all` and
  `GeneralLocal.witnessExistence_all` discharge `InheritedWitness G` and
  `WitnessExistence G` unconditionally for every finite graph.
- `terminal_iff_hit`, `colourable_compl_iff_hit`, the deletion/spanning
  transfer family (`deleteActive`, `delete24`, `smallExcess`, `deleteLive`,
  `liveTransfer`, `liveWeak`, `Tables.live`, `transfer`, `skipDirect`,
  `skipMiddle`, `original`, `Tables.original`) and their order-67
  specializations no longer take `InheritedWitness` or `WitnessExistence`
  hypotheses; `skipMiddle` now takes non-colourability directly.

### Discharged cut-eight obligation

- Ported the generic finite splitting lemma
  (`CutAux.split_of_le_seven`) and the order-67 crossing-cut argument
  (`CutAux.conflict`, `extend`, `shore`, `join`, `cutEight_of_free`) to an
  arbitrary `Fin n`, using `gcount` and the existing total-weight/`mass`
  machinery.
- Proved `GeneralLocal.cutEight_free` directly from `G.CliqueFree 4` and a
  witness, and `GeneralLocal.cutEight_all : G.CliqueFree 4 → CutEight G`.
- Removed the `CutEight G` hypothesis from `crossingGain`, `liveGain`,
  `liveSpan`, `deleteLive`, `liveAlternatives`, `liveTransfer`, `liveWeak`,
  `Tables.live`, and their exact `N = 67` specializations.
- Added `cutEight_free_at_67`.

### Discharged ring-count bound

- Ported the order-67 `LowerDensity.ring_count` counting proof to
  `GeneralLocal.ringCountBound_all`: `RingCountBound Q` holds for every
  `Fin n` graph, using the already-parametric `Arrows`, `Ring`, `Paid`,
  `paid_le`, `weight`, and total accounting.
- `ring_count` and `ring_count_at_67` no longer take an explicit
  `RingCountBound Q` witness; added `ringCountBound_all_at_67`.

### Reduced structured local and late-region hypotheses

- `GeneralLocal.Local n` is now a reduced structure carrying only the
  genuinely local/price-dependent fields `rank`, `largeFloor`, `omittedGain`,
  `transfer`, `fixedFloor`, and `order67Local`.  `Local.toDensity` /
  `Local.density` reconstruct the full `GeneralLower.Local` record, proving
  `supportFloor_le_orderFloor`, `pathFloor`, and `skipMiddle` from the
  already-parametric transfers and witness existence.  The order-67
  `toMasterLocal`/`ofMasterLocal` round trips and `Obligations 67` reduction
  were preserved.
- `GeneralLocal28.Local28WithParams` now carries only `floor : LateFloor n`
  and `order67Local28`; its `toObligations` projection reconstructs
  `ledger`, `census`, and `pairs` via the discharged `lateLedger_all`,
  `lateCensus_all`, `latePairs_all` (`obligationsOfFloor`).  The
  `ofMasterLocal28`/`toMasterLocal28` round-trip lemmas were preserved.
- `GeneralNoObstruction.coreReduced` uses
  `GeneralLower.noncolourable_iff_witness` directly instead of the removed
  local field.

### Remaining genuinely open obligations

- `GeneralLower.Local` still contains the finite-catalogue/comparison fields
  `rank`, `largeFloor`, `omittedGain`, `transfer`, `fixedFloor` (and the
  generic `LocalWithParams P` wrapper).
- `GeneralLower.Lower` still carries the completed-contact, endpoint, and
  seven count-exclusion fields (`completed`, `endpoint`, `exclude*`,
  `excludeHigh*`) and the order-67 comparison-floor interface.
- `GeneralLocal28.Local28 n` still carries `LateFloor n`; the finite
  `LateLedgerTests`/`LateCensusData`/`LatePairCensus` data remain explicit
  fields where used.

## Five-field parametric discharge pass

### Inspected order-67 sources

- `order67_lean/lower33/Lower33.lean` and `order67_lean/pathrank/` for
  `RankBound` (`PathRank.rankBound`, `rankOfTables`, `rankOfShort`);
- `order67_lean/lowerdensity/Density.lean` and
  `order67_lean/lowerdensity/Main.lean` for `individual`, `individual18`,
  `pathFloor`, and `LargeTests`;
- `order67_lean/lowerdensity/Transfer.lean` and
  `order67_lean/master/LiveGain.lean` for `omittedGain`, `proper_gain`,
  `transfer`, and `original`;
- `order67_lean/master/Room.lean` and
  `order67_lean/master/Lower.lean` (`room26`, `order27_of_support`,
  `fixed_facts`).

### New parametric theorems in `GeneralLocal.lean`

- Ported the order-67 live-deletion energy argument to arbitrary ambient order:
  `minimal_two_triangles`, `twelve_of_witness`, `lost`, `lost_nonneg`,
  `lost_subgraph`, `degree_restrict_add_into`, `exact_drop`, `live_all`,
  `J_eq_liveJ_all`, `witness_eight`, `energy_contains`, `energy_erase`, and
  `proper_gain_of_tests`.
- Defined the residual structured inputs `LocalCatalogue n` (`pathRank`,
  `roomFloor`) and `LocalPriceTests n` (local price tests on every capped
  `K₄`-free host).
- Added parametric field theorems:
  - `rank` (and `rank_at_67`);
  - `largeFloor` (and `largeFloor_at_67`), derived from `LocalPriceTests`,
    `weakPrice`, and parity;
  - `omittedGain` (and `omittedGain_at_67`), derived from `LocalPriceTests`
    via the ported energy/live-deletion argument `proper_gain_of_tests`;
  - `transfer` (and `transfer_at_67`), derived from `LocalPriceTests` using
    the proved omitted gain and the parametric strictness transfer (the older
    explicit-premise transfer is retained as `transfer_of_gain`);
  - `fixedFloor` (and `fixedFloor_at_67`), derived from the finite room
    catalogue input.
- Removed all five former direct fields from `GeneralLocal.Local n`; the
  structure now carries `catalogue : LocalCatalogue n`,
  `prices : LocalPriceTests n`, and `order67Local`.
- `Local.toDensity` reconstructs the full `GeneralLower.Local` record using
  the five parametric theorems.  The order-67 translations
  `toMasterLocal_ofMasterLocal` and `ofMasterLocal_toMasterLocal` were
  updated; `ofMasterLocal` now takes the residual `LocalPriceTests 67` input
  explicitly (proof-irrelevant round trip preserved).

### Updated consumers and verification

- Updated `GeneralHypothesisEquivalence67.lean` to thread the local price-test
  input through `toInputs`, `toInputsCorresponds`, `toInputs_rightInverse`,
  `fromInputs_leftInverse`, and the order-67 comparison theorems.
- Updated `GeneralImportSmoke.lean` with smoke checks for both the general and
  exact order-67 forms of `rank`, `largeFloor`, `omittedGain`, `transfer`, and
  `fixedFloor`, and for the updated `ofMasterLocal` round trips.
- Kept exact `N = 67` specializations for all five discharged fields and for
  the existing density/price/spanning/live results.
- Fresh Lean 4.33.1 compilation from a clean output directory succeeded for
  `GeneralLower`, `GeneralLocal`, `GeneralLocal28`, `GeneralNoObstruction`,
  `GeneralN`, `GeneralIntegration`, `GeneralSpecialization67`,
  `GeneralHypothesisEquivalence67`, and `GeneralImportSmoke`.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- `#print axioms` for all new declarations and the main general/order-67
  endpoints report only `propext`, `Classical.choice`, and `Quot.sound`
  (or no axioms); no `sorryAx` appears.
- Comment-stripped scan of `General*.lean` found no executable `sorry`,
  `admit`, or `native_decide`.
- `order67_lean/` was not modified.

### Remaining genuinely finite local-catalogue obligations

- `LocalCatalogue.pathRank` (the path-rank comparison bound) and
  `LocalCatalogue.roomFloor` (the small-witness room/order floor) remain
  explicit residual hypotheses of `GeneralLocal.Local n`.  They correspond to
  the two finite order-67 catalogue arguments (`PathRank` certificates and
  `Room`/`room26`) that are not consequences of price tests alone.  They are
  now isolated from the three price-derived fields, which are genuinely
  discharged parametrically.

## Parametric certificate interface pass

### Order-67 source inspection

- Inspected `order67_lean/pathrank/Numbering.lean` (`Census`,
  `LocalTables`, `rankOfTables`), `pathrank/Main.lean` (`rankBound`,
  `individual`), `pathrank/Partition.lean` (`PivotCensus`),
  `pathrank/Core.lean`, `pathrank/SeedSlack.lean`, and
  `order67_lean/master/PathShort.lean` (`rankOfShort`), together with
  `order67_lean/master/PathRank22.lean`, `PathRank30.lean`, `PathSender.lean`,
  and `order67_lean/master/Room.lean` (`room26`, `order27_of_support`).
- The order-67 rank argument is conditional on the local path-word/pivot
  census and local price data (`ShortTables`, `PathRank.Census`,
  `LocalTables`); the order-67 room argument is conditional on the catalogue
  row data `Inputs G rows` (`privateGroups`, `failure`, `survival`, `prices`)
  and the local price tests.  Neither argument is a consequence of the two
  scalar `PriceTests` fields alone, and their finite local census tables are
  order-67 degree-cap data.

### Parametric interface changes

- Replaced `LocalCatalogue n` by the two explicit parametric certificate
  interfaces in `GeneralLocal.lean`:
  - `PathRankCatalogue n` with field `rank : ... -> RankBound G 26 31 18 64 102`;
  - `RoomCatalogue n` with field `floor : ... -> OrderFloor G 27`.
- Added parametric graph-level theorems `GeneralLocal.pathRank` and
  `GeneralLocal.roomFloor`, with the former `rank` and `fixedFloor` retained
  as projections through these certificates.
- Added exact order-67 specializations `pathRank_at_67` and
  `roomFloor_at_67`, retaining `rank_at_67` and `fixedFloor_at_67`.
- Updated `GeneralLocal.Local n` to carry `pathCertificate` and
  `roomCertificate` (plus `prices` and `order67Local`); `Local.toDensity`
  now discharges its `rank` and `fixedFloor` fields through `pathRank` and
  `roomFloor`.
- Updated `ofMasterLocal` and `ofMasterLocal_toMasterLocal` to construct and
  project the two certificate fields; the exact order-67 translation
  round-trips remain definitional and `N = 67` constants are unchanged.
- Updated `GeneralLocal.roomFloor`/`fixedFloor` consumers, documentation in
  `GeneralNoObstruction.lean`, and all affected smoke tests in
  `GeneralImportSmoke.lean`.

### Conditional status

- The two parametric interfaces `PathRankCatalogue n` and `RoomCatalogue n`
  remain explicit, auditable residual finite inputs.  Their unconditional
  graph-level proofs (porting the complete order-67 `PathRank` and `Room`
  finite-catalogue arguments to arbitrary `n`) are genuinely open and are
  kept as hypotheses rather than `sorry`/`axiom`s, so the general theorem
  remains conditional and axiom-clean.

### Verification

- Fresh Lean 4.33.1 compilation succeeded for
  `GeneralLower`, `GeneralLocal`, `GeneralLocal28`, `GeneralNoObstruction`,
  `GeneralN`, `GeneralIntegration`, `GeneralSpecialization67`,
  `GeneralHypothesisEquivalence67`, and `GeneralImportSmoke` using the new
  general oleans under `.local/general-remaining-olean`.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- Axiom audit of all 692 public theorems/lemmas in the general layer reported
  only `propext`, `Classical.choice`, and `Quot.sound` (or no axioms); no
  `sorryAx` report occurred.
- Executable `sorry`/`admit`/`native_decide` scan of the edited general
  modules found none.
- `order67_lean/` was not modified.



## Graph-level path-rank and room certificate pass

### Order-67 source inspection

- Inspected the order-67 path-rank chain: `order67_lean/pathrank/Main.lean`
  (`Certificates`, `rankBound`, `individual`), `Numbering.lean`
  (`Census`, `LocalTables`, `rankOfTables`), `Rank.lean`
  (`prescribed_rank`, `tenLocal`, `PathCore.price_bound`), `Assemble.lean`
  (`reject_omission`), and the master path inputs `PathShort.lean`,
  `PathRank22.lean`, `PathRank30.lean`, `PathAny.lean`, and `master/Local.lean`
  (`Local.rank`).  There is no `order67_lean/master/PathRank.lean`; the
  conditional reduction lives in the `pathrank/` modules and the master
  wrappers above.
- Inspected the order-67 room chain: `order67_lean/master/Room.lean`
  (`room26`, `order27_of_support`), `exterior41/Transfer.lean`
  (`Exterior41.Inputs`, `order27`), `exterior41/Selection.lean`
  (`Room`, `exterior`), `order67_lean/review/Order67Review.lean`
  (`Review.data`, `Early`), and `order67_lean/master/Local.lean`.
  The order-67 path-rank and room reductions are conditional on their local
  finite catalogues/price tests; the master rank is supplied by
  `Master.Local.rank`, and the room route by
  `Master.room26` together with `Exterior41.order27`.

### General-layer graph-contact interfaces

- Added graph-indexed contact data in `GeneralLocal.lean`:
  - `PathRankContact n G`, recording the small-witness minimum degree,
    ambient capped degree, and residual comparison-rank inequality on an
    ambient graph `G`.
  - `PathRankContact.ofRank`, which builds the datum from a capped
    `K₄`-free graph `G` and a residual comparison estimate while discharging
    the witness degree fields from `witnessDegree` and
    `graphDegree_le_of_cap`; `PathRankContact.toRankBound` projects the
    comparison bound.
  - `RoomContact n G`, recording witness minimum degree and the fixed-host
    order floor; `RoomContact.ofFloor` builds it from a capped `K₄`-free graph
    and an order floor, discharging the degree field; `RoomContact.toOrderFloor`
    projects the floor.
- Reworked the catalogue interfaces so they are derived from graph-level
  contact families:
  - `PathRankCatalogue n` now stores
    `contact : ∀ {G}, G.CliqueFree 4 → graphCap G (degreeCap n) →
    PathRankContact n G`; `PathRankCatalogue.rank` projects the rank bound.
    Constructors: `PathRankCatalogue.ofGraphContacts` and
    `PathRankCatalogue.ofRank`.
  - `RoomCatalogue n` now stores the corresponding high-count-window family of
    `RoomContact n G`; `RoomCatalogue.floor` projects the floor.
    Constructors: `RoomCatalogue.ofGraphContacts` and
    `RoomCatalogue.ofFloor`.
- Updated `Local n` to carry graph-level `pathContact` and `roomContact`
  families instead of raw catalogue fields.  Added derived projections
  `Local.pathCertificate` and `Local.roomCertificate`, and the constructor
  `Local.ofGraphContacts`.  `Local.toDensity`, `pathRank`, `roomFloor`,
  `fixedFloor`, and all exact `N = 67` specializations remain available; the
  `ofMasterLocal`/`ofMasterLocal_toMasterLocal` round trip is preserved.

### Order-67 graph-level certificate discharge

- Added transport lemmas across the `SimpleGraph`/`Reduction.Graph`
  presentation boundary at `n = 67`:
  `gcount_eq_reduction_count_67`, `order_eq_exterior_order_67`,
  `graphDegree_eq_reduction_degree_67`, `twice_eq_exterior_twice_67`,
  `exc_eq_lower33_exc_67`, `witness_to_reduction_67`,
  `graphSafe_iff_reductionSafe_67`, `cap13_to_reduction_cap_67`,
  `k4free_to_reduction_67`, `graphBareDegree_eq_reduction_67`,
  `graphHighCount_eq_reduction_67`, and `highCountThreshold_at_67`.
- Constructed the graph-level contact families at order 67 from an order-67
  `Master.Local` catalogue under `H 67 = 14`:
  - `pathRankContact_at_67` uses `Master.Local.rank`;
  - `roomContact_at_67` uses `Review.data`, `Master.room26`, and
    `Exterior41.order27`;
  - `pathRankCatalogue_at_67` and `roomCatalogue_at_67` wrap these into the
    derived catalogue interfaces;
  - `local_at_67_ofMaster` assembles a complete `Local 67` from those
    graph-level contacts, local price tests, and the order-67 catalogue, with
    definitional certificate equalities
    `local_at_67_ofMaster_pathCertificate` and
    `local_at_67_ofMaster_roomCertificate`.
- Thus at `N = 67` the two former catalogue inputs are discharged at the graph
  level from `Master.Local` and `H 67 = 14`, rather than assumed as independent
  certificates.  For arbitrary `n`, the graph-contact degree/order fields are
  discharged from graph and witness invariants, while the local residual
  comparison `PathRankContact.rank` and room floor `RoomContact.floor` remain
  explicit graph-level obligations (the full port of the finite order-67
  path-rank and room catalogues to arbitrary `n` is genuinely open); no
  `sorry` or axiom is introduced.

### Verification

- Recompiled under Lean 4.33.1 with the updated general layer in
  `.local/general-cat-olean`:
  `GeneralLocal`, `GeneralLocal28`, `GeneralNoObstruction`, `GeneralN`,
  `GeneralIntegration`, `GeneralSpecialization67`,
  `GeneralHypothesisEquivalence67`, and `GeneralImportSmoke`.
- The import smoke test `GeneralImportSmoke.lean` includes checks for
  `PathRankContact.ofRank`/`toRankBound`, `RoomContact.ofFloor`/`toOrderFloor`,
  the graph-contact catalogue constructors and projections, `Local` derived
  certificates, `Local.ofGraphContacts`, and the order-67 constructed
  `PathRankCatalogue`/`RoomCatalogue`/`Local` endpoints.
- Axiom reports for all new declarations and for `pathRank_at_67`,
  `roomFloor_at_67`, `fixedFloor_at_67`, `ofMasterLocal_toMasterLocal`, and
  `Erdos151.General.general` use only `propext`, `Classical.choice`, and
  `Quot.sound`; no `sorryAx` occurs.
- No executable `sorry`, `admit`, or `native_decide` was added to the edited
  modules.
- `order67_lean/` was not modified.

## Parametric path-rank inequality and room-floor discharge pass

### Inspected order-67 sources

- `order67_lean/pathrank/Main.lean`, `Rank.lean`, `Core.lean`,
  `Endpoints.lean`, `Assemble.lean` (the order-67 path-rank proof; there is no
  `order67_lean/master/PathRank.lean`, the master interfaces are
  `master/PathRank22.lean`, `PathRank30.lean`, `Local.lean`, and
  `master/PathShort.lean`).
- `order67_lean/master/Room.lean`, `order67_lean/exterior41/Scores.lean`,
  `exterior41/Selection.lean`, `exterior41/Triangles.lean`, and
  `integration/Room30.lean` for the room floor and the score contradiction.
- `order67_lean/lower33/Lower33.lean` and
  `order67_lean/lowerdensity/Density.lean` for the `RankBound` / order-floor
  consumption path.

### Parametric path-rank contact-prices

- Added early ambient sum/weight primitives in `GeneralLocal.lean`
  (`contactTotal`, `contactKeep`, `contactSupport`, `contactWeight`,
  `contactRestrict`) so the path-rank/room contact structures can be stated
  before the module's later ambient-infrastructure section, together with
  their basic sum, weight, indicator, and transpose lemmas.
- Added the vertex-indexed path-rank price data:
  - `contactNeighbours`, the weighted incident-contact sum;
  - `total_contactNeighbours_eq_zero`, proving cancellation of an
    antisymmetric pair charge (`charge v w + charge w v = 0`) in total, the
    parametric form of `PathRank.Endpoints.cancel`;
  - `PathRankPriceData n Q co ec` with a vertex-indexed net, zero total net,
    and local endpoint bounds
    `co * keep (support v) 1 - ec * weight v ≤ net v`;
  - `PathRankPriceData.rankBound` proving
    `co * order Q ≤ ec * exc Q` by summing the local bounds (the parametric
    form of `PathRank.Endpoints.endpoints`);
  - `PathRankPriceData.ofRank` constructing a price datum from an existing
    rank inequality by placing the scalar slack on one vertex;
  - `PathRankChargeContact n Q co ec` in antisymmetric pair-charge form and
    `PathRankChargeContact.toPriceData` / `.rankBound`, recovering the
    `PathRank.tax` contact-price formulation.
- Reworked `PathRankContact n G`:
  - its former residual field `rank` is gone as a field;
  - it now carries `priceContact : Nonempty (...)` over small witnesses;
  - `PathRankContact.rank` and `.toRankBound` are now theorems derived from
    the contact prices;
  - added `PathRankContact.ofContact` (ambient graph, cap, and pair-charge
    contact data) alongside the compatible `PathRankContact.ofRank`.
- Added `PathRankCatalogue.ofContact` and exact graph-level names
  `pathRankInequality` and `pathRankInequality_at_67` (the latter with the
  exact order-67 constants `26, 31, 18, 64, 102`).

### Parametric room-floor score contact data

- Added the parametric port of the order-67 `Exterior41.Scores` layer:
  - `roomScoreA = 7426554`, `roomScoreC = 27834010`;
  - `RoomOffers`, `RoomReciprocal`, `roomPrice`, `roomAdjustment`,
    `roomLinkPairs`, `roomSixT`, `roomScore`;
  - `roomReversePrice`, `roomAdjustment_nonneg`, and `roomAggregate`;
  - `RoomScoreContact` packaging the row catalogue predicate, its nonpositive
    score check, reciprocal offers, vertex coverage, and positive order;
  - `roomScore_zero_isolate` and `roomScore_contradiction`, the generic
    parametric form of `Exterior41.score_contradiction`.
- Added `RoomFloorContact n G`, packaging:
  - `score : ∀ Q, Witness G Q → order Q ≤ 26 → RoomScoreContact n Q`;
  - `rank : ∀ Q, Witness G Q → order Q ≤ 26 → 3 * twice Q ≤ roomSixT Q`
    (the small-witness `Exterior41.Rank` / `triangle_rank` input);
  - `positive : ∀ Q, Witness G Q → 0 < order Q`.
  `RoomFloorContact.floor` derives `OrderFloor G 27` from these contact data;
  `RoomFloorContact.ofFloor` gives the vacuous contact datum on the excluded
  small-witness range when an order floor is already available.
- Reworked `RoomContact n G`:
  - its former residual field `floor` is gone as a field;
  - it now carries `contact : Nonempty (RoomFloorContact n G)`;
  - `RoomContact.floor` and `.toOrderFloor` are now theorems derived from the
    room score contact data;
  - added `RoomContact.ofContact` and preserved `RoomContact.ofFloor` for the
    exact order-67 construction.
- Added `roomFloorInequality`, `roomFloorInequality_at_67`, and
  `roomFloor_of_contact`.

### Exact order-67 preservation and smoke tests

- The exact order-67 constructions are unchanged in substance:
  `pathRankContact_at_67` / `pathRankCatalogue_at_67` still use the
  `Master.Local.rank` data through `PathRankContact.ofRank`;
  `roomContact_at_67` / `roomCatalogue_at_67` still use the
  `Master.room26` / `Exterior41.order27` floor through `RoomContact.ofFloor`.
- Because both graph-level contact interfaces remain `Prop`-valued, the
  `ofMasterLocal_toMasterLocal` round trip is preserved by proof
  irrelevance.  `GeneralHypothesisEquivalence67.lean` marks `toInputs`
  `noncomputable` to follow the now noncomputable `ofMasterLocal`.
- `GeneralImportSmoke.lean` now exercises `PathRankPriceData.rankBound`,
  `PathRankChargeContact.rankBound`, `PathRankContact.ofContact`,
  `PathRankContact.rank`, `RoomScoreContact` contradiction,
  `RoomFloorContact.ofFloor` / `.floor`, `RoomContact.ofContact` / `.floor`,
  `roomFloor_of_contact`, `pathRankInequality`, `pathRankInequality_at_67`,
  and `roomFloorInequality`.

### Verification

- Compiled under Lean 4.33.1 against the general-layer cache and order-67
  master oleans: `GeneralLocal`, `GeneralLocal28`, `GeneralNoObstruction`,
  `GeneralN`, `GeneralIntegration`, `GeneralSpecialization67`,
  `GeneralHypothesisEquivalence67`, and `GeneralImportSmoke`.
- Import smoke test passed via `GeneralImportSmoke.lean`.
- `#print axioms` reports for the new algebraic, path-rank, room-floor,
  `ofContact`/`ofFloor`, and order-67 specialization declarations, plus
  `Erdos151.General.general`, use only `propext`, `Classical.choice`, and
  `Quot.sound`; no `sorryAx` appears.
- Comment scan of the edited modules found no executable `sorry`, `admit`, or
  `native_decide` (only existing prose mentions).
- `order67_lean/` was not modified.
## Allowance certified-floor and mass/width accounting pass

### Certified comparison floor

- `GeneralAllowance.lean` now retains the exact order-67 `strong13Table`
  (`68` entries) and its `strong13Tail` continuation, and defines the
  order-67 canonical floor `strong13Floor` (table through remaining order
  `67`, `eraseStep` tail beyond).
- Added the explicit `CertifiedFloor` predicate with monotonicity in `m`,
  exact agreement with `strong13Table` at `C = 13` for `m ≤ 67`, the tail
  lower bound beyond `67`, and the general analytic lower bound consumed by
  `allowance_bound`.
- `allowance_bound` is parameterised over an arbitrary `certifiedFloor`
  satisfying `CertifiedFloor`, and all `N = 67, …, 75` and `N ≥ 76`
  corollaries are stated for the canonical `strong13Floor`.
- The `C = 13` branch is discharged by the kernel-checked `2,376` case scan
  (`0 ≤ k ≤ 10`, `0 ≤ g ≤ 215`) plus certified floor growth in `N`; the
  `N = 67` minimum margin remains `5`.

### Mass/width accounting rederivation

- Inspected the order-67 incidence chain:
  - `Payment.lean`: `residual + p + 2a = 2*twice(bare) + twice(marked)`,
    with `payAt = 4*bare + 2*markedLive`;
  - `Choice.lean` / `Debt.lean`: `slackAt = (cap-8) - bare - extra`,
    `0 ≤ slack`, `0 ≤ extra`, `slack + extra ≤ cap - 8`, giving the
    per-deletion payment cap `4C - 16`;
  - `Drop.lean` / `LiveGain.lean`: eight-unit energy drop per live deletion;
  - `Budget.lean`: `18 + 8n ≤ b`, `27 + n ≤ supportSize`, and the walk
    algebra producing `1336 = 4*(5*67 - 1)`.
- Added the cap-compatible mass/width coefficient
  `massCoefficient N = (safeCap N - 3) / 2`, half the deletion-depth
  budget, and defined `massConstant N = 4*(massCoefficient N * N - 1)`.
  At order 67 it is still `(13 - 3)/2 = 5`, hence `massConstant 67 = 1336`.
- Reason for the correction: the unsuccessful coefficient `C - 8` exceeds
  half the cap `C / 2` once `C ≥ 17`. Since a triangle-free comparison graph
  with cap `C` has all degrees at most `C`, its edge floor is at most
  `C*m/2`; an accounting coefficient above `C/2` makes the inequality
  impossible even at the exact universal floor. In particular at `k = 0`,
  `g = 0`, `m = N - 1`, the old accounting gave excess
  `14(C - 16)N - 30C + 100 > 0` for `C ≥ 17`.
- `CertifiedFloor.general_lower` and `strong13Floor` now use the compatible
  bound `((C - 3)/2) * (m + C - 3)` for `C ≥ 14`; the analytic `C ≥ 14`
  proof was redone with the parity bounds on `(C - 3)/2`, giving high-branch
  coefficient `176 - 63C ≤ 0` and low-branch excess
  `-67C + 28a + 159 ≤ 117 - 53C < 0`.
- Downstream `AllowanceBound`, `StageData.allowance_estimate`,
  `core_stage_allowance_bound`, and `allowance_bound_bridge` were updated to
  carry the certified floor function and its certificate explicitly.

### Verification of this pass

- `GeneralAllowance.lean` compiles with Lean 4.33.1 and no `sorry`.
- The order-67 kernel scan passes all `2,376` cases with minimum margin `5`;
  the `N = 68` specialization also compiles as a second-order regression.
- Recompiled the downstream general-layer modules and the import smoke test
  against the updated interface.
- No executable `sorry`, `admit`, or `native_decide` was added; axiom
  reports remain within `propext`, `Classical.choice`, and `Quot.sound`.
- `order67_lean/` was not modified.
## Same-walk payment bridge pass

### Removed the conflicting universal numerical floor

- `GeneralAllowance.CertifiedFloor` no longer contains `general_lower`; the
  universal numeric bound conflicted with the triangle-free edge upper bound
  `C * m / 2` for large `C`.
- `strong13Floor` still retains the exact cap-13 `strong13Table` through
  order `67` and the `eraseStep` `strong13Tail` beyond `67`; its non-cap-13
  branch is `0` rather than a guessed universal floor.
- Retained the cap-13 regression exactly: `allowance_bound_cap13`,
  `allowance_bound_cap13_at_67` and its `2,376`-case kernel scan,
  `allowance_bound_at_67` through `allowance_bound_at_75`, and
  `allowance_bound_reduces` still compile unchanged in content.

### Same-walk interface

- Added `TerminalWidth W e0 e1 p := 3 * (2 * (e0 + e1) + p) ≤ W`.
- Added `EndpointPrice W U := W ≤ U`.
- Added `RequiredPayment U e0 e1 p := U < 3 * (2 * (e0 + e1) + p)`, the
  integer form of `2 * (e0 + e1) + p ≥ ⌊U / 3⌋ + 1`.
- Added `same_walk_contradiction`, `SameWalk`, and the contradiction-form
  `allowance_bound`: terminal width, endpoint price, and required payment
  cannot hold at the same walk.
- Added the order-67 recovery:
  - `endpointUpper L = 3 * (1336 - L) - 1`;
  - `endpointPrice_endpointUpper_iff` identifies the endpoint price with the
    existing strict inequality `W + 3 * (L - 1336) < 0`;
  - `requiredPayment_endpointUpper_iff` identifies required payment with
    `1336 - L ≤ 2 * (e0 + e1) + p`;
  - `requiredPayment_endpointUpper_of_floor` combines the terminal floor
    `2 * floor ≤ e0 + e1` and the existing allowance payment target
    `1336 - L ≤ 4 * floor + p`;
  - `endpoint_same_walk_contradiction` packages the order-67 bridge.

### Graph-realised payment bounds

- Added `graphEdgeCount`, `TerminalComparisonGraphs` (two actual terminal
  triangle-free comparison graphs on a remainder, with the safe-set
  independent-set cap and support fields), `GraphPaymentBounds`, and
  `GraphRealisedPaymentBound`.
- `GraphPaymentBounds.false` and `GraphRealisedPaymentBound.false` turn the
  graph-realised bounds into contradictions.
- The remaining general graph bounds are explicit conditional fields; no
  universal mass coefficient is guessed and no global axiom or `sorry` is
  introduced.
- Consumers updated:
  - `GeneralLower.paymentContradiction` and `StageData.allowance_estimate`
    now carries `GraphPaymentBounds n G → False`;
  - `stageData` discharges it via `GraphPaymentBounds.false`;
  - `GeneralNoObstruction.core_stage_payment_contradiction` replaces the old
    stage allowance-bound projection;
  - `GeneralIntegration` exports `same_walk_bridge`,
    `graph_payment_bridge`, and `endpoint_same_walk_bridge`;
  - `GeneralImportSmoke` exercises the new bridge and graph-realised payment
    interface.

### Verification of this pass

- Compiled under Lean 4.33.1: `GeneralAllowance`, `GeneralLower`,
  `GeneralLocal`, `GeneralNoObstruction`, `GeneralN`, `GeneralIntegration`,
  `GeneralSpecialization67`, and `GeneralImportSmoke`.
- The cap-13 `N = 67` kernel scan and `allowance_bound_at_67` through
  `allowance_bound_at_75` compile.
- Axiom reports for the new bridge, graph-realised payment, consumer, and
  cap-13 regression declarations use only `propext`, `Classical.choice`, and
  `Quot.sound`.
- No executable `sorry`, `admit`, or `native_decide` was added.
- `order67_lean/` was not modified.

## General-order paid deletion checkpoint

The remote tip matched the reviewed baseline
`f16b181f73fb60f3ce50dfed22f314de31fad62e`. The cap-13 table and
2,376-case kernel arithmetic regression are unchanged.

- `GeneralAllowance.TerminalComparisonGraphs` is indexed by the remainder.
  Both independence bounds require containment and use `safeCap N`.
  `comparison_domain_regression` checks the empty remainder in order one,
  where the deleted ambient vertex can still form an independent singleton.
- `GeneralLower.PaidDeletion.Walk` starts at the full host and erases a
  vertex of a surviving minimal witness at each step. `mass_erase`,
  `pay_step`, `accounting` and `conservation` give the incidence
  decrement, nonnegative payment and crossing credit, cardinality and the
  initial-mass identity. `payAt_ge_sixteen` uses the existing witness
  minimum-degree theorem. `payment_floor` sums that bound. `stop_exists`
  uses remainder cardinality as its termination measure. `energy_mono`
  proves the live energy cannot increase when the remainder shrinks.
- `untrimmed`, `side_triangleFree`, `side_cap`, `comparisons` and
  `terminal_comparisons` construct the comparisons from a colouring of the
  induced **host-marked** graph, or from retained marks leaving both colours
  in every surviving host triangle. `side_mass`, `twice_eq_edges` and
  `supported_mass` account for two incidences per unordered edge. Bare
  edges occur on both sides, retained marked edges on one side.
- `terminal_width_mass` and `terminal_width` derive the width inequality
  from conservation and the trimming bill. `terminal_width_of_credit`
  discharges the bill when crossing credit alone covers the saving. The width score sums the
  original width function at the host degrees, bare degrees and assigned
  link sizes. `endpoint_exclusion` applies the numerical bridge using
  those quantities. The former contradictory structure and its stage
  projection were removed. In the order-67 adapter, `walk_at_67` maps the
  original walk with identical payments and credits. `accounting_at_67`
  carries its original energy bound under its cap and local density tests.

### Remaining structural obligations

- For a chosen terminal walk with credit a, construct retained marks D and
  a colouring satisfying `PaidDeletion.Trim` with
  `saving G r ≤ 3 * (mass (markedGraph G) P - mass D P) + 6 * a`.
  Untrimmed colourings suffice when the earned credit covers the entire
  saving. Otherwise one needs a star/leaf trimming argument that retains
  both colours in every surviving triangle.
- The per-step lower bound of 16 alone does not supply the order-sensitive
  payment target. An eight-unit energy decrease in `PaidDeletion.energy`
  would need the surviving-witness cut estimate and the excess floor for
  witnesses lost entirely, as in `Master.energy_erase`. The stronger
  debt/allowance payment estimate also needs a graph-derived bound on the
  contact and debt of the chosen deletions.
- Establish an independent endpoint-price certificate for
  `PaidDeletion.widthScore G r ≤ U` and prove
  `U < 3 * (2 * (e₀ + e₁) + p)` for the same walk and trims.
  At order 67 `endpointPrice_endpointUpper_iff` matches
  `Master.endpoint_price`, and `requiredPayment_endpointUpper_iff`
  gives precisely `1336 - L ≤ 2 * (e₀ + e₁) + p`.
  `Master.terminal_floor` combines the trimming bill with the cap-13
  comparison floor. General orders still need an appropriate structural
  comparison/payment estimate. No higher-cap mass constant is introduced.

### Verification

The project pins Lean 4.33.1. Full compilation hit the configured memory
limits at 1,024, 1,536 and 3,072 MB. A minimal file containing only
`import Mathlib` reproduced the failure at 3,072 MB, independently of
the cap-13 arithmetic. Splitting the table scan did not resolve the import
problem and that experiment was reverted. The direct smoke invocation also
reported a missing `GeneralNoObstruction.olean` in the available cache.
The independent arithmetic replay passed all 2,376 cases. The legacy
sources under `order67_lean/` were untouched.

A narrow-import Lean check in `.local/PaidLight.lean` checks the new
declarations with the actual order-67 `Payment` dependency, a local copy of
the general graph interfaces, and the established witness minimum degree
and finitary safe-set cap given directly in their equivalent forms. This
checks the new proofs and the order-67 walk transport independently of the
full module import closure. The narrow-import audit reported only
`propext`, `Classical.choice`, and `Quot.sound` for all 12 audited
declarations, including both order-67 adapter theorems. Its log is
`.local/paid-audit.log`. The project-level smoke build and axiom audit
remain pending. The edited Lean sources contain no executable `sorry`,
`admit` or `native_decide`.

## Reduced terminal width and live-energy progress

Reviewed and checked against the remote tip
`f4aede986ad0d278d228b745879c9c3e910f6aa3` on
`general-n-parametric-theorem`.

- `PaidDeletion.sign_link` uses a triangle through any marked spoke to
  exhibit a false-signed marked edge. A proper two-colouring of the
  marked link gives both signs on each touched host triangle.
  `no_star` uses a singleton complement of the retained independent set.
  `no_leaf` supplies a singleton retained set when the marked degree is
  two. These arguments use `NoSigning` and `Retains` without a degree cap.
- `degree_partition` partitions the ambient degree into bare and marked
  degrees. `saving_identity` expands the two discounts in
  `widthScore`, and `saving_zero` eliminates both.
  `reduced_terminal_width` applies the zero saving and nonnegative
  crossing credit to the untrimmed comparisons from the actual terminal
  colouring, using a `Retained` link assignment.
- `CriticalCut.cut_eight` ports the mixed-triangle conflict argument to
  arbitrary `Fin n`. The cut is oriented from the chosen side once.
  The conflict graph is triangle-free by the witness's K₄-freeness.
  Its putative at-most-seven vertices admit the existing
  `WitnessCore.split_of_le_seven` split. The proper shore restrictions
  have good colourings by minimality, and the split extends those
  colourings across the cut. This contradicts minimal non-colourability.
- `support_live`, `support_card_live`, `energy_sum` and
  `restrict_degree` identify the supported terms.
  `cutMass_card` counts each crossing edge once and `energy_drop_degrees`
  splits the drop into the old excess on lost vertices and that cut.
  The counts are on the original host-marked edges between the two live
  parts. Restriction never reclassifies a host edge. The minimum-degree
  bound proves `live_weight_nonneg`; `lost_witness` compares the excess
  of a wholly lost witness to the lost weight.
- `energy_erase` proves the eight-unit drop under host K₄-freeness and
  `WitnessExcessFloor G`. It uses the cut bound when the deleted vertex's
  witness meets the surviving live set, and the excess floor otherwise.
  This includes the deletion that leaves a colourable remainder.
  `witnessExcessFloor_of_facts` supplies the floor when
  `8 ≤ FactsParams.excessBound`, using `Facts.individual`.
- `energy_root` identifies the starting energy with `exc (J G)`.
  `energy_accounting` propagates the drop on the existing rooted walk,
  reusing the payment floor, cardinality and conservation lemmas.
  `depth_bound` follows from nonnegative energy.
  `terminal_live_empty` and `terminal_energy_zero` identify the
  colourable endpoint. `reduced_terminal_walk` combines finite terminal
  existence, depth, terminal energy and the reduced-host width inequality.
- `witnessExcessFloor_at_67` translates the original cap and density
  hypotheses via `Master.witness_eight`.
  `saving_zero_at_67` uses the original reduction no-signing predicate
  and retained sets. `energy_accounting_at_67` and
  `reduced_terminal_width_at_67` apply the new results to the
  transported original walk. The earlier `walk_at_67` is unchanged.

### Next payment and endpoint-price obligations

The next target for a chosen terminal walk is
`U < 3 * (2 * (e₀ + e₁) + p)`, for the actual untrimmed comparisons and
the upper price certified independently on the same retained assignment.
At order 67 this is exactly `1336 - L ≤ 2 * (e₀ + e₁) + p`. The old
`Budget.paid_walk` uses a certified `strong13` floor and produces a loss
bound through `allowanceLoss`. `EndpointPrices.endpoint_price` bounds
the host width using the endpoint loss for the retained contact inputs.

With C the actual cap, `payAt_eq_slack` gives the exact local payment
`4*C - 16 - 4*slackAt - 2*extraAt`. At cap 13 the leading term is 36.
`slack_nonneg` uses the safe-neighbourhood degree bound.
`choose_min_slack` bounds the selected slack by the live average of
`liveDebt - energy`. `liveDebt_root` identifies the initial debt with
the sum of the active per-vertex contact terms used in pricing.

The backwards payment induction in `Budget.paid_suffix` needs a more
specific energy bound than the eight-unit drop. The new
`energy_erase_with_extra` charges at least `8 + extraAt G P x` when a
witness through the chosen vertex meets the successor live set. To apply it
along the least-slack walk, the intersection still has to be proved. A witness-order
lower bound and an upper bound on the old live-set cardinality can force
this intersection, as in `Drop.energy_pay`. The lost-vertex sum then
includes the deleted vertex's `extraAt` in addition to the cut. For the
last deletion the induction uses the parameter-appropriate witness excess
floor, which is 18 under the order-67 budget hypotheses. The debt update
must charge the deleted deficit and bound the increase by surviving bare
neighbours, giving `liveDebt_after ≤ liveDebt_before + (C-8) -
2 * ((C-8) - bareInto)`. These inputs yield the allowance recurrence for
the least-slack choices. The result must still be combined with a
certified comparison/payment estimate for the resulting terminal order
and with a contact-derived endpoint price. No general comparison floor or
mass constant is introduced.

### Verification

The actual `GeneralLower.lean` build with Lean 4.33.1 hit the 3,072 MB
interpreter limit. The direct specialization and import-smoke invocations
reported missing `GeneralLocal.olean` and `GeneralNoObstruction.olean`
prerequisites respectively. The narrow-import proofs are
checked separately and do not replace a complete project build.
`order67_lean/` and the cap-13 table and kernel regression are unchanged.

The narrow-import Lean run in `.local/PaidLight.lean` passed. Its log
`.local/stage2-final-audit.log` reports only `propext`, `Classical.choice`
and `Quot.sound` for the audited declarations. The harness uses the actual
order-67 signing, payment and adapter imports, copies the relevant general
graph definitions, and supplies cap degree bounds and equivalent finitary
safe-set hypotheses directly where the full contact module is absent.
The full import closure and the `Facts` integration remain unchecked by
this harness. The edited Lean sources contain no executable `sorry`,
`admit` or `native_decide`. An independent replay passed all 2,376
cap-13 arithmetic cases against the unchanged table and recurrence.

## Least-slack payment bound with the wholly lost witness charge

Reviewed against remote tip `972d3901cc65b68d6d07eeec8bc70a2d4c07a78a`.
This supersedes the previous checkpoint's need to force intersection
along the least-slack walk when the witness excess floor is at least the
safe-set cap.

- `PaidDeletion.lost_witness_except` compares the old live excess weights
  away from the deleted vertex with
  `exc Q - (graphDegree Q x - 8)`. It uses the witness embedding on
  both endpoints and nonnegative live weights at vertices outside the
  witness. `energy_erase_of_degree_price` combines this bound with the
  selected vertex's own live excess. If the witness splits, it instead
  uses `energy_erase_with_extra`. Both cases give a drop of at least
  `8 + extraAt G P x` under `graphDegree Q x ≤ exc Q`. This includes the
  final deletion. `energy_erase_of_cap_floor` discharges the degree
  price via the host safe-neighbourhood degree bound and the explicit
  excess floor. At order 67, the floor 18 and cap 13 imply that premise.
- `slack_sum` identifies the total slack with live debt minus energy.
  `liveDebt_erase` drops the deleted vertex's deficit, compares the
  surviving live set to the old set with that vertex erased, and charges
  at most one increment for each remaining bare neighbour. With
  `d = C - 8` and `bₓ = into (bare G) P x`, this gives
  `D_after ≤ D_before + d - 2*(d-bₓ)`. All labels are ambient.
- `LeastSlackWalk` records the minimizing property on each actual step.
  `LeastSlackWalk.walk` recovers the paid walk with unchanged payment
  and credit. `exists_live_of_bad` is shared with the unrestricted
  terminal-walk construction. `liveSet_card_step` supplies well-founded
  termination without an energy or support-size assumption.
- `leastSlack_paid_suffix` proves the backwards allowance estimate
  with `A = activeBase N = 2*C+1` and witness excess floor β. It needs
  K₄-freeness, the actual safe-set cap, `14 ≤ N` for the allowance API,
  `8 ≤ C` for the base coefficient, witness order at least A, and
  witness excess at least β with `C ≤ β`. For a noncolourable successor
  it charges `8 + extraAt`, uses the debt update and the least-slack
  average, and applies `GeneralAllowance.allowance_mono` and
  `allowance_step`. The final step uses `energy_contains` and
  `slackAt + extraAt ≤ C - 8`.
- `leastSlack_paid_walk` starts at the actual root. It obtains a terminal
  least-slack walk of length `k+1`, with `A+k ≤ supportSize G` and
  `β+8*k ≤ b ≤ exc (J G)`, `b ≤ D`, and
  `p ≥ (4*C-16)*(k+1) - 2*(b-(β+8*k)) - 2*allowance N k (D-b)`.
  Here D is the same active contact debt used by the endpoint layer.
  At cap 13 and β = 18 the leading payment is 36 and the expression is
  the original backwards budget expression. No small-support theorem
  or witness intersection hypothesis is needed for this bound.

The remaining gate is to show that the same terminal comparison edge
counts and this payment make `U < 3*(2*(e₀+e₁)+p)` for the independently
certified upper price U. Higher-cap witness floors sufficient for these
hypotheses, comparison estimates at the reached orders, and endpoint
contact prices remain separate obligations.

### Validation

The narrow-import run `.local/stage3c.log` checked the new graph
arguments, the root and suffix bounds and the relevant prior transports.
It used the legacy narrow dependencies, copied general graph interfaces,
and the existing allowance recurrence and its proofs. The harness
instantiates the cap function independently of the full contact module.
The axioms reported for each audited declaration were
`propext`, `Classical.choice`, and `Quot.sound`.
The independent cap-13 replay passed all 2,376 cases. The source table,
kernel regression and `order67_lean/` are unchanged. The actual
`GeneralLower.lean` build under pinned Lean 4.33.1 hit the 3,072 MB
interpreter limit again. The actual import smoke invocation stopped at
missing `GeneralNoObstruction.olean`. The narrow audit does not verify
the full import closure. No executable `sorry`, `admit`, or
`native_decide` was added.

## Independent witness-order denominator and endpoint bridge

The local and cached remote tips were both
`fed3298f36aeca9f43ac8b9ca973510e5508f85c`. A fresh GitHub tip query
returned HTTP 429.

- `GeneralAllowance.allowanceAt C q` uses the established witness-order
  floor q in its base denominator and q+1+k in its recursive denominator.
  The deficit C−8 and increment C continue to come from the actual host
  cap. `allowanceAt_mono` and `allowanceAt_step` require only q>0.
  `allowanceAt_activeBase` recovers the original recurrence at q=2C+1
  and the original public arithmetic lemmas use this specialization.
- `PaidDeletion.LocalDegreePrice` asks for one supporting witness at
  each live vertex that meets the successor live set or satisfies
  deg_Q(x) ≤ exc(Q). The numerical excess floor β
  used in the terminal base case is independent of this local condition.
  `leastSlack_paid_suffix_at_floor` and `leastSlack_paid_walk_at_floor`
  use this condition and `OrderFloor G q`, with no assumption q=2C+1
  or β≥C. The original payment theorems remain available through the
  cap-floor specialization. Under default facts, q=27 and β=18 are
  available. `localDegreePrice_of_defaultFacts` supplies the local
  premise from those facts through C=18. Above 18 the local premise
  needs a graph argument or a stronger available floor.
- `GeneralAllowance.ComparisonEdgeFloor` is a graph property with
  independence restricted to the remainder. `comparisonEdgeFloor_sub`
  proves the elementary unordered floor m−C by selecting an endpoint
  of each edge. `TerminalComparisonGraphs.edge_floor` applies any such
  floor to both actual comparisons. At order 67,
  `comparisonEdgeFloor_at_67` transfers existing certified floors and
  `comparisonTable13_at_67` uses the exact retained `strong13Table`
  under the original `Nine34` and `Ten` hypotheses.
- `PaidDeletion.reduced_widthScore_eq` identifies the reduced score
  with three times the width used by the contact layer.
  `reduced_endpoint_price_of_contact` invokes the proved contact
  inequality on the same retained links. Its separate affine price
  obligation is 3·graphWidth−U ≤ rate·(contact LHS−RHS), with rate≥0.
  This certificate must still be derived in the higher-cap regimes.
- `leastSlack_endpoint_of_floors` consumes an independently certified
  width price, a comparison floor at the reached order m=N−(k+1), and a
  numeric budget over k and b in the graph-derived ranges. Its budget
  compares U with three times the sum of 4f(m) and the proved payment
  lower bound. The theorem uses the actual terminal colouring and
  untrimmed comparisons on that same least-slack walk. The elementary
  floor is generally weak. Stronger higher-cap comparison certificates
  and contact prices are still open, and the general exclusion is open.

### Validation

The passing narrow-import audit in `.local/stage4-final.log` checks the denominator recurrence and legacy
compatibility, the local-price least-slack induction, the comparison
floors including the certified order-67 table transport, the reduced
width identity and the terminal bridge. It uses the actual order-67
dependencies and local copies of general interfaces to avoid loading the
full Mathlib import. Its audited declarations use only `propext`,
`Classical.choice` and `Quot.sound`. The full `Facts` and contact-source
wrapper integration remains outside the narrow harness. The cap-13 table and its kernel regression were
preserved byte-for-byte at the declaration level. All 2,376 cases passed
an independent arithmetic replay.

The pinned Lean 4.33.1 build of `GeneralAllowance.lean` reached the
3,072 MB interpreter memory limit. The actual import smoke invocation
stopped at missing `GeneralNoObstruction.olean`. Full project verification
is still pending. No executable `sorry`, `admit`, or `native_decide` was
added, and `order67_lean/` was unchanged.

## Minimum-degree comparison recurrence and width-contact price

Started from `e0725458bb49b941d4467c181f3798f55b794db6`, matching the
cached origin branch.

- `PaidDeletion.comparisonEdgeFloor_step` proves all three lower
  bounds for the same minimum-degree vertex in the same comparison
  graph. For a remainder of order m and minimum degree d, the degree
  sum gives ceil(md/2), deleting the vertex preserves cap C and
  contributes d, and deleting its closed neighbourhood leaves cap
  C−1 and order m−d−1. The neighbours are independent. Their whole
  incidence mass is a cut counted once, which supplies d². The
  selected vertex has no neighbours outside the closed neighbourhood,
  so removing it from that side incurs no additional deduction.
- `comparisonOrderCeiling` starts at 0 for cap 0 and increases by
  C+1 at cap C. `comparisonEdgeFloor_impossible` shows that orders
  above this ceiling are impossible. The executable `minDegreeFloor`
  tests the ceiling, filters degrees whose closed-neighbourhood child
  exceeds it, and takes the minimum of the three-way maxima. It also
  keeps the elementary floor and any supplied certified seed.
  `minDegreeFloor_valid` proves soundness by strong induction on m.
  The finite sentinel on impossible states supplies a vacuous floor.
- `ComparisonEdgeFloor.relabel` induces on the supported remainder
  and embeds those labels into the target ambient order, preserving
  edges and independence on the remainder.
  `minDegreeFloor_reducedSeed_valid` transports the existing reduced
  cap-12 and cap-13 tables under the original `Nine34` and `Ten`
  certificates. These seed higher caps without needing a new table
  certificate for each ambient order.
- `comparison_closed_charge` gives the arbitrary-vertex neighbourhood
  charge as the sum of its neighbours’ degrees.
  `comparison_supporting_line` sums the per-vertex bounds, using
  symmetry to turn that sum into the degree second moment.
  `comparisonFloor14_73` verifies the 15 cases of
  d²+F(13,min(67,72−d)) ≥ 7d+300 against the certified strong13 table.
  The lifted order-67 floor uses an induced 67-vertex subset.
  Summation then gives 73e ≥ 14e+21,900, hence e ≥ 372.
  The certified seed uses this bound at cap 14 for order 73 and above.
- `widthContactUpper` is 3·[(2C−8)N + E + 2X−2D], with full ambient
  marked excess E on the active set. `reduced_endpoint_price_widthContact`
  obtains the upper bound from the existing graph width-contact
  inequality and `reduced_widthScore_eq`. It needs no affine certificate.
- `graph_width_contact_identity` identifies its exact slack as the
  sum over inactive vertices of marked degree plus
  2·max(0,C−4−degree). `reduced_widthContact_identity` shows the raw
  price exceeds the actual reduced score by three times this quantity.
  `reduced_endpoint_price_of_widthSlack` can subtract any proved
  lower bound on this slack. A quantitative slack lower bound or a
  sharper contact price is still needed where the raw price is too high.

The memoized `GeneralComparisonProbe.py` arithmetic replay gives

| Cap | Remainder | Elementary | Unseeded | Seeded |
| --- | --- | --- | --- | --- |
| 13 | 56 | 43 | 153 | 195 |
| 14 | 56 | 42 | 134 | 162 |
| 14 | 60 | 46 | 162 | 200 |
| 14 | 73 | 59 | 271 | 372 |
| 15 | 64 | 49 | 171 | 205 |
| 15 | 78 | 63 | 287 | 367 |
| 16 | 68 | 52 | 180 | 212 |
| 18 | 80 | 62 | 226 | 262 |

The width probes use aggregate tuples (N,C,j,E,D,X), q=27, β=18,
and zero crossing marks, so E also bounds the induced energy.
For (67,13,11,98,130,20), the raw price divided by three is 1084
and the certified-form comparison/payment expression in the relaxed
b interval is 1078. The strict inequality would need at least 7 units
of width slack. The other probe tuples need 63 and 71 units.
These are arithmetic probes, with no assertion that a host realizes
the tuples or that the relaxed b interval is sharp.

### Validation

The narrow-import audit in `.local/stage5-audit.log` passed for the
recurrence, supporting-line bound, cap-14 certificate, seeded floor,
and reduced prices. The audited dependencies were `propext`,
`Classical.choice`, and `Quot.sound`. The relabelling check passed
separately in `.local/relabel-card.log`. Direct comparison of mapped
edge finsets initially ran into different decidability instances.
Passing through `Nat.card` of the edge sets made the preservation
proof independent of those instances. The executable probe searches
integer slopes and reproduces the 15 checks, and Lean verifies the
selected slope and intercept with kernel reduction.

The actual Lean 4.33.1 build of `GeneralContactEstimates.lean` hit the
3,072 MB interpreter limit. The actual smoke test reported a missing
`GeneralNoObstruction.olean`. The narrow run used copied general
interfaces and does not verify the full project import closure.
The existing cap-13 table and 2,376-case kernel scan are unchanged,
and the independent replay passed. No executable `sorry`, `admit`,
or `native_decide` was added. The legacy `order67_lean/` sources
were unchanged.

## Order-85 cap-14 high-count exclusion band

Started from local commit `413d0f4fde`, carrying forward the certified
comparison recurrence and induced-width price.

Write C for the actual cap, q for the proven witness-order floor,
β for the witness excess floor, R for the contact right-hand side,
D for active debt, and E for induced marked excess. The least-slack
argument returns a depth index k and auxiliary b with
`B = β+8*k ≤ b ≤ min(E,D)`.

- `GeneralAllowance.allowanceEnvelope` takes the maximum of
  `allowanceAt C q k 0` and `allowanceAt C q k 1 - 1`.
  `allowanceAt_le_envelope` proves
  `allowanceAt C q k g ≤ g + allowanceEnvelope C q k` for nonnegative g
  by repeatedly applying the existing two-unit increment bound.
  Consequently the payment lower bound loses its auxiliary b after
  substituting g=D−b.
- `graphInducedExcess_active_eq` identifies the induced excess priced
  by the contact layer with the initial live energy `exc (J G)`.
  `PaidDeletion.initial_energy_le_debt` proves E≤D by summing the
  nonnegative graph-defined slacks.
- `contact_endpoint_of_envelope` uses the induced-width price and
  the actual contact-source inequality. The latter gives
  `C*(D+2X)+4D ≤ R`; using D≥B gives
  `D+2X ≤ (R-4B)/C`. The sufficient per-depth budget is
  `widthBase N + (R-4B)/C <
    4*f(N-(k+1)) + (4*C-16)*(k+1) + 2*B - 2*allowanceEnvelope C q k`.
  This independently bounds both variable debt and the auxiliary b,
  and uses the same actual walk and comparison graphs as the prior
  endpoint theorem.
- The certified cap-12 table extends cap-13 comparison floors to
  orders 68 through 76 by checked supporting lines. Induced-subset
  monotonicity supplies the floor 486 at every larger cap-13 order.
  These floors give checked cap-14 rows at terminal orders 69 through
  84. `cap14At85_floor` exposes the resulting graph floors.
- With N=85, C=14, q=27, β=18 and support at most 42, k≤15.
  The 16 integer budget margins in increasing k order are
  `[229,220,208,190,170,161,143,127,106,90,76,62,49,31,17,2]`.
  `reduced85_small_support` uses these certificates to give a
  contradiction. `reduced85_high_count` applies it when the high count
  is at least 43, using the support/high-count disjointness already
  recorded in `Facts.top`.

The band assumes `safeSetCap 85 = 14`, the established default
`Facts`, no-signing, completion, retained links and contact sources,
and the existing `Nine34` and `Ten` comparison inputs. It introduces
no endpoint-price or comparison-floor assumption for the new band.
It does not establish the cap value or those structural inputs. The
case of 42 high vertices and the lower endpoint range remain open
under this calculation. With the same envelope the next depth,
k=16 at terminal order 68, misses the strict budget by 10 units.
The Python probe regenerates the exact Lean row tables and margins.

At k=16, the order-68 line gives 299 edges per comparison graph.
The comparison-and-payment expression is 2004 against a width
upper bound of 2014, in units of one third of the width score.
Closing this depth by this test would require a floor of 302,
an improvement of 11 in the normalized width bound or payment,
or a combination. An integer improvement to the price can be
supplied by a graph-derived lower bound on the inactive width
slack or by a sharper contact estimate on the reached walk.

The actual `GeneralAllowance`, `GeneralLower`,
`GeneralHypothesisEquivalence67` and `GeneralImportSmoke` builds were
attempted serially with the pinned Lean executable and `-j1 -M3072`.
The runs were stopped by a 4 GiB process-memory or 90-second guard
during imports, with no completed project build or smoke result.
The narrow harness extracts the actual comparison and payment proofs
and uses a reduced interface for the surrounding contact and facts
modules. The cap-13 table and Lean 2,376-case scan were preserved,
and the independent 2,376-case arithmetic replay passed. The
legacy order-67 files were unchanged. The changed proof sources add
no executable `sorry`, `admit` or `native_decide`.

The final pinned narrow run passed. Its axiom reports for
`allowanceAt_le_envelope`, `contact_endpoint_of_envelope`,
`cap14At85_floor`, `reduced85_small_support`, and
`reduced85_high_count` contain only `propext`,
`Classical.choice` and `Quot.sound`. The first proof attempt
rewrote the supported-vertex predicate inside an explicit
decidability instance. The final proof uses simplification for
that predicate and finite-set extensionality for the degrees.

## Saturated depth at order 85

The previous band covers all k <= 15. At 42 high vertices,
`Facts.top` gives support at most 43. A depth-17 least-slack walk
has a live witness immediately before its final deletion. Its
first 16 steps must each lose exactly one live vertex. The
initial support is 43 and the preterminal live set has size 27;
every surviving witness has order 27.

- `PaidDeletion.liveSet_erase_of_card_eq` identifies the surviving
  set with the old live set minus the selected vertex.
  `PaidDeletion.energy_erase_singleton` uses `energy_drop` to count
  the singleton lost weight and cut separately. The exact decrease
  is `8 + 2 * extraAt G P x`.
- `PaidDeletion.Walk.live_depth_bound`,
  `Walk.saturated_witness_order` and `Walk.saturated_energy` give
  the cardinality, final witness order and cumulative exact
  energy identities on actual prefixes.
- `PaidDeletion.LeastSlackWalk.saturated_allowance` uses
  `liveDebt_erase` and the exact energy decrease to update
  debt minus energy by at most C - 2 * slackAt. The selected
  excess cancels. The minimum-slack average and `allowanceAt_step`
  bound the aggregate slack on that same prefix.
- `PaidDeletion.LeastSlackWalk.saturated_final_payment` keeps
  preterminal energy T in the actual payment lower bound. Writing
  E for initial energy, D for initial active debt and j for the
  nonterminal length, the bound is
  `(4*C-16)*(j+1) + 8*j + T - E - 2*allowanceAt C q j (D-E)`.
- `PaidDeletion.comparisonFloor14_68` certifies 299 edges on each
  order-68 comparison graph via the integral supporting line
  with slope 8 and intercept 228. The order-67 table is unchanged.
- `PaidDeletion.saturated85_debt_budget` combines the terminal
  width, contact price, comparison floors and saturated payment.
  It forces `140 + T + D <= (4988-4*D)/14`, or
  `18*D + 14*T <= 3028`. In particular `18 <= T <= 22`,
  `146 <= D <= 154`, and the total selected excess across all
  16 nonterminal steps is at most 4. Here
  `E = T + 128 + 2*totalSelectedExcess` and `E <= D`.

This excludes the depth whenever the final order-27 witness has
excess at least 24, or when the initial active debt is at least
155. The remaining case needs a structural restriction on such
low-excess order-27 witnesses, stronger contact pricing, or
stronger comparison counts. Singleton loss alone leaves the
numerical possibility D=E=146 and T=18, even using the exact
allowance value at D-E=0. The cap and original contact sources
and comparison inputs remain hypotheses.

For the residual numerical tuple D=E=146 and T=18, the exact
allowance is 81. The normalized width upper bound is 1722 and
the comparison-plus-payment lower bound is 1714. Thus exact
singleton accounting and the present prices still leave a gap
of eight at this tuple. This is an arithmetic obstruction to
the estimate, with no claim of a realizing host.

The pinned narrow extraction passed, including the axiom checks
added to `GeneralImportSmoke.lean`. The reported axioms are
`propext`, `Classical.choice` and `Quot.sound`. The new order-68
row, allowance base values, and all 2,376 order-67 arithmetic
cases passed an independent replay. No executable `sorry`,
`admit` or `native_decide` was added. Legacy order-67 sources
were unchanged.

The actual `GeneralLower`, `GeneralHypothesisEquivalence67` and
`GeneralImportSmoke` runs were attempted serially with the pinned
Lean executable, `-j1 -M3072`, and an external guard of 4 GiB or
75 seconds per process. All three were stopped by that guard
before producing build diagnostics. The full import closure
therefore remains unverified.

## Closing the conditional 42-high order-85 band

The remaining depth-17 case uses the surviving bare degrees of
the 42 inactive vertices. All the original graph hypotheses for
the order-85 band are unchanged.

- `PaidDeletion.Walk.inactive_bare_budget` proves that every
  inactive vertex survives. It charges each lost inactive bare
  incidence once against four units of payment after reserving
  16 units per deletion. The labels are those of the ambient host.
- `PaidDeletion.inactive_bare_degree_bound` gives an initial
  inactive bare sum of at least `420 + X - widthSlack`.
  `PaidDeletion.crossing_marks_le_initial_gap` bounds crossing
  marked incidences by `D - E` from the sum of active slack.
- `saturated85Reserve_scan` uses the previously verified saturated
  region, with T in 18..22, D in 146..154 and total selected excess
  in 0..4, and retains the exact saturated payment. The scan uses
  E = T + 128 + 2 * totalSelectedExcess and the integral contact
  bound X <= (4988 - 18*D)/28. There are 225 checked rows,
  including odd T. An independent replay found 33 rows with
  nonnegative debt gap and reserve, maximum reserve 8, and minimum
  slack 2 in the scaled bare-budget inequality.
- `saturated85_debt_budget` now also proves at least 431 surviving
  inactive bare incidences and bounds the width score by
  `3 * (1204 + p)`, with p the full terminal walk payment.
  The calculation keeps the net width slack
  `widthSlack - crossingMarks` and the integer pure-excess bound.
- `PaidDeletion.comparison_supporting_line_with_bonus` sums the
  deficiency charge with a vertex-dependent correction. The
  ordinary uniform supporting-line theorem is recovered with a
  zero correction. `comparison14_68_of_inactive_bare` verifies both
  lines for degrees 0..14 using the existing cap-13 table. Every
  surviving ambient bare edge is present on both comparison sides.
  The 42 inactive rows contribute at least 159 to the summed
  correction, so each side satisfies `58 * e >= 17499` and has at
  least 302 unordered edges.
- `saturated85_excluded` applies the reduced terminal-width lower
  bound `3 * (1208 + p)` to the same walk. The width upper and
  lower bounds differ by 12. `reduced85_high_count_42` covers all
  depths, using the prior budgets for k <= 15 and the inactive-row
  comparison at k = 16.

The new exclusion is conditional on cap 14 at order 85, the default
witness facts, no signing, completion, retained links, contact sources,
and the existing Nine34 and Ten comparison inputs. Lower high counts
and the input construction remain open. No new Ramsey seed is used.

The pinned narrow extraction passed. The smoke audit entries for
the new graph lemmas and `reduced85_high_count_42` were also run
there and reported only `propext`, `Classical.choice`, and
`Quot.sound`. The Python probe independently replayed the 225-row
certificate and both degree lines. The existing 2,376 order-67
cases passed a separate replay. No executable `sorry`, `admit` or
`native_decide` was added, and no legacy order-67 source changed.

Actual serial builds of `GeneralLower`,
`GeneralHypothesisEquivalence67` and `GeneralImportSmoke` used
the pinned toolchain with `-j1 -M3072`. A 3.5 GiB external
private-memory guard stopped all three before build diagnostics,
with sampled private use of 3.62, 3.70 and 3.52 GiB respectively.
Full integration remains unverified.

## Conditional order-85 band from 41 highs

The common `terminal85_charge` theorem relates the normalized width,
payment and surviving inactive bare incidence sum to any valid common
edge floor on the two terminal comparison graphs. It uses the
existing walk payment decomposition, exact width identity and
crossing-mark bound. `order85_depth_le16_excluded` reuses the previous
budgets for k <= 15.

- At k=16, support is 43 or 44 and both sides first have 299 edges.
  The original least-slack payment with the allowance envelope gives
  P >= 808 - 2D. The contact inequality and the initial comparison
  floor force 146 <= D <= 183 and 0 <= D-E <= 10. With
  Y = floor((4988-18D)/28), the worst budget for inactive incidence
  loss is obtained by bounding X above by Y in the combined price
  and loss inequality. The `check85Order68_scan` certificate
  checks 38 * 11 debt rows, of which 163 satisfy the two premises.
  It gives a surviving inactive bare incidence sum at least
  52 + 9I and a price reserve of at most 10. The mixed line
  `comparison14_68_of_inactive_bare_margin` now works with either
  inactive order and gives 302 edges per side. The 12-unit gain
  yields `order85_depth17_excluded`, with no singleton-loss hypothesis.
- At k=17 the first 17 deletions are saturated. Write T for their
  terminal live energy and z for the sum of selected excess.
  The existing exact walk theorem gives E = T + 136 + 2z and
  P >= 856 + T - E - 2*allowanceAt 14 27 17 (D-E).
  The initial floor 287, payment envelope and contact bound imply
  154 <= D <= 168, 18 <= T <= 26 and 0 <= z <= 7.
- At the same depth, write V = 2(Y-X) + L for the drop from maximum
  normalized width, with L the net width slack. Then 0 <= V <= 18.
  For an established floor f the surviving bare sum is at least
  410 + Y - (D-E) - V - floor((W-4f-288)/4),
  where W is the actual normalized width. This is valid because
  X-L >= Y-V. Thus the scan need not enumerate X and L separately.
  The mixed order-67 line `comparison14_67_feedback` gives
  67e >= 15249 + 10S on each side. The feedback is reapplied on the
  same walk with its new floor and the correspondingly lower
  maximum payment. The `check85Order67_scan` certificate has 568
  surviving compressed rows, four needing the second improvement,
  and minimum final strict margin 1. `order85_depth18_excluded`
  applies the checked arithmetic to the graph-defined quantities.
- `reduced85_high_count_41` combines the three depth ranges under
  the original cap, default witness facts, no-signing, completion,
  retained links, contact sources and Nine34/Ten comparison inputs.
  No new Ramsey seed is used, and the order-67 source tables are
  unchanged. High counts below 41 and the construction of the
  hypotheses remain separate obligations.

`GeneralComparisonProbe.py` independently replays both compressed
certificates. The compressed row counts differ from the unreduced
search because the debt bounds and net width variable remove
redundant profiles.

The pinned narrow extraction and axiom audit passed for
`reduced85_high_count_41`, with only `propext`, `Classical.choice`
and `Quot.sound` reported. The first narrow attempt hit Lean's
recursion-depth limit simplifying the saturated payment; the final
proof normalizes the constants separately and finishes by linear
arithmetic. All 2,376 original order-67 arithmetic cases passed an
independent replay. No executable `sorry`, `admit` or
`native_decide` was added.

Actual builds of `GeneralHypothesisEquivalence67` and
`GeneralImportSmoke` used the pinned toolchain serially with
`-j1 -M3072`. The 3.5 GiB external private-memory guard stopped
both before build diagnostics, at samples of 3.57 and 3.64 GiB.
Full project integration remains unverified.

## Order-85 support at most 45 and the coupled payment

At k <= 15 the old budgets still apply. At k=16,
`order85_depth17_excluded` and
`comparison14_68_of_inactive_bare_margin` now allow support 45.
The same debt scan guarantees a reserve at most 10 and at least
51 + 9I surviving inactive bare incidences, giving 302 edges on
both sides without singleton loss.

At k=17, `order85_depth18_excluded40` uses the ordinary least-slack
payment and its envelope P >= 846 - 2D. Given the initial floor
287, the contact inequality implies D <= 218, D-E <= 18, and
V <= 18 for V = 2(Y-X) + L. The mixed line from
`comparison14_67_feedback40` gives
67e >= 18693 + 11S - 94I. The certificate uses both I=40 and I=41
and reuses the same width and payment between the two feedback
steps. The envelope scan has 6,366 feasible rows and minimum
final margin 1.

For k=18 the first 18 deletions are saturated. The new
`PaidDeletion.Walk.saturated_gap_erase` identifies the gap update
as g' = g + C - 2s - b on a singleton step, with b counted in
the original inactive set. The partition into original inactive
and surviving live vertices follows from saturation and the walk
cardinalities. `PaidDeletion.inactiveBareLoss_erase` charges b to
the actual increase in lost inactive bare incidences. The
`LeastSlackWalk.coupled_prefix` and `coupled_payment` lemmas use
a checked potential for 11p - 6B + 22z. Only the nonterminal
prefix needs singleton loss.

The order-66 certificate uses a bottom-up lower table rounded
up to even gaps. Each transition and row monotonicity is checked;
rounding weakens the potential while reducing the table size.
The two comparison sides use `comparison14_66_mixed40`, giving
66e >= 14742 + 9S. The arithmetic filter uses the earlier
saturated payment, confines D to 162..188, T to 18..32, and
retains 470 rows. Each retained row has g <= 14 and the coupled
margin is at least 134 in the rounded check. The independent
Python replay regenerates the potential table and checks the
numerical margins. No new Ramsey seed is used.

`PaidDeletion.reduced85_high_count_40` joins the depth cases and
conditionally bounds the order-85 high count by 39 under the same
cap, witness, contact and comparison inputs. The pinned narrow
Lean extraction passed. The axiom audit for the new recurrence,
loss identity, prefix and terminal bounds, and final exclusion
reported only `propext`, `Classical.choice` and `Quot.sound`.
The original 2,376-case order-67 arithmetic replay passed.
No executable `sorry`, `admit` or `native_decide` was added.
The legacy order-67 sources are unchanged.

The earlier independent price and bare-loss bounds did not close
the final depth. The new proof uses the same inactive contacts
in the exact gap update and in the loss charge. During checking,
the final width inequality initially treated the two definitions
of the root gap as separate arithmetic terms; the final proof
uses one common expression.

Actual serial builds of `GeneralLower`,
`GeneralHypothesisEquivalence67` and `GeneralImportSmoke` used
the pinned executable with `-j1 -M3072`. The 3.5 GiB external
private-memory guard stopped them before build diagnostics, with
samples of 3.54, 3.76 and 3.58 GiB respectively. The narrow
extraction checks the linked proof using a reduced import
interface; full project integration remains unverified.

## Arbitrary live-set loss and the order-85 27-high certificate

- `PaidDeletion.Walk.liveDebt_erase_inactive` gives
  D' <= D + (C-8) - 2(s+e) - c with no singleton-loss requirement.
  The old debt of each discarded live vertex is nonnegative and
  original inactive neighbours are disjoint from the surviving live set.
- `PaidDeletion.leastSlack_coupled_suffix_at_floor` and
  `leastSlack_coupled_walk_at_floor` keep the ordinary payment and
  the coupled potential bound on one terminal walk. The backward
  energy charge is b_tail + 8 + e. The successor gap satisfies
  g' <= g + 14 - 2s - (c+e) at cap 14. The coupled quantity is
  lambda*p - mu*J + (2*lambda-mu)*z. The potential is quantified
  after the terminal walk and its auxiliary charge, so its coefficients
  and depth can be chosen from that walk. Gap limits permit finite
  tables that only cover reachable successor states.
- `terminal_coupled_comparison` sums the global and inactive
  deficiency lines on both terminal graphs.
  `coupled_relaxed_endpoint` proves that increasing E to D and
  X to Y, and dropping the net width slack, weakens the numerical test
  when 0 <= mu <= lambda. `coupled85_terminal_numeric` derives the
  integer test from the capped host, contact inequality and actual
  terminal payment and loss.
- `coupled85_lines_valid` encodes all sixteen baseline and mixed line
  rows, using the existing certified cap-13 table. The old depth
  certificate covers k <= 15. At least 27 high vertices give at
  least 27 inactive vertices, hence k <= 31 by the witness-order floor.
- `coupledPotential`, `coupledPotential_step` and
  `coupledPotentialRow_correct` specify the exact integer-gap
  minimum, prove antitonicity, and verify the bottom-up tabulation.
- `coupled85_reduce_excess` replaces z by z mod 14 at fixed gap.
  Moving down one period reduces D by 14, increases the pure-excess
  cap by 9 and the relaxed width by 32, and preserves the
  eligibility inequality. The scaled margin decreases by
  4*lambda + 5*mu per period moved down.
  `coupled85_inactive_endpoint` minimizes the remaining affine
  dependence on inactive count at the appropriate endpoint.
- `coupled85MarginScan` is the compressed Boolean test, and
  `reduced85_high_count_27_of_scan` makes explicit which sixteen
  Boolean results are needed for the 27-high exclusion. Checking
  can be batched by root gap through
  `coupled85MarginScan_of_chunks`.

The independent replay in `GeneralComparisonProbe.py` matches all
16 supplied minima and all 264,952 original eligible profiles.
The compressed replay retains 8,608 profiles and gives the same
minima, including margin 6 at depth 25. This numerical replay is
independent of the Lean proof of the Boolean scan results.

The pinned narrow extraction passed. The axiom audit of the
new graph and scan-interface declarations reported only
`propext`, `Classical.choice` and `Quot.sound` as applicable.
The original 2,376-case order-67 arithmetic replay passed; no
legacy order-67 files were changed. No executable `sorry`,
`admit` or `native_decide` was added.

The remaining concrete Lean premise is
`(List.range 16).all (fun j => coupled85MarginScan (16+j)) = true`.
An isolated call-by-value proof of the depth-25 scan hit the
55-second resource guard. The two-dimensional row recurrence
and the gap-chunk assembly theorem are proved, so a subsequent
check can cache the exact rows across separate gap batches.
This checkpoint does not establish the conditional exclusion
at 27 highs. The previously certified 40-high band is unchanged.

Actual pinned serial builds of `GeneralLower`,
`GeneralHypothesisEquivalence67` and `GeneralImportSmoke`, each
with `-j1 -M3072`, were stopped by the 3.5 GiB external
private-memory guard. Sampled private use was 3.79, 3.68 and
3.62 GiB respectively. Full project integration remains
unverified.

## Literal exact-gap certificate for 27 highs

`Order85Numerics.lean` defines the numeric checks and transfers them
to base and successor inequalities. The sixteen
`Order85Numerics/Depth*.lean` modules contain ragged bottom-up
tables. Every row stores its length and its exact entries in
16-bit slots of a natural number. The kernel checks row lengths,
monotonicity, and every allowed transition in slices of sixteen
gaps, using the adjacent literal predecessor. The margin slices
use the same literal root row. `Certificate.inBounds` certifies the
lookup ranges and `Certificate.antitone` permits the actual gap to
be smaller than the transition bound. There is no gap rounding.

The graph-side root limit uses the contact inequality and
nonnegativity of pure excess to prove D <= 277. At depth j of a
table for k the maximum gap is 277 - (18 + 8k) + 14(k-j).
The modulo-14 excess reduction and the adverse inactive endpoint
are reused with the literal lookup. The new
`coupled85Arithmetic_of_literal` supplies the base, step and margin
fields of `Coupled85Arithmetic` from a verified table.

| k | Root gap max | Potential rows | Original profiles | Compressed profiles | Minimum margin |
|---|---:|---:|---:|---:|---:|
| 16 | 131 | 17 | 3,008 | 119 | 2484 |
| 17 | 123 | 18 | 8,520 | 240 | 1898 |
| 18 | 115 | 19 | 19,450 | 348 | 1320 |
| 19 | 107 | 20 | 42,359 | 645 | 1073 |
| 20 | 99 | 21 | 42,408 | 741 | 880 |
| 21 | 91 | 22 | 39,677 | 849 | 402 |
| 22 | 83 | 23 | 34,020 | 940 | 136 |
| 23 | 75 | 24 | 26,334 | 973 | 102 |
| 24 | 67 | 25 | 18,768 | 861 | 108 |
| 25 | 59 | 26 | 12,810 | 749 | 6 |
| 26 | 51 | 27 | 8,268 | 637 | 62 |
| 27 | 43 | 28 | 4,950 | 525 | 268 |
| 28 | 35 | 29 | 2,664 | 413 | 596 |
| 29 | 27 | 30 | 1,218 | 301 | 842 |
| 30 | 19 | 31 | 420 | 189 | 1336 |
| 31 | 11 | 32 | 78 | 78 | 1696 |

`GenerateOrder85Certificates.py --check` independently regenerates
the exact packed data and compares all sixteen source files.
Full-row checks of the initial representation hit the kernel
memory limit. Packed rows with separate gap slices avoid that
full-row normalization.

### Finished literal-check architecture

The final wrapper is `General85HighCount27.lean`, which imports the
graph-to-arithmetic bridge and the sixteen checked numerical modules.
The core `Order85Numerics` module depends only on Lean. Each generated
depth module supplies an `Order85Numerics.Certificate` with row size,
transition, antitonicity and margin checks. The lookup reads a 16-bit
slot by shift and mask, with explicit bounds for present and successor
indices. The generation script emits 92,368 exact-gap entries. The kernel
checks all 1,687,852 in-range successor choices as lower-potential
inequalities, so equality to a recursively normalized minimum is
unnecessary. The hand-off's original exact
depth minima and profile counts are listed above.

To reproduce the serial checks, compile `Order85Numerics.lean`, then
`Order85Numerics/Depth16.lean` through `Depth31.lean` into the chosen
Lean output root. Compile `Order85Numerics/Certificates.lean` after
them, and include that root in `LEAN_PATH` for the graph modules.
The individual generated proof commands use `decide +kernel` on
sixteen-gap slices rather than one call over a complete row.

The final declaration has the signature

```lean
Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_27
    {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 27 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34)
    (ten : ComparisonFloors.Ten) : False
```

Its numerical input is supplied internally by
`coupled85Arithmetic_of_literal` and the sixteen certificates. The
compatibility theorem `reduced85_high_count_27_of_scan` is retained.

All sixteen numerical modules and their aggregate import compiled with
the pinned Lean executable. The instrumented serial depth builds took
28.8 to 69.3 seconds each. The highest sampled private memory was
2,659 MiB, at depth 31. The exact generator replay matched all sixteen
literal sources, and the independent arithmetic replay matched the
original and compressed profile counts and minima. All 2,376 original
order-67 arithmetic cases passed.

The actual `GeneralHypothesisEquivalence67` build reached the 3.5 GiB
private-memory guard during imports at a sampled 3,688 MiB. Building
`General85HighCount27` then stopped on the missing
`GeneralHypothesisEquivalence67.olean`. The actual
`GeneralImportSmoke` build also reached the guard during imports at a
sampled 3,611 MiB. The numerical modules themselves were compiled as
actual modules. The graph-side verification below uses a reduced
import extraction, so these results do not verify the full import
closure.

The pinned narrow extraction completed with
`reduced85_high_count_27` and no numerical premise. Its axiom report
and the literal arithmetic bridge report contain `propext`,
`Classical.choice`, and `Quot.sound`. Each of the sixteen
`Order85Numerics.Depth*.certificate` reports contains only
`propext` and `Quot.sound`. No executable `sorry`, `admit` or
`native_decide` was added. The legacy order-67 sources are unchanged.

Actual pinned compilation succeeded for the numeric core, all sixteen
depth modules and the aggregate certificate import. The combined
reduced-import graph and theorem check completed with `-j1 -M3072`;
a late private-memory sample was 3,613 MiB. The separate narrow
bridge export attempt reached its 3.5 GiB private-memory guard.

For the actual graph modules, the guarded serial build of
`GeneralHypothesisEquivalence67` stopped during imports at a sampled
3,688 MiB. `General85HighCount27` then could not find the missing
`GeneralHypothesisEquivalence67.olean`. The actual
`GeneralImportSmoke` build also reached the 3.5 GiB guard during
imports at a sampled 3,611 MiB. Full project integration therefore
remains unverified. This closes the conditional 27-high gate in the
checked extraction, under the cap, witness, contact and comparison
inputs in the signature above.

### Full pinned integration rerun at 16 GiB

The serial rerun used Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`),
`-j1 -M16384`, and a 16 GiB private-memory guard. The 8 GiB run had
stopped rebuilding `GeneralLocal` at a sampled 8,520 MiB. The first
16 GiB attempt exposed stale cached general declarations. Rebuilding
the general import chain from source resolved the cache mismatch.
Under the full imports, the order-67 comparison transfer needed
`Reduction.Graph.ext` qualified to resolve a name collision. The
statement and proof arguments are unchanged.

| Actual module | Build time (s) | Peak private memory (MiB) | Exit |
|---|---:|---:|---:|
| GeneralHypothesisEquivalence67 | 101.2 | 11,836 | 0 |
| General85HighCount27 | 25.1 | 11,118 | 0 |
| GeneralImportSmoke | 26.3 | 11,137 | 0 |

The smoke test audited all sixteen certificates, the literal
arithmetic bridge and the final exclusion. The certificates use
`propext` and `Quot.sound`. The bridge and exclusion also use
`Classical.choice` (printed as `choice` in this run).

### Order 85, 26-high gate

The graph argument uses the existing conditional hypotheses from the
27-high gate. The 27-high certificate also excludes hosts with at
least 27 inactive vertices via `reduced85_inactive_count_27`.
Since the high count is at most the inactive count, only exactly
26 inactive vertices require the new scan.

`terminal_coupled_comparison_sides` retains the two integer comparison
edge counts before summing them. `High26.terminal_numeric` uses signed
global line slopes, with nonnegative payment and loss weights checked
against the existing cap-13 child floors. It derives the root domain
from the host contact inequality. `High26.exclude` applies both
potentials to the same least-slack walk where needed. It makes no
additional graph assumptions or Ramsey seed assumptions.

The exact scan covers all eligible debt and excess pairs within
`D ≤ 277` at fixed inactive count 26. The generator reuses the
unchanged predecessor rows, emits new rows for depths 23–26 and
32, and emits a separate depth-25 table for weights 12 and 11.
Lean checks the packed rows in 16-gap slices and endpoint margins
in four-gap slices. The independent Python replay gives:

| Depth | Eligible pairs | Minimum scaled margin |
|---:|---:|---:|
| 16 | 188 | 2448 |
| 17 | 568 | 1874 |
| 18 | 1390 | 1272 |
| 19 | 3260 | 1001 |
| 20 | 3534 | 808 |
| 21 | 3607 | 314 |
| 22 | 3402 | 68 |
| 23 | 2926 | 18 |
| 24 | 2346 | 58 |
| 25 | 1830 | -2 |
| 26 | 1378 | 72 |
| 27 | 990 | 128 |
| 28 | 666 | 444 |
| 29 | 406 | 682 |
| 30 | 210 | 1172 |
| 31 | 78 | 1528 |
| 32 | 10 | 1664 |

The only nonpositive row has depth 25 and `D = B = 218`.
The relaxed margin forces `E = 218`, `X = 38`, and zero net
width slack on that row. The baseline floor and ordinary payment
give `710 ≤ p ≤ 782`. The two individual edge bounds and the
main potential leave just `(p,J) = (726,21)` and `(778,82)`.
Lean's `Order85Numerics.High26.depth25_exception` eliminates both
using `12*p - 11*J ≥ 8486`. The extra table supplies this bound
with zero auxiliary excess, on the same walk.

The pinned numerical modules, including all seventeen depth
certificates and the extra table, compiled. The highest sampled
private memory was 2,652 MiB at depth 32. `GeneralLower` built at
8,868 MiB and the full `GeneralHypothesisEquivalence67` at 11,909
MiB using the serial 16 GiB builder.

`General85HighCount27` rebuilt in 28.1 seconds at 11,120 MiB.
`General85HighCount26` and `GeneralImportSmoke` each built in
27.3 seconds, at 11,166 MiB and 11,172 MiB respectively. The
smoke audit found only `propext` and `Quot.sound` for the new
potential certificates. The final theorem
`Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_26`
also uses `Classical.choice`. Its hypotheses are the same facts,
cap value, no-signing, completeness, retained links, contact
sources and comparison inputs as the 27-high theorem, with
`26 ≤ graphHighCount G` in place of 27. It concludes `False`
with no remaining numerical premise. The proof therefore bounds
the high count by 25 under those graph hypotheses.

### Order 85, structural reduction for the 25-high gate

`Erdos151.GeneralLower.PaidDeletion.terminal_base_rigidity` uses a
live vertex and `Facts G (defaultParams n)`. If the live set has at
most 27 vertices and its energy is below 20, every witness supported
in the remainder is the same graph, namely the ambient marked graph
restricted to the live set. That graph has order 27, excess 18 and
117 edges. The proof uses the witness order and excess floors,
`energy_contains`, evenness, and equality in edge-set monotonicity.
An extra live vertex or an extra marked edge would already move the
terminal state out of the exceptional case.

`Erdos151.GeneralLower.PaidDeletion.terminal_base_slack` also uses
least slack on that live set. It gives either the denominator-28
bound `s ≤ (D-18)/28`, the charge-20 bound `s ≤ (D-20)/27`, or
the induced witness above. The stronger denominator comes from
the actual live cardinality. The stronger charge can come from
the actual live energy even when a chosen witness has excess 18.

The structural question is whether the penultimate least-slack
remainder of the reduced order-85 host can have this induced
marked live graph, with exactly 25 original inactive vertices.
Ruling out all ambient witnesses of order 27 and excess 18 would
suffice, but is stronger. The available path-rank inequality
`64*order ≤ 102*exc` leaves slack 108 at `(27,18)`. The legacy
order-67 `Exterior41.exclude27` uses cap-13 exterior data and a
125-edge floor, and has no established cap-14 counterpart here.
The reduction supplies no exclusion of the induced configuration.
Propagating the selected pair through the suffix and checking the
new endpoint certificates also remain open in Lean.

The pinned serial build exited 0 for `General85TerminalWitness`
(8,565 MiB peak private memory) and `GeneralImportSmoke`
(11,173 MiB). Both new lemmas use only `propext`,
`Classical.choice`, and `Quot.sound`.

### Order 85, selected slack at most five

`least_slack_le_five` bounds the selected slack at cap 14 whenever
the live energy is positive. If every live slack were at least six,
nonnegative bare degree would force every marked live degree to
be at most eight. The live energy sum would then be nonpositive.
A live witness and the positive individual excess floor supply
the required positivity at every step, including the last deletion.

`leastSlack_coupled_suffix_at_limit` and
`leastSlack_coupled_walk_at_limit` preserve the ordinary allowance
bound and carry the selected-slack ceiling into both parts of the
coupled potential induction. With limit five, the base uses
`min 5 (g/27)`, and the successor uses `s ≤ 5` as well as the
existing debt-gap denominator. The charge choices still satisfy
`s+w ≤ 6`. The original six-slack interfaces are specializations.

For depths 16–32, the independent replay with the exact five-slack
minimum and 24 inactive vertices gives scaled margins
2376, 1826, 1176, 857, 664, 208, 32, 32, 172, 264, 308, 498, 884,
1246, 1692, 2178, 2292. Depth 22 uses inactive line `15d+93`,
with weight 60 and loss weight 56. The other lines are from the
26-high certificate. The Lean checks may use a lower potential
than the exact five-slack minimum. Eleven depths reuse checked
six-slack rows via `Order85Numerics.High24.Potential.ofSix`.
Depths 22–27 use new literal five-slack rows. The ordinary payment
continues to use its existing allowance, so the eligibility scan is
conservative.

`High24.terminal_numeric` checks the adverse inactive count 24.
The endpoint expression has nonnegative coefficient in the actual
inactive count. `High24.exclude` uses the prior shallow-depth proof
and the host-derived bound `D ≤ 277` to discard depths above 32.
Neither argument uses the terminal witness rigidity lemma.

`Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_24` now
concludes `False` from `24 ≤ graphHighCount G` under the same
graph, cap, retained-contact and comparison hypotheses as the
26-high theorem. There is no numerical premise. It gives
`graphHighCount G ≤ 23` under those hypotheses.

`GenerateOrder85High24.py --check` replayed both the exact
five-slack minima and the conservative values used by Lean.
Their minimum is 32 in both replays. All 2,376 order-67
arithmetic cases passed an independent replay. The pinned
builds exited 0 for all 17 certificate modules, the aggregate
import, `GeneralLower`, `GeneralHypothesisEquivalence67`, the
new and previous high-count modules, `General85TerminalWitness`
and `GeneralImportSmoke`. The largest sampled private-memory
use was 11,887 MiB in the general bridge. The new exclusion and
walk bound depend only on `propext`, `Classical.choice` and
`Quot.sound`.

### Order 85, 23-inactive certificate

At least 24 inactive vertices are covered by the previous
five-slack certificate. The new scan fixes 23 inactive vertices.
Depth 23 uses global line `d+205` and inactive line `14d+97`.
The independent replay for depths 16–32 gives relaxed margins
2340, 1802, 1128, 785, 592, 120, -40, 8, 32, 116, 156, 358, 732,
1086, 1528, 2010, 2112. It also checks the conservative margins
of reused rows. Depths 23 and 28 need new main potential rows.

The unique exception is depth 22 with `D=B=194`, gap and auxiliary
excess zero, contact cap `Y=53`, relaxed width 1612, weights
(60,56), and root potential 38736. The walk supplies `B ≤ E ≤ D`,
so `E=D` at this row. The restored comparison bound forces
`X=53` and net width slack at most 10. With no crossing marks,
`inactive_exact_budget` gives `L=2(A+M)` and
`S=283-A-2M-J`. The induced inactive marked graph inherits
ambient marking triangles. `inactive_marked_gap` proves
`M=0 ∨ 3≤M` and hence the stronger surviving bare-incidence
bound when `L<6`.

The exact integer check uses the minimum of the two terminal
edge counts, bounded above by `floor((1612-L-p)/4)`. Each of
the three inactive lines bounds this common count from below.
With even payment, the feasible triples are exactly
`(L,p,J)=(0,668,24)` and `(0,672,28)`.

`leastSlack_coupled_suffix_with_residue` and
`leastSlack_coupled_walk_with_residue` retain the residue of
payment plus twice auxiliary excess modulo four. The last
deletion has even selected excess on the two exceptional rows.
The `EvenTerminal` table checks the strengthened base for
weights (4,3) and retains the original five-slack transitions.
The zero-gap root value 2607 exceeds both surviving values 2600
and 2604 of `4p-3J`. The earlier walk theorems continue to use
their original base via the residue-independent bound.

The pinned Lean 4.33.1 source rebuild used `-j1 -M16384` with a
16 GiB process guard. The general dependency chain and all
17 numerical modules compiled, including the separately checked
`Extra22` table. The first smoke invocation from the older build
list preceded the new module. After building the new module and
rebuilding the preceding gate modules, `GeneralImportSmoke`
exited 0. The largest sampled private-memory use was 12,020 MiB
in `GeneralHypothesisEquivalence67`. The final exclusion and
smoke test took 25.8 and 26.1 seconds, with peaks of 11,177
and 11,256 MiB respectively.

The independent memoized replay agreed on all minima and
computed the auxiliary base also by enumerating the permitted
terminal slack, even excess, and bare contacts. All 2,376
order-67 arithmetic cases replayed successfully. The audit uses
only `propext`, `Classical.choice` and `Quot.sound` for the graph
bridge and conclusion.

`Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_23`
takes the same graph hypotheses as `reduced85_high_count_24`,
with `23 ≤ graphHighCount G` in place of 24, and concludes
`False` without a numerical premise. The earlier conditional
bound is retained with its original signature. The new result
gives `graphHighCount G ≤ 22` under those hypotheses.

### Order 85, maximum-excess ties and the 19-inactive certificate

The refined walk minimizes slack and then maximizes selected excess
over the minimizers. If the current gap `g` is below `27+k` at a
nonterminal step, the existing slack estimate makes the selected
slack zero. For each live vertex, its excess is at most
`e+(5-e)*slack` when the chosen excess `e ≤ 5`. At zero slack
this is the tie-break. At positive slack, excess is at most five.
Summing and applying the slack sum identity yields
`energy ≤ N*e + (5-e)*(D-energy)` for any live-count upper bound
`N`. The auxiliary charge is at most the actual energy, so
`18+8*k+z ≤ N*e+(5-e)*g` at that step.

`Order85Feasibility.feasible` implements the necessary recursive
predicate. It is monotone in the gap and the live-count upper bound
by `feasible_mono`. The selected excess is at most six and no larger
than `z`, the backward auxiliary excess. The actual successor gap
is at most `g+14-e`, its auxiliary excess is `z-e`, and the live
count drops by at least one. The walk theorem applies the predicate
at every suffix. It preserves both the cap-five payment recurrence
and the ordinary allowance, and also preserves the earlier
payment-residue interface.

For `I ≥ 19` inactive vertices, the root live count is at most 66.
The endpoint expression has nonnegative coefficient in `I`.
The certificate therefore uses `I=19` and `N=66`. Depths 24 and 25
use global lines `d+195` and `d+185` respectively. All certificates
use exact five-slack potentials. The independent forward-state
replay of the feasibility filter agreed on 26,789 eligible profiles.

| Depth | Feasible eligible profiles | Minimum margin |
|---:|---:|---:|
| 16 | 142 | 2444 |
| 17 | 492 | 1948 |
| 18 | 1291 | 1160 |
| 19 | 3140 | 679 |
| 20 | 3397 | 544 |
| 21 | 3455 | 41 |
| 22 | 3230 | 16 |
| 23 | 2731 | 41 |
| 24 | 2129 | 14 |
| 25 | 1584 | 26 |
| 26 | 1100 | 28 |
| 27 | 684 | 229 |
| 28 | 352 | 608 |
| 29 | 120 | 1009 |
| 30 | 4 | 1506 |
| 31 | 0 | |
| 32 | 0 | |

`Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_19`
concludes `False` from `19 ≤ graphHighCount G` under the same
graph, cap, retained-contact and comparison hypotheses as the
23-high theorem. It has no additional numerical premise and
gives the conditional bound `graphHighCount G ≤ 18`.

The pinned Lean 4.33.1 compiler built all seventeen exact-gap
certificates and their aggregate import. The peak numerical
private memory was 2,644 MiB. The changed graph modules, earlier
23- and 24-high theorems, the new theorem and `GeneralImportSmoke`
also compiled. The bridge peaked at 12,051 MiB under the
16 GiB graph build guard. The final theorem and smoke test took
33.1 and 28.3 seconds with peaks of 11,151 and 11,310 MiB.
The final theorem uses only `propext`, `Classical.choice` and
`Quot.sound`. All 2,376 order-67 arithmetic cases passed replay.

### Order 85, all inactive counts with a separate excess price

`all_slack_energy_bound` proves the live-energy bound for the
maximum-excess minimum-slack choice. A live vertex tied at slack
`s` has excess at most the chosen `e`. A vertex with strictly
larger slack has excess at most `5-s`. The count of the latter
vertices is at most both the live count `h` and the total slack
above `h*s`. The proof uses both bounds before taking their
minimum. On the actual suffix `B ≤ energy`, so the second bound
can be relaxed to `g-h*s`, with `g=D-B`.

`Order85EnergyEnvelope.allows_of_sample` shows that the graph's
actual live count implies the executable endpoint check. The
expression is affine on either side of `g/(s+1)`. It suffices
to check the endpoints of the admissible interval and the two
integer counts around the breakpoint. A Python cross-check
compared the four-point test with direct finite maximization
for 1,296,856 transition envelopes.

`leastSlack_priced_suffix` and `leastSlack_priced_walk` use
this envelope at every nonterminal step. Actual live count is
at most `85-k+j` at suffix depth `j` of a rooted walk of depth
`k`. The transition adds `rho*e`, with `e` the selected excess.
The backward excess increases by exactly `e` there, giving the
root lower bound `Q ≤ weight*p-loss*J+(2*weight-loss+rho)*z`.
The terminal auxiliary excess is zero and the original cap-five
base applies. The previous feasible and residue interfaces use
the same induction at price zero.

The packed certificate checks adjacent gap monotonicity and the
terminal base on each row. For each slack it checks every total
charge at the least admissible selected excess. The nonnegative
price shows that these checks imply all permitted transitions
at larger excess. The generator computes exact minima, with
60000 as the finite sentinel on empty choice sets. The theorem
uses only lower bounds certified by the kernel.

The endpoint check retains the ordinary allowance and the
existing `T` filter at 85 live vertices. The affine inactive
coefficient is nonnegative, so the minimum over inactive counts
is at zero. Depths 16–18 and 31–32 reuse the previous exact
five-slack rows. The twelve intermediate depths use the new
priced rows, with the supplied signed supporting lines.

| Depth | Feasible eligible profiles | Minimum margin |
|---:|---:|---:|
| 16 | 154 | 1692 |
| 17 | 507 | 1492 |
| 18 | 1314 | 248 |
| 19 | 3166 | 656 |
| 20 | 3428 | 604 |
| 21 | 3490 | 836 |
| 22 | 3272 | 240 |
| 23 | 2781 | 328 |
| 24 | 2185 | 434 |
| 25 | 1649 | 616 |
| 26 | 1180 | 116 |
| 27 | 777 | 569 |
| 28 | 449 | 944 |
| 29 | 202 | 1851 |
| 30 | 46 | 2470 |
| 31 | 0 | |
| 32 | 0 | |

`Erdos151.GeneralLower.PaidDeletion.reduced85_excluded`
concludes `False` from `Facts G (defaultParams 85)`, cap 14,
`NoSigning G`, `Complete G`, retained links, contact sources,
and the same comparison inputs as the preceding gates. It has
no high-count, inactive-count or additional numerical premise.
The order-85 cap, witness, contact and comparison inputs remain
conditional. This does not close the unconditional general theorem.

The twelve new tables contain 71,920 entries. The pinned Lean
4.33.1 build compiled every depth and the aggregate import,
rebuilt the general graph dependency chain from source with
`-j1 -M16384`, and passed `General85AllCounts` and
`GeneralImportSmoke`. The largest sampled private-memory use
was 12,194 MiB in the graph bridge and 3,038 MiB in the numerical
modules. The final module and smoke test took 28.1 and 28.3 seconds.
The final theorem uses only `propext`, `Classical.choice` and
`Quot.sound`. All 2,376 order-67 arithmetic cases passed replay.

### Cap 14, ambient orders 85–97

The band certificate indexes its paid potential by terminal order
`m = n-1-k`. The live capacity at suffix depth `j` is
`m+1+j`, independent of the root ambient order. For the priced
orders `54 ≤ m ≤ 68`, the longest root depth is `96-m` at
ambient order 97. Thus the row length is one plus
`381-(18+8*(96-m))+14*((96-m)-j)`. The 15 tables have
177,380 entries, a largest gap of 615, and largest exact entry
69,554. The packed slots use 18 bits.

Orders 66–68 use the ordinary five-slack recurrence. Orders 54–65
reuse the signed lines and excess prices of the order-85 proof
at equal terminal order. The priced checker retains the actual
energy-envelope restriction in the successor. The baseline at
each order from 51 through 96 uses a signed supporting line. The
generator searches integer slopes starting at -15 with twice the
slope below the terminal order, and takes the minimum permitted
intercept over degrees 0–14. The Lean bridge checks validity, not
the optimization objective. The child floor is the existing
strong cap-13 table, its 68–76 extension, and its lift of 486.

The scan uses the actual cap-14 contact right-hand side
`C(n) = (n+1)*(n-27)`, `Dmax = C(n)/18`, and
`Y = (C(n)-18D)/28`. The upper width is `20n+2Y-D`.
The ordinary allowance and the existing tie-break filter are
evaluated at full gaps and auxiliary excesses. A graph-independent
linear relaxation shows that eligibility implies
`4z ≤ C(n)-14*(cost-20n)-32*(18+8k+g)`. This only trims the
scan range and does not identify excesses modulo any integer.
Unpriced terminal orders are ruled out by eligibility or the
tie-break filter; the numerical scan uses no potential there.

| Ambient order | Eligible T-true profiles | Minimum margin |
|---:|---:|---:|
| 85 | 24600 | 116 |
| 86 | 20703 | 1052 |
| 87 | 17102 | 1976 |
| 88 | 13895 | 3064 |
| 89 | 11302 | 4072 |
| 90 | 8769 | 5004 |
| 91 | 7102 | 5872 |
| 92 | 5564 | 6816 |
| 93 | 4390 | 7764 |
| 94 | 3211 | 8916 |
| 95 | 2173 | 9922 |
| 96 | 1383 | 10918 |
| 97 | 815 | 11833 |

An independent memoized replay minimized over every admissible
excess and charge and agreed with the packed-table generator
on all 121,009 eligible profiles and all thirteen minima.

`Erdos151.GeneralLower.PaidDeletion.reduced_cap14_band_excluded`
is one theorem for `85 ≤ n ≤ 97` with `safeSetCap n = 14`,
`Facts G (defaultParams n)`, `NoSigning G`, `Complete G`, retained
links, contact sources, and the original `Nine34` and `Ten`
comparison inputs. It has no high-count, inactive-count, or
numerical premise. The graph adapter is in
`GeneralCap14BandGraph`, and the order-85 theorem remains
available with its original statement.

Pinned Lean 4.33.1 compiled all 46 terminal-order modules and the
certificate index, rebuilt the comparison support module, order-85
regression and new graph adapter, and built `GeneralCap14Band`
and `GeneralImportSmoke` through their actual import closure.
Unchanged dependencies were reused from the earlier pinned builds.
The priced modules peaked at 3,618 MiB of sampled private memory.
The comparison support rebuild peaked at 12,125 MiB under the
16 GiB graph build guard. The final theorem and smoke test took
40.8 and 33.1 seconds, with peaks of 11,314 and 11,563 MiB.
The axiom audit uses only `propext`, `Classical.choice` and
`Quot.sound` for the band theorem. The independent order-67
arithmetic replay passed all 2,376 cases.

### Cap 14, core comparison floors and scalar graph interface

The new core-band adapter uses `ComparisonFloors.validCore13`
on orders through 67. The nine extension lines at orders 68–76
use `validCore12` relabelled and lifted from child orders capped
at 67. Lifting the last row gives the constant floor 464 above
76. The Lean coefficient checks use these same floors. The old
band proof and stronger comparison provider remain available.

`residual_root_eq_graphWidth` uses the ambient edge degree
partition. `raw_terminal_width` then combines walk accounting
with both untrimmed side masses. It gives the exact equality
`graphWidth = 2*(e₀+e₁)+p+2*a`. Its hypotheses are the actual
walk and terminal colouring. `raw_width_contact_eq` expresses
the same graph width in contact variables, and the raw mixed
comparison bound uses nonnegative crossing credit. The old
retained-link comparison entry point now wraps the raw result.

The core endpoint uses one full band scan for every depth. The
18 active terminal orders 54–71 use energy-restricted
potentials. Outside that interval the ordinary baseline and
the existing tie-break filter exclude all profiles. Seven
previous tables have matching weight, loss and excess price and
can be reused. The margin uses at most 60000 even when such a
table supplies a larger value. Fresh rows are checked with the
same saturation and kernel-verified transitions. The original
order-85 shallow-depth proof is absent from the new endpoint.

Independent replay agreed on 161,526 eligible profiles and
minimum margins, in order 85–97:
8, 860, 1636, 2426, 3622, 4598, 5500, 6464, 6620, 5893, 5166,
4439, 3645. The replay independently enumerated all admissible
selected excesses and charges and checked the nine extension
lines against the literal core-12 floor.

The public theorem is
`Erdos151.GeneralLower.PaidDeletion.reduced_cap14_band_excluded_core`.
It takes the order range 85–97, K₄-freeness, `safeSetCap n = 14`,
the graph cap, marked noncolourability, `OrderFloor G 27`, a
witness excess floor of 18, and the scalar bound
`28*X + 18*D ≤ (n+1)*(n−27)`, with `X` and `D` computed on
the original active set. The two witness floors and scalar contact
bound remain structural inputs. The result is conditional.
`reduced_cap14_band_excluded_of_sources` supplies the scalar via
`Facts`, `Complete`, retained links and `ContactSources`. Both
theorems are independent of `Nine34`, `Ten`, and `NoSigning`.

Pinned Lean 4.33.1 compiled all 46 core terminal modules and
the aggregate certificate. The actual `GeneralLower`, both
graph adapters, the previous `GeneralCap14Band`, the final
`GeneralCap14CoreBand`, and `GeneralImportSmoke` all exited 0.
The aggregate, final theorem and smoke test took 6.8, 182.7,
and 33.3 seconds with private-memory peaks of 2,332, 11,341,
and 11,715 MiB respectively. The final builds ran serially
under the 16 GiB guard. Two individual numerical processes
exited without Lean diagnostics on the first attempt; both
passed on retry, with a larger thread stack for terminal 65.

The smoke audit reports only `propext`, `Classical.choice`,
and `Quot.sound` for the raw-width lemmas, core floor, core
exclusion and contact-source wrapper. The independent
order-67 arithmetic replay passed all 2,376 cases.

## Direct cap-14 proof after c20e0954a4

[The proof guide](Cap14Research/README.md) gives the full inequalities,
dependencies, replay commands and the distinction between a literal cap
and an equality with the Ramsey threshold. All new public results are in
`Erdos151.GeneralLower.PaidDeletion`, with internal lemmas in
`DirectBand`. The new entry point is `GeneralCap14Direct.lean`.

```lean
theorem colourable_of_cap14 {n : Nat} {G : SimpleGraph (Fin n)}
    (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14) :
    Erdos151.General.Colourable G

theorem transversal_min_fifteen {n : Nat} {G : SimpleGraph (Fin n)}
    (lo : 85 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min 15 (H n)

theorem noObstruction_cap14_band {n : Nat}
    (lo : 85 ≤ n) (hi : n ≤ 97) (cap14 : safeSetCap n = 14) :
    NoObstruction n
```

`no_witness_of_cap14`, `reduced_cap14_band_excluded_direct`,
`noObstruction_of_cap_le_fourteen`, `safe_min_fifteen`, `safe_cap14_band`
and `transversal_cap14_band` give the witness, actual-cap and safe-set
forms. The proof takes no supplied witness floor, scalar inequality,
contact data, completion, signing, retained links, `Nine34`, `Ten` or
numerical certificate. It does not establish which orders have
`safeSetCap n = 14`. The full target for larger H is still open.
`reduced_cap14_band_excluded_core` and all earlier proofs are unchanged.

### Structural results

With s active vertices, let B sum their ambient bare degrees, A count
the internal part in both directions, E be the induced marked excess,
X the sum of the positive degree excess over 10 off the active set,
and D=6s−B. The identities are `debt_eq_B`, `D14_eq` and `X14_eq`.
For one actual witness Q, `active_bare_lower` proves

    59B ≥ (162+24(n−85))s + 37E + 18 exc(Q) + 96A.

It needs only K₄-freeness and the literal safe-set cap 14.
`active_bare_lower_reduced` improves this with the optional signing
restriction. The all-active case is impossible already from the first
estimate when n≥85. With s≥33, `scalar_large` gives the direct bound
`28X + 18D + 100(n−85) ≤ 4980` for n≥85. `bare_target_large` and
`scalar_contact_large` express the requested bare and scalar versions.

The new proof uses `full_meets` and `meeting_bound` to account for
private repair groups at an arbitrary root. If an anchor misses the
root neighbourhood it cannot itself have full degree. This removes
the completion requirement. `directional_repair` includes missing
bare columns for an arbitrary target. A second estimate uses
`unhit_bound` and `first_contacts` at high degrees. In `budget_total`
the two-step counts are collected by middle vertex. `pure_incoming`
uses the reverse direction to deduct wasted contacts. To count
triangles on the actual union of supports, `witness_triangle_growth`
and `active_rank_extend` apply incident-edge rank to newly covered
vertices. `active_triangle_sum` yields at least 24s+3 exc(Q) ordered
triangles. The sums in `active_reserve_85`, `inactive_nonneg` and
`hit_nonneg` and the exact cancellation of the two edge flows are
the inputs to `CutPrice.bound`.

The direct paid proof bypasses the small-support scalar estimate.
An independent proof for all support sizes is recorded below. The earlier attempt
to deduce an upper budget from a lower repair supply fails in direction.
[The component criterion](Cap14ScalarContactResearch.md) identifies
what arbitrary skew transfers could achieve. Neither those transfers
nor their global budget are used in the direct proof. The separate
`colourable_scalar_fails` shows that a hypothetical colourable
literal-cap host in the band would satisfy the opposite inequality.
It does not exhibit such a host. The final `scalar_contact_of_actual_cap`
in `GeneralCap14SmallScalar` is independent of the exclusion.

### Width argument

`critical_of_witness` and `intrinsic_floors` use the earlier
order-independent `Order67.G11Core.Critical.twenty_one` and
`Critical.excess_eight` to supply 21 and 8. `energy_upper` and
`order_upper` give E<48 and n≤89 in the noncolourable case.
The new walk chooses maximum remaining bare degree among live
vertices. Its current minimum debt r gives payment ≥40−4r.
`debt_erase` bounds the new debt by old debt +6−2r. The monotone
`advance` and `paid_suffix` propagate a lower tracker on an accounting
ceiling through arbitrary live-set losses. On the resulting actual
walk of length k+1, `paid_walk` gives s≥21+k, E≥8(k+1) and
p+2D≥56,108,156,204,248 for k=0,…,4 respectively.

`endpoint_lower` uses `raw_terminal_width` with its nonnegative
crossing credit, both comparison graphs on exactly n−1−k vertices,
and the unconditional core comparison floors. It yields
`W+2D+20k ≥ 2184+36(n−85)` for W=`graphWidth G`.
`width_upper` proves strict inequality in the opposite direction
using seven prices. `DirectBand.exclude` combines these results.

### Verification

All sixteen new modules were compiled from source with the actual
imports, followed by the updated `GeneralImportSmoke`. Pinned Lean
4.33.1 ran serially with `-j1 -M16384 -s65536` and a separate
16 GiB sampled private-memory guard. Baseline dependency objects
were reused, with the source-matching G11 cache before an older
flat cache. An initial exploratory import had resolved an older
private `safe_insert`. Correcting the cache order fixed it.
These results are for the changed sources with full imports,
without a clean rebuild of all historical dependencies.

| Module after GeneralCap14 | Seconds | Peak private MiB |
|---|---:|---:|
| Prices | 204.9 | 2341 |
| Intrinsic | 50.1 | 8894 |
| Contact | 36.6 | 8922 |
| Pool | 42.4 | 8911 |
| ActiveRank | 37.9 | 8922 |
| Repair | 42.9 | 8973 |
| Paths | 39.6 | 8925 |
| Cuts | 38.8 | 8925 |
| Bare | 37.9 | 8917 |
| Hits | 36.1 | 8957 |
| Scalar | 33.3 | 8913 |
| Width | 37.2 | 8927 |
| Walk | 40.4 | 8928 |
| Endpoint | 35.9 | 11355 |
| Boundary | 70.5 | 11343 |
| Direct | 34.8 | 11346 |
| GeneralImportSmoke | 33.6 | 11971 |

All exited 0. The 48 new axiom reports give no dependencies for
13 local checks, only `propext` for the comparison and endpoint
checks, and subsets of `propext`, `Classical.choice`, `Quot.sound`
for the graph arguments. A fresh kernel replay against the baseline
imports accepted all 520 safe declarations, including 407 theorems.
The one compiler-only recursion helper is excluded by Lean's replay
API. The first audit script queried the asynchronous elaborator
index after replay and reported a missing name. Checking the actual
kernel environment verified all names. See `Cap14Research/ReplayDirect.lean`.

`ReplayCap14Direct.py` independently verified the 120 degree bills,
3,060 local patterns, 12 prices, two incidence estimates, 767 scalar
and 4,485 width cases. The largest scalar upper bound is 4980 at
n=85, s=33. The smallest rational width reserve is 20/31 at n=85,
s=21, k=0. All nine extension lines, ten comparison lines and 25
endpoint pairs passed, with equality at n=85 in the five lower
endpoint prices. The order-67 arithmetic regression passed all
2,376 cases with minimum reserve 5. The earlier 161,526-profile
core certificate replay was also preserved.

### Independent witness research

[Order27.md](Cap14Research/order/Order27.md) gives a separate
argument from 59 exterior vertices and a failed-prescription
bound. Its Python head-map certificate verifies 87 templates and
120 drops. The independent C++ enumeration checks 1,977 graphs.
[Density.md](Cap14Research/density/Density.md) gives an intrinsic
argument for excess ≥16 at order ≥27. The replay covers 68
small-link matrices and 882 ten-links with 347 and 160 clauses
respectively. These were the initial computer-assisted arguments.
The direct colourability proof uses none of their new finite tests.
The Lean proof of the order bound uses the stronger prescription
lemma described below.

### Intrinsic excess and the old contact budget

Two further arguments have been checked independently of the endpoint.
The [research notes](Cap14Research/README.md) give the derivations,
proof dependencies and reproduction commands.

```lean
-- Erdos151.GeneralLower
theorem minimal_excess_sixteen {n : ℕ} {Q : SimpleGraph (Fin n)}
    (h4 : Q.CliqueFree 4) (m : Minimal Q) (lo : 27 ≤ order Q) : 16 ≤ exc Q
theorem witness_excess_sixteen {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q) (lo : 27 ≤ order Q) : 16 ≤ exc Q
theorem excess_sixteen_of_order_floor {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (size : OrderFloor G 27) :
    ∀ Q, Witness G Q → 16 ≤ exc Q
theorem no_contact_sources_cap14 {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n → ℕ}
    (lo : 85 ≤ n) (k : G.CliqueFree 4) (cap14 : safeSetCap n = 14) :
    IsEmpty (ContactSources n G r)
```

`GeneralWitness16.lean` and `GeneralWitnessRelabel.lean` use
`Relabel.room` and `Relabel.exists_copy` to put a hypothetical small-excess
counterexample on 67 labels. Only the support is copied. The intrinsic G11
density inequality makes this possible. `Witness16.priceTests` establishes
the link prices via new 8/9-link masks and the existing ten-link tests.
`price_reduction` leaves only q=27, excess 14, maximum degree 11.
`light_covered` uses `path_sixteen`, which gives a prescribed core of
order at least 17, and evaluates the extension with those same price tests. `second_density` forces 324≤322.
No order-67 ambient cap or current contact estimate is used. The 68 small
links are checked in 17 batches. The 88 additional clauses use 159 steps
on 34 links. `Cap14Research/density/MakeFamilies.py` regenerates and compares
the finite search data. Lean verifies each elimination and its application.

`GeneralContactComponents.lean` proves `ContactRouting.feasible_iff` and
`ContactRouting.sources_iff`. Integer charges can be routed along bare paths
exactly when each bare component has nonpositive total demand minus supply.
The global budget remains necessary. `GeneralSafeDensity.lean` proves
`PaidDeletion.SafeDensity.density` on subsets with ambient labels. Deleting
a minimum-degree closed neighbourhood costs at least 14(d+1)−49 ordered
incidences by Mantel. This gives degree sum at least 14n−595 at cap 14.
`GeneralContactBudget.lean` combines this with the repair bills.
`PaidDeletion.DirectBand.floor_over_budget` proves that for n≥85,
K₄-freeness and **literal** graph cap 14, the sum of the floors alone
is at least (n+1)(n−27)+452+54(n−85).
`raw_budget_impossible` adds nonnegative fuel. This proves the old
certificate impossible independently of noncolourability, completion
or the Ramsey value. It does not disprove the desired scalar bound.
`Cap14Research/contact/CheckBudget.py` tests 24 concrete smaller graphs,
346 deletions, 120 repair bills and the budget margin at all 35 orders
85–119. No order-85 example is asserted.

All 21 intrinsic witness files compiled against the actual imports,
serially on pinned Lean 4.33.1 with a 16 GiB limit. Largest finite
checks in seconds / peak private MiB were `LightData` 149.9 / 3595,
`ProgramChecks` 191.2 / 1461 and `MaskChecks` 47.6 / 2772.
`GeneralWitnessRelabel` took 27.8 / 8917 and `GeneralWitness16`
27.8 / 9769. `GeneralSafeDensity`, `GeneralContactBudget` and
`GeneralContactComponents` took 29.6 / 8925, 28.1 / 8913 and 28.3 / 8584.
`GeneralImportSmoke` with all the additions took 32.6 / 11980.
All exited 0. The 17 additional intrinsic and nine contact axiom
reports used subsets of `propext`, `Classical.choice` and `Quot.sound`.

The direct and contact replay accepted 581 safe declarations including
464 theorems (175.4 s / 12816 MiB). The witness replay accepted 533
safe declarations including 384 theorems (356.1 s / 12633 MiB).
The passes share `GeneralCap14Intrinsic`. Four compiler recursion
helpers are skipped across the two runs. The first witness replay
encountered a duplicate autogenerated equation from the small-import
and mathlib environments. `Cap14Research/ReplayDirect.lean` now compares
both type and value for such entries against the baseline. All logical
definitions pass the kernel replay. These builds reuse the compiled
baseline dependencies. They are neither a narrow extraction nor a clean
rebuild of every historical dependency. No legacy proof table changed.

### Order from exterior size and the independent witness pair

The order argument is now complete in Lean. The detailed derivation is in
[Sixty.md](Cap14Research/order/Sixty.md), including the two exceptions in
the ten-position lemma. [Order27.md](Cap14Research/order/Order27.md)
records the earlier independent route through nine positions.

```lean
-- Erdos151.GeneralLower, {n : ℕ} {G Q : SimpleGraph (Fin n)}
theorem minimal_order_or_exterior (k : G.CliqueFree 4) (cap : graphCap G 14)
    (sub : Q ≤ G) (m : Minimal Q) : 27 ≤ order Q ∨ n ≤ order Q + 58
theorem minimal_order_twenty_seven (lo : 85 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 14) (sub : Q ≤ G) (m : Minimal Q) : 27 ≤ order Q
theorem order_floor_twenty_seven (lo : 85 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 14) : OrderFloor G 27
theorem cap14_witness_floors (lo : 85 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 14) :
    OrderFloor G 27 ∧ ∀ Q, Witness G Q → 16 ≤ exc Q
```

* `WitnessOrder/Ceilings.lean`, `Order27.limits_of_exterior`. A subgraph
  with supported minimum degree eight and at least 59 exterior vertices
  has maximum degree eleven. The sum of the excesses over eight of the
  neighbours is at most 12, 12, 6 or 2 for degrees 8, 9, 10 or 11.
  The proof counts exterior vertices with zero, one and multiple
  contacts into a link. Private bare groups share the safe-set budget
  when anchors are removed. The extension tests use ambient labels.
* `Prescription/Sixty.lean`, `Erdos151.Prescription.sixty`. On 67 labels
  suppose a K₄-free graph admits a good unrestricted colouring. If a
  triangle-free set of size at most nine cannot have all its internal
  edges blue in any good colouring, the graph has at least 60 unordered
  edges. Any isolates used in changing labels carry no edges.
  `Prescription.covered_all` checks 7,365 ten-position upper matrices
  and 43,295 references in 16 blocks. Every reference goes backwards,
  with an explicit permutation and edge inclusion. Four-clique, head,
  tripartite and subdivision tests cover all subgraphs of the last
  matrix. The initial checker missed the case of two endpoints pointing
  at a common head. Their triangle is immediate. The corrected check
  and independent `order/Check60.py` agree. No 65-edge bound is assumed.
* `WitnessOrder/Actual.lean`, `Order27.order_of_limits`. For each oriented
  edge (a,b) at a critical star, remove b and minimise the graph on
  which the prescribed colouring is impossible.
  The loss bounds distinguish retaining and dropping the centre.
  The union of the eligible retained subsets eliminates tens after
  elevens have been eliminated. Summing at the remaining eights and
  nines gives the contradiction for order at most 26. Combining the
  exterior dichotomy with n≥85 and then the intrinsic density argument
  gives the pair in `GeneralWitnessOrder.lean`.

These proofs do not invoke either cap-14 exclusion, scalar contact,
completion, or a Ramsey value. The pair (27,16) does not instantiate
the excess-18 premise of `reduced_cap14_band_excluded_core`. The direct
colourability theorem needs only the earlier intrinsic pair (21,8).

### Scalar contact for every nonempty active set

The complete argument, with an integral counterexample to using just
the three aggregate cut inequalities, is in the
[research notes](Cap14Research/README.md). The relaxation has s=27,
E=D=16, X=190 and demand 5,608 at order 85. It cannot be realised.
A pure degree-14 vertex would require at least 37 bare contacts from
its eleven inactive neighbours to the active outsiders. Those eleven
neighbours can supply at most 33. This is why the proof adds a
restriction comparison.

```lean
-- Erdos151.GeneralLower.PaidDeletion.DirectBand
-- {n : ℕ} {G Q : SimpleGraph (Fin n)}
theorem active_energy_sixteen (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) (w : Witness G Q) : 16 ≤ exc (J G)
theorem scalar_of_witness (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) :
    28*X14 G + 18*D14 G + 100*((n : ℤ)-85) ≤ 4920
theorem bare_target_of_witness (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) (w : Witness G Q) :
    108*(supportSize G : ℤ) + 28*X14 G + 100*((n : ℤ)-85) - 4920 ≤ 18*B G
theorem scalar_iff_noncolourable (lo : 85 ≤ n) (hi : n ≤ 97) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) :
    28*X14 G + 18*D14 G ≤ (((n+1)*(n-27) : ℕ) : ℤ) ↔ ¬ Colourable G

-- Erdos151.GeneralLower.PaidDeletion
theorem scalar_contact_of_actual_cap {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 85 ≤ n)
    (h4 : G.CliqueFree 4) (cap14 : safeSetCap n = 14) (cap : graphCap G (safeSetCap n)) :
    CoreBand.ScalarContact G
```

* `GeneralCap14Average.lean`, `restrict_average`,
  keeps t≥2 of s designated positions and all other vertices. At least
  a fraction θ=1−t(t−1)/(s(s−1)) of their weighted load is lost from
  the ordered mass. Greedily remove a position with maximum weighted
  degree. This proof works for arbitrary designated sets, with no
  liveness or payment premise.
* `GeneralCap14Restriction.lean`, `support_comparison`. Use t=26.
  Every such remainder is colourable since any witness in it would
  use at most 26 active positions. If F is the comparison floor at
  order n+26−s, then W≥4F+θ(20s+E−2D). Ambient edge labels are kept.
  `supportFloor_valid` uses 9d+346 at m=79 for 449 unordered edges,
  and the earlier lines at m=80 through 89.
* Two arguments supply E≥16. The individual witness estimate gives
  `scalar_of_witness` independently of any deletion step. For
  `scalar_of_order`, `single_deletion_price` bounds weighted degree
  plus D by 27 whenever deleting that vertex gives a colourable
  remainder. The maximum on the active set would imply
  s(D−7)+E≤2D, impossible at s≥21 and D≥E≥8.
  `survives_max_weight` and the eight-unit energy drop then give
  `active_energy_sixteen`, with no order-27 or excess-16 input.
  This second argument supplies the actual-cap wrapper. It uses no
  numerical assumption, paid walk, or cap-14 exclusion.
* Both use `scalar_of_energy`. At s=27 through 32,
  `GeneralCap14SmallPrices.lean` checks 18,360 local inequalities
  for one common choice of weights. The individual witness only
  pays eight. `GeneralCap14SmallScalar.lean`, `joint_price`,
  `support_checked` and `price_to_scalar` eliminate W. Since θ≤6/16
  and D≥E≥16, the result is strictly below 4921 after adding
  100(n−85). The least rational reserve is 75/403 at n=85, s=32.
  Integrality gives 4920, improving the original target by 68 at
  n=85. For s≥33 the previous scalar prices with the improved
  aggregate floor suffice. `order_upper` limits n to at most 89
  once a witness exists.

At the actual cap, `not_colourable_of_cap` supplies noncolourability.
This explains the distinction from the literal cap 14 in the last
two declarations. No completion, no-signing, retention, component
transfer or raw supply budget is used to infer the scalar inequality.

### Literal-cap counterexample criterion

`GeneralCap14Literal.lean` characterises the literal-cap question
without assuming any value of H in the band. For 85≤n≤97 the scalar
inequality holds for **every** K₄-free graph satisfying `graphCap G 14`
if and only if 15≤H n (`literal_universal_iff`).
Even with `Complete G`, `NoSigning G` and a retained link assignment,
a literal-cap counterexample exists if and only if H n≤14
(`literal_failure_iff`). A failure gives a good colouring, hence a
safe set of size H n. Conversely, `complete_at_H` takes a triangle-free
graph with no independent set of size H n+1 and maximises it under
edge inclusion. Each missing edge has a common neighbour. All edges
are bare, and `empty_retention` supplies the link assignment. If
H n≤14 this is a literal-cap host with strict reverse inequality.
It never satisfies the actual cap H n−1. This conditional construction
does not exhibit any order in the band with H n≤14.

### Final source verification

A second build into an empty output directory checked every new proof
file and the actual import smoke test with full imports. These are the
pinned Lean 4.33.1 executable (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`),
serial `-j1 -M16384 -s65536` and a 16 GiB sampled private-memory guard.
The final successful invocations totalled 2,854.2 seconds. The numbers below
sum their elapsed times and take the maximum sampled private allocation
within each group. The source hashes and import ordering were checked
after the build.

| Source group | Files | Seconds | Peak private MiB |
|---|---:|---:|---:|
| Direct incidence and width | 16 | 659.6 | 11354 |
| Density of safe subsets, budget and routing | 3 | 107.5 | 8924 |
| Intrinsic witness excess and relabelling | 21 | 623.3 | 9773 |
| Prescribed colour and ten-position census | 24 | 658.4 | 1471 |
| Critical witness order and exterior bounds | 13 | 512.4 | 11371 |
| Weighted restriction, scalar estimate and literal cap | 5 | 243.4 | 11388 |
| GeneralImportSmoke | 1 | 49.6 | 12006 |

All 83 modules exited 0 with no warnings. A first attempt at the
one-deletion price left `edgeLine (n-1-0)` and `edgeLine (n-1)`
as unrelated terms in integer arithmetic. An explicit `Nat.sub_zero`
rewrite fixed it. The two proofs of aggregate energy are independent.
The first version of the small-support certificate used 16 both on
the individual witness and on the whole active graph, giving a minimum
reserve 14072/2821 below 4920. Using only eight on the individual gives
the same integer bound with the smaller strict reserve recorded above.

The smoke test includes 114 new `#print axioms` reports. Thirteen are
axiom-free, four use only `propext`, four use `propext` and `Quot.sound`,
and 93 use these two and `Classical.choice`. `Cap14Research/Dependencies.lean`
walks the compiled proof terms. Across all 82 proof modules its 2,348
safe entries, including 1,831 theorem entries, reach 30,350 declarations.
The same three axioms are the entire list. The direct colourability
proof reaches neither new witness proof nor either scalar argument.
The individual excess theorem and the exterior order theorem do not
depend on one another. The two scalar routes share the fixed-size
comparison, but the actual-cap wrapper avoids the intrinsic density
theorem and the witness-pair route avoids the one-deletion argument.
Neither uses a paid walk, `ContactSources` or the general exclusion.
An initial check banning the entire `Order85Numerics` namespace also
banned the definition `Cap14Band.contact n = (n+1)*(n-27)` in the existing
scalar interface. The audit now requires precisely this polynomial
there and rejects all other names in that namespace.

All 12 Python commands in [the reproduction guide](Cap14Research/README.md)
passed, including the old 161,526-profile core replay and the 2,376
order-67 checks. The separate portable C++17 census with assertions
reproduced 1,976 head assignments and the one tripartite exception.
The test of the completion-free estimate includes 21 incomplete graphs,
244 uncovered pairs and 373 roots. It maximises over targets by collecting
positive gains at each bare column. There were 26 tight rows.
`CheckAverage.py` also checked 13,572 actual weighted restrictions and
106,225 one-deletion degree cases. The largest adjusted large-support
price was 14723/3 at n=85, s=33. All tests on smaller graphs concern
specific graph estimates. None claims an order-85 counterexample.

### Consumer tests and verification of earlier proof bodies

The smoke test also checks two definitions by reflexivity. The version
of H in the build is the supremum of independent-set sizes guaranteed
by triangle-freeness. The clique transversal number is the infimum of
sizes of vertex sets hitting every maximal clique of size at least two.
Three consumers use the new results with H n≤15, with the scalar
inequality written out using `graphPureExcess` and `graphDebt`, and with
the individual bound written as `16 ≤ twice Q - 8 * (order Q : ℤ)`.
Only these five examples were added after the source reviews. The
82 proof source hashes were unchanged.

The additional checks used the same serial configuration. The build
used the previous compiled dependencies and was not a clean compilation
of all historical sources. Eight older objects had timestamps predating
their source files. Fresh builds of `Order85Numerics` and
`Order85High23Numerics.Depth16` through `Depth22` agreed with the
cache on all 298 safe declaration types and bodies. None of those
modules occurs in the project dependency list for the new proofs.

The first version of `ReplayClosure.lean` started with Mathlib. It read the
project objects as data, collected the declarations referenced in the
new proofs and sent them to the Lean kernel in dependency order.
It checked the full private view of each split module once. Reading
all views as separate definitions initially gave a spurious conflict
between exported and private versions of the same declaration.
The checker rejects mismatched definitions, missing dependencies,
project axioms and dependencies on unsafe or partial declarations.
No project module is an import of the starting environment.

The kernel checked 9,433 earlier declarations in 226 modules. These
comprised 5,002 declarations in 82 modules from the G11 build,
4,104 in 132 `order67_lean` modules, 301 in eight other project modules
and 26 in four formal-conjectures modules. Each of the 82 matched
the G11 manifest on both object hash and source hash, allowing
normalisation of CRLF to LF on 51 source files. All 226 have
corresponding source files. Only H is needed from the official
problem module.

The transitive replay then checked 2,346 distinct new safe declarations,
including 1,829 theorems. Two entries in the smoke inventory were copies
of earlier generated equations. `Bool.toNat.eq_1` occurs in Batteries
and `Erdos151.Order67.Failure.headPaint.eq_1` in the original
`order67_lean.failure65.Orient`. The total, including
the earlier modules, is 11,779 declarations and 7,982 theorems. This
took 3,622.4 seconds and peaked at 15,011 MiB of private memory.
The six compiler-only recursion helpers play no role in the proof terms.
The separate dependency audit took 60.2 seconds and peaked at
12,263 MiB. Adding the smoke examples left the axiom output unchanged.
The last five modules also passed a separate replay against the
existing dependency environment. This checked 120 safe declarations,
including 111 theorems, in 139.8 seconds at 12,850 MiB peak. These
figures are separate from the fresh source build.

#### Replay from Lean with a smaller memory footprint

After the successful replay from Mathlib, the final
`Cap14Research/ReplayClosure.lean` reduces the starting environment to
Lean itself. An independent inventory without a module list read 11,874
modules outside Lean and selected 891, including all 82 new proof
modules. It took 44.6 seconds and peaked at 11,075 MiB. The other 809
module names form `Cap14Research/ReplayModules.txt`. The list limits
object loading. The checker always starts from every safe declaration in
the 82 proof modules and follows the constants in types and proof terms.
In a negative test, removing `Order67G11CoreEight` from a private copy of
the list failed on the missing `Critical.excess_eight` declaration.

The new run replayed 21,761 declarations in 809 earlier modules,
including 14,799 theorems, followed by the 2,346 new declarations.
That checks 24,107 declarations in total, including 16,628 theorems.
It took 3,876.1 seconds and peaked at 7,117 MiB. Compared with the
replay starting from Mathlib, this additionally checks 12,188
declarations in 572 Mathlib modules, 139 in ten Batteries modules
and one from Aesop. The inventory and replay
with the list found the same six group counts as the discovery run.

Two details matter for reproduction. The module component `151` in
`FormalConjectures.ErdosProblems.151` must be read as a string, since a
numeric name node is invalid as a Lean import. Also, two library
modules can generate the same private equation with different proofs.
A check requiring matching bodies for every library duplicate encountered
this at `Nat.factorial.eq_def`. The final checker follows Lean's replay rule
for those theorem duplicates. It compares names, types, universe
parameters and mutual names, then checks the selected proof when it is
used. Duplicates generated in the new source must match on the proof
term as well. Only the two earlier equations named above needed this
treatment.

## Literal cap 15 after d63fba2af6

This work starts from `d63fba2af6c2902a9805279b47ced38aed23ec67` on
`general-n-parametric-theorem`. The [cap-15 proof notes](Cap14Research/Cap15.md)
give the combinatorial arguments, finite inequalities and boundary example.
The [reproduction guide](Cap14Research/README.md#reproduction-and-separate-research)
lists the source build and kernel checks.

### Statements

The following declarations are in
`Erdos151.GeneralLower.PaidDeletion`, with `{n : ℕ}` and
`{G : SimpleGraph (Fin n)}`. The cap in these statements bounds the
actual safe sets of G. It makes no assumption on `safeSetCap n`.

```lean
no_cap15_of_101_le (lo : 101 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 15

colourable_of_cap15 (lo : 95 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 15) : Erdos151.General.Colourable G

transversal_min_sixteen (lo : 95 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min 16 (Erdos151.H n)

transversal_of_H_le_sixteen (lo : 95 ≤ n) (small : Erdos151.H n ≤ 16)
    (h4 : G.CliqueFree 4) : G.cliqueTransversalNumber ≤ n - Erdos151.H n

sixteen_le_H_of_99_le (lo : 99 ≤ n) : 16 ≤ Erdos151.H n

no_cap15_of_99_le (lo : 99 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 15

safe_sixteen_of_99_le (lo : 99 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S, 16 ≤ S.card ∧ Erdos151.Order67.Safe G S

transversal_sixteen_of_99_le (lo : 99 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 16
```

The earlier cap-14 conclusion from order 85 is unchanged. The new
bound proves the full K₄-free target at n ≥ 95 when H(n) ≤ 16.
The lower bound H(n) ≥ 16 from order 99 does not imply this upper
bound. The cap-15 argument leaves orders 85–94 open. Higher Ramsey
thresholds and the unrestricted Erdős 151 conjecture remain separate.

### The shortcut

`GeneralCap15Shortcut.lean` stands on the two earlier modules
`GeneralCap14Direct` and `GeneralSafeDensity`. It compiled separately
against the objects at d63fba2. It can be used without the new walk or
any of the later comparison improvements.

* `NonNeighbours.cap_comap`, `width_comap` and `width_on` transfer
  the inherited cap and the width of the actual induced graph.
  Restriction here may turn a marked edge into a bare one.
* `NonNeighbours.edge_sum` bounds the total contribution of an
  oriented edge across all non-neighbourhoods by 2(n−dₓ−dᵧ) when
  n ≥ 5C and every degree is at most C. For a marked edge, the
  additional cost of becoming bare is confined to neighbours of a
  fixed third vertex. For a bare edge, its endpoint neighbourhoods
  are disjoint.
* `NonNeighbours.width_sum_le` gives the bound 2Σₓdₓ(n−2dₓ).
  `cap14_width` uses `colourable_of_cap14` and two copies of the
  85-vertex comparison floor 551. At order 101 every non-neighbourhood
  has at least 85 vertices and cap at most 14. Its width is at least
  2204, while the mean is at most 2130. `impossible101`,
  `lift_exclusion` and `no_cap15_of_101_le` finish the proof.
  The alternative marked-edge and triangle count gives the proposed
  gap of 784 in the independent replay. The Lean proof uses the
  width inequality throughout.

### Direct proof at 95–100

The proof of `Direct15.exclude` uses the preceding shortcut for
n ≥ 101. At smaller orders it uses the following new estimates.

* `GeneralCap15Witness.lean` proves `GeneralLower.order_floor_cap15`
  and `GeneralLower.excess_floor_cap15` from the order, K₄-freeness and
  literal cap. A witness on at most 23 vertices leaves at least 72
  exterior positions. `Order27.exterior_family_seven`,
  `Order27.seven_checked` and `Order27.limits_of_exterior_seven` give
  the old `Order27.Limits` for that putative small witness. The existing
  `Order27.order_of_limits` rules it out. This proves a floor of 24.
  `GeneralLower.minimal_excess_fourteen` is intrinsic to a K₄-free
  minimal witness on at least 24 supported vertices. If its excess is
  too small, parity, the pressure bound and the square bound conflict.
* `GeneralDirectWalk.lean` selects a vertex of maximum current payment.
  `DirectBand.reserve_erase` uses both orientations of a lost internal
  bare edge to pay for the increase of surviving deficits.
  `weighted_suffix` and `weighted_walk` give an explicit affine bound on
  the payment for arbitrary cap and witness floors. The ambient
  classification of every surviving edge is fixed in this proof.
  `GeneralWalkRank.lean` proves `walk_triangle_rank` backwards on the
  same walk. Each earlier witness produces at least eight extra units
  of twice the triangle count over the contribution of its new vertices.
* `GeneralActiveLoad.lean` proves `walk_active_load`,
  `sides_active_load` and `mixed_terminal`. The set being charged is
  the set of original active vertices still present. These estimates
  use `raw_terminal_width`, including its crossing credit.
  `GeneralCap15Endpoint.lean` proves `Direct15.endpoint_lower` using
  the payment bound and two different supporting lines for the active
  and inactive degree sums. At order 100 the separate comparison floor
  of 1100 edges already beats the maximum 750, giving
  `no_cap15_of_100_le` and its safe-set and transversal corollaries.
* `GeneralDirectPrices.lean`, `GeneralCap15Prices.lean` and
  `DirectBand.WalkPrice.bound` combine the directed repair estimates
  with `hit_at_sum`, the first-contact bound on the reverse cut. The
  multipliers apply to actual counts in the host. The two signed
  crossing flows sum to zero. `Direct15.length_bound` proves there
  are at most ten deletions. `margins_checked` and `width_upper`
  give the strict reverse of the bound in `endpoint_lower`.
* The shared repair, path, cut, triangle and comparison lemmas now
  accept the needed cap or rank parameters. The older cap-14 results
  are preserved. There is no assumption of completion, signing,
  retention, a high count, scalar contact, Nine34, Ten or an external
  optimisation certificate.

### Strengthening the comparison at order 99

`GeneralComparison49.lean` proves `Deficiency.regular40` and
`Deficiency.floor49`. In the equality case with 181 edges, 30 vertices
have degree seven and 19 have degree eight. If an eight has just three
neighbours of degree seven, deleting its closed neighbourhood leaves
a 6-regular graph on 40 vertices. This gives 27 two-step walks to
sevens, against a lower bound of 30. Hence every eight sees at least
four sevens. Counting incidences with sevens gives 226 ≤ 210.

This extra edge propagates by ordinary supporting lines.
`GeneralCap15NinetyNine.lean` proves `Deficiency.floor59`,
`floor70` and `floor84` with bounds 263, 367 and 533 respectively.
At order 99 the total degree deficit from 15 is odd. By
`Deficiency.odd_impossible`, every vertex with positive deficit needs
more than half the total in its neighbourhood. Two adjacent such
vertices have disjoint neighbourhoods. This proves
`Deficiency.impossible99` and `indep_sixteen_of_99_le` without the
colourability result. The K₄-free corollaries use both arguments.

### Diagnostics and limitations

An initial use of a uniform comparison floor and the payment bound
alone left nonpositive margins at 95. Tracking the original active
degrees, counting triangles along the whole walk and using the extra
reverse inequality resolve those rows. At 94 even a last witness
with the same hypothetical floors 24 and 14 can pass the summed
tests. The documented arithmetic example has W = 2586, payment 44,
and comparison sizes 635 and 636 edges. It meets the full summed
child costs. A separate count of inactive incidences would require
210 against 168 and rules out this particular histogram in an actual
host. The example diagnoses a loss in the relaxation. It supplies
neither a graph nor an exclusion at order 94.

### Source build, independent checks and dependency audit

The full serial build used the pinned Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` and formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It used
`-j1 -M16384 -s65536` and a separate 16 GiB private-memory guard.
Each of the 93 proof modules and `GeneralImportSmoke` was compiled
from source in this run, using unchanged earlier dependencies.
The output directory was initially empty. Compilation resumed by
source hash, invalidating dependents when a source changed. The final
SHA-256 check matched all 94 files. All returned exit code 0 with
no warnings. Summing the last successful compile time per module
gives 6,416.1 seconds, including 69.6 seconds for the final smoke test.
Peak private memory was 12,015 MiB in that test. The first combined
order-99 draft named the implicit argument `N` instead of `n`.
The corrected separate modules and all consumers passed.

* `ReplayCap15Direct.py` checks 1,024 padded five-vertex graphs.
  There are 388 equalities in the width bound and 780 surviving
  edge occurrences that change from marked to bare. It independently
  checks 752 group inequalities, the corresponding integer knapsacks,
  136 repair costs, 15 prices on 3,966 patterns each, 21 cap-14
  and 16 cap-15 comparison lines, 960 mixed degree tests and the
  payment bonuses. All 4,200 triples (n,s,k) pass with minimum
  rational width margin 55404/47125 at (95,29,5). The script also
  checks the equality arithmetic at 40 and 49, propagation through
  59, 70 and 84, and every deficient degree at 99.
* `ReplayCap14Direct.py` passes all 2,376 order-67 arithmetic cases
  with minimum reserve 5. `GenerateOrderCap14CoreBand.py --check`
  passes all 161,526 earlier profiles with minimum margin 8.
  `Cap14Research/contact/ProbeActiveScalarExamples.py` passes 224
  target sets and 373 roots on 21 incomplete hosts. No files under
  `order67_lean/` changed.
* `Cap14Research/Dependencies.lean` audited all 2,874 safe entries
  in the 93 proof modules, including 2,236 theorem entries. It
  reached 31,001 declarations, with only `propext`,
  `Classical.choice` and `Quot.sound`. It ran in 115.8 seconds
  at 12,275 MiB. The smoke outputs agree. There are no executable
  `sorry`, `admit`, `native_decide` or new axiom declarations in
  these sources. The dependency checks include the independence of
  the shortcut from the new walk, of the Ramsey bound from both
  colourability results, and of both direct proofs from the conditional
  comparison and scalar-contact packages.
* The smoke test printed 317 axiom reports, including 14 axiom-free
  declarations. The other reports use subsets of the three axioms
  above. `ReplayDirect.lean cap15` replayed the nine modules from
  `GeneralDirectWalk` through `GeneralCap15NinetyNine` using cached
  imports. The kernel checked 404 safe entries including 324 theorems
  in 528.3 seconds at 13,114 MiB. The one skipped compiler helper was
  `bonus._unsafe_rec`. The logical definition of `bonus` was checked.

### Cached imports and transitive replay

The earlier audit recorded source hashes for 226 dependencies from
the project and formal-conjectures. All still match. All 82 G11
objects with earlier SHA-256 receipts also match. The ordinary build
loaded those objects without running their finite decisions again.

`ReplayClosure.lean inventory` searched 11,885 modules outside Lean
in 62.0 seconds at 11,086 MiB. It agreed with `counts` (30.1 seconds
at 3,570 MiB) on all seven groups. Together the 812 upstream modules
and 93 proof modules cover 24,755 distinct declarations, including
17,104 theorems. The upstream list adds only three Mathlib modules
since the cap-14 replay. These are `Combinatorics.SimpleGraph.Copy`,
`Data.Nat.Factorial.Basic` and `Tactic.NormNum.NatFactorial`.
The study contributes 2,872 distinct declarations after accounting
for earlier copies of `Bool.toNat.eq_1` and
`Erdos151.Order67.Failure.headPaint.eq_1`.

The full `ReplayClosure.lean` run started with Lean itself. The kernel
rechecked all 21,883 upstream declarations, including the order-67
decisions, and then all six study groups. All 24,755 declarations
passed. The run returned exit code 0 in 5,567.2 seconds with peak
private memory 7,133 MiB. The upstream portion took 2,924.6 seconds.
The [cached build instructions](Cap14Research/README.md#using-a-cached-build)
separate the ordinary build, dependency audit, inventory and optional
kernel checks. Reusing unchanged imports avoids repeating the upstream
decisions on routine edits.

A local SHA-256 inventory taken during the replay matched again
after exit. It covered 10,451 files, including all 906 module sources
and primary objects (the 905 above plus the smoke test), their
available private and server parts, the audit inputs and the pinned
toolchain files. This comparison took 157.7 seconds. The inventory
covers the selected proof dependencies. It does not certify every
unreferenced file in the wider elaboration environment. The cache
and its machine-specific receipt stay outside the repository.

## Order 94 after d31d70ef05

Starting point `d31d70ef0512e12e77a5816f26d4a4831001cb51` on
`general-n-parametric-theorem`. The [order-94 proof notes](Cap14Research/Cap94.md)
give the graph counts, price inequalities, failures of weaker steps
and numerical margins. The [build instructions](Cap14Research/README.md#reproduction-and-separate-research)
cover the new files and the earlier groups.

### Main result

[`General94Direct.lean`](General94Direct.lean) proves the following
in `Erdos151.GeneralLower.PaidDeletion`. Here `{n : ℕ}` and
`{G : SimpleGraph (Fin n)}` are implicit.

```lean
colourable_of_cap15_94 {F : SimpleGraph (Fin 94)} (free : F.CliqueFree 4)
    (cap : graphCap F 15) : Erdos151.General.Colourable F

colourable_of_cap15_from_94 (lo : 94 ≤ n) (free : G.CliqueFree 4)
    (cap : graphCap G 15) : Erdos151.General.Colourable G

transversal_min_sixteen_from_94 (lo : 94 ≤ n) (free : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min 16 (H n)

transversal_of_H_le_sixteen_from_94 (lo : 94 ≤ n) (small : H n ≤ 16)
    (free : G.CliqueFree 4) : G.cliqueTransversalNumber ≤ n - H n
```

The cap bounds all safe sets of the host. There are no input witness,
contact, comparison, high-count or finite arithmetic hypotheses. The
uniform statement uses the earlier `colourable_of_cap15` above 94.
The safe-set and obstruction forms are `safe_min_sixteen_from_94` and
`noObstruction_of_cap_le_fifteen_from_94`. The latter takes
`safeSetCap n ≤ 15`. A guaranteed 16-set still starts at 99.
This step leaves both the value of H at 94 and the unrestricted
Erdős 151 problem open here.

### Structural changes

* [`GeneralInactiveIncidence.lean`](GeneralInactiveIncidence.lean)
  gives `DirectBand.priced_paths`, `demand_le_neighbours`,
  `demand_le_supply` and `inactive_incidence`. The target set and
  four offsets can be chosen independently. The positive part is
  taken at each source before summing. The available supply counts
  only actual first-edge incidences to outside sources. The generic
  hypothesis `Covers C cost` is discharged at 15 by `Direct15.covers`.
  [`five_twos_le_six_threes` and `histogram94_impossible`](General94Contact.lean)
  show why the earlier relaxed example cannot occur. Its doubles
  need 210 triple incidences and its triples need another 84 among
  the same 168 positions. The final bound uses all local patterns,
  without the example's row restrictions.
* [`Order27.floor24_of_cap15`](General94Floors.lean) eliminates
  order 23 by the exterior envelope and the counts of lights and tens.
  [`Order27.witness_profile`](General94Profile.lean) gives excess
  floors 24, 20, 18, 18 and 16 at orders 24, 25, 26, 27 and ≥28.
  [`density_through_27` and `twenty_at_27`](WitnessOrder/SmallDensity.lean)
  also exclude the old 27-vertex, 117-edge holdout with degree cap 15.
  These proofs use the 67-label link census via relabelling, with
  prescription failure bound [`sixty_twelve`](Prescription/Twelve.lean).
  The old order-67 sources and tables are unchanged.
* The first proposed uniform light-vertex charge failed on four
  source masks of the seventh eight-link. The corrected
  [`weighted_checked`](WitnessOrder/WeightedMasks.lean) proves that
  one selection forces seven survivors in each exception.
  [`sharp_eight_charge`](WitnessOrder/SharpReceipts.lean) guarantees
  a receipt of 24, or 23 when there are at least five degree-nine
  vertices. [`ratio_thirteen`](WitnessOrder/SharpDensity.lean)
  retains their separate contribution. The exceptional branch gives
  69q+40 ≤ 77E, impossible at q = 24 and E = 22 by two units.
* [`DirectBand.profiled_walk`](General94Walk.lean) selects the excess
  floor from the last possible witness size s−k. The terminal graphs
  retain both the total degree on surviving original active vertices
  and their internal edge mass. [`walk_internal`](Cap94/Inside.lean)
  removes at least sixteen internal incidences per step.
  [`Tagged.cut_children`](Cap94/Deficiency.lean) counts survival of
  an oriented edge in the closed-neighbourhood deletions.
  [`Tagged.comparison_94`](Cap94/TaggedGraph.lean) iterates this
  inequality three times on each comparison side. All seeds are
  tied to existing edge floors by `seeds_agree`.
* [`DirectBand.At94.price_bound`](Cap94/CutBound.lean) sums the host
  constraints including the new incidence and exterior terms.
  [`At94.lower`](Cap94/Endpoint.lean) combines the two tagged sides,
  raw width and the payment of this same walk. [`At94.short_walk`,
  `incompatible` and `exclude`](Cap94/Gate.lean) use
  `depth_checked` and `margins_checked` to close all lengths.

### Arithmetic and regressions

[`ReplayCap94.py`](ReplayCap94.py) independently reads the Lean data.
The replay passed the seven light links, 5,859 source and exit checks,
244 small degree profiles at order 24, 423 comparison rows tested at
all 93,708 integer degree and membership cases, 35 cut prices at 3,966
rows each, 63 depth checks and 601 endpoint checks. The tightest width
margin was 4822988805201/18125000000000 at s = 33 and k = 5. Removing
the incidence term with all other prices fixed and recomputing the
local maxima gives −16.515614066 there. The test measures the effect
in this certificate only.

The earlier `ReplayCap15Direct.py` and `ReplayCap14Direct.py` also
passed, including 4,200 cap-15 triples, 4,485 cap-14 width checks and
the 2,376 order-67 arithmetic cases with minimum reserve 5.

### Standalone builds and dependency checks

Used the pinned Lean 4.33.1 build
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with `-j1 -M16384 -s65536`
and a separate 16 GiB private-memory guard. Unchanged imports were
reused after matching 10,446 files and seven evidence logs against
the local d31d70e replay record. The previous smoke source and four
audit files were outside this match because the current pass updates
them. The compiled smoke test was replaced.

* All 45 new proof modules and `GeneralImportSmoke` compiled separately
  with the actual project imports, exit 0 and no warnings. The last
  successful run of each new proof file totalled 5,807.5 seconds.
  The slowest was `Cap94.CutData` at 1,637.8 seconds. Peak build
  memory was 12,757 MiB at `WitnessOrder.WeightedMasks`. The smoke
  test took 89.2 seconds at 12,037 MiB. Its 331 axiom reports included
  14 axiom-free declarations. The others used only subsets of
  `propext`, `Classical.choice` and `Quot.sound`.
* An earlier combined link-mask test in a development session hit
  the memory guard. Splitting the proof by chart and replacing the
  false local bound by the five-nines case kept the final check below
  the limit. The independent arithmetic uses no external solver.
* Source, object and log checks matched all 46 rebuilt modules.
  A scan of the study, smoke and audit sources found no executable
  `sorry`, `admit`, `native_decide` or new axiom declarations.
  [`Dependencies.lean`](Cap14Research/Dependencies.lean) checked
  4,119 safe entries including 3,195 theorem entries across the 138
  proof modules. The combined audit reached 32,274 declarations and
  only the three standard axioms. It passed in 151.5 seconds at
  12,299 MiB. It requires the incidence estimate and witness profile
  in the order-94 proof and excludes the previous colourability
  theorem, scalar-contact package, signing, retention, Nine34 and Ten
  from that proof. The uniform corollary uses both order ranges.
* The first separate replay stopped on a generated equation already
  present in the imports. [`ReplayDirect.lean order94`](Cap14Research/ReplayDirect.lean)
  now checks both copies of each repeated equation for matching names,
  universes, types and proof terms. Only `PathRank.bits.eq_1` and
  `PaidDeletion.cutMass.eq_1` repeated in this group. The kernel
  rechecked all 1,243 distinct safe declarations, including 957
  theorems, in 2,238.1 seconds at 14,542 MiB. No compiler helpers
  were skipped in this group.

### Transitive replay at order 94

Full discovery read 11,930 modules outside Lean and reached 951,
including 813 upstream modules and 138 proof modules. The fast
inventory agreed after adding `order67_lean.master.LateGuards` to
[`ReplayModules.txt`](Cap14Research/ReplayModules.txt). The additional
entry supplies an earlier copy of the generated equation for `bits`.
The proof of that equation is identical. No earlier proof file changed.

The transitive kernel run, starting from Lean itself, rechecked
**26,026 declarations**, including **18,085 theorems**. Of these,
21,911 declarations came from upstream and 4,115 from the seven
study groups. The final group took 2,013.2 seconds. The complete run
returned exit code 0 in 7,811.6 seconds at 7,330 MiB peak private
memory. Both [the replay tool](Cap14Research/ReplayClosure.lean) and
the smoke test used the pinned compiler.

A SHA-256 inventory matched before and after replay on all 10,543
selected source, object, audit and toolchain files. This included
the 951 modules, the smoke test and the available private and server
parts. The final comparison took 163.2 seconds. The inventory covers
the proof closure. Unreferenced elaboration inputs lie outside its
scope. The machine-specific receipt and build objects stay outside
the repository.

## Order-93 witness floor after c7df1b3482

Baseline `c7df1b3482c18f81d5db02a44ba843aacfda61af` on
`general-n-parametric-theorem`. [General93Witness.lean](General93Witness.lean)
imports `General94Floors` and exports the following result in
`Erdos151.GeneralLower.Order27`.

```lean
theorem floor23_of_cap15 {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 93 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 15) :
    OrderFloor G 23
```

The conclusion is $23\le\operatorname{order}(Q)$ for every
`Witness G Q`. The cap is literal. There is no hypothesis about
$H(n)$, existence of a witness, a degree census or a numerical
certificate. [GeneralImportSmoke.lean](GeneralImportSmoke.lean) applies
the theorem to a witness at exactly 93. The additional result is a
support bound. The proved threshold for cap-15 marked colourability
remains 94.

### Proof and checks of the degree counts

* At most 21 supported vertices leave at least 72 exterior vertices.
  `limits_of_exterior_seven` and `order_of_limits` would force at
  least 27. At 22 there are at least 71 exterior vertices, enough
  for `envelope94` with parameter zero. `excludes_22` uses
  `Relabel.exists_copy` and `envelope_copy` to move the witness to
  67 labels while preserving its supported order, edges and link loads.
* `envelope_sum` generalises the pooled inequality to any support
  order $q$ satisfying that envelope. It gives $11E+3T\le13q$,
  counting degrees at least ten in $T$. The excess $E$ is
  `load Q (sites Q)` by `total_load` and `Relabel.mass_size`.
  At 22, $2e=176+E$ gives at most 101 unordered edges.
  `small_top` bounds supported degrees by ten.
* `no_order22` uses `responds67`, `eight_survives`, `four_tens`,
  `nine_tens` and `ten_light_limit`. Writing $L,N,T$ for the
  counts at 8, 9 and 10, this gives $4L\le3T$ and
  $3(N+L)\le10T$. The kernel checks `order22_profiles` by
  integer arithmetic using the pooled inequality, $L+N+T=22$
  and even $E=N+2T$.
* `link_ten_balance` expresses the load as degree minus adjacent
  lights plus adjacent tens. `ten_no_ten` uses the exceptional
  ceiling seven to show a ten with a ten neighbour needs four
  lights, contradicting the limit three. A nine has load at most
  eleven and hence at most two more tens than lights.
  `ten_cut_bound` sums over the non-tens and cancels the light
  incidences by `cross_comm`. The resulting $10T\le8L+2N$
  rules out both rows.

| $(L,N,T,E)$ | Demand from tens | Upper bound |
|---|---:|---:|
| (4,12,6,24) | 60 | 56 |
| (5,10,7,24) | 70 | 60 |

### Next gate, research only

[Order93.md](Cap14Research/Order93.md) records dependencies, proof
sketches and failed bounds. [ReplayWitness93.py](ReplayWitness93.py)
independently enumerates the two rows above and emits the full
projected vectors at 23 and 24. The latter are arithmetic survivors.
No graph realization is asserted.

The exterior at 23 has size 70 and supplies `Envelope Q 1`. At 24 it
has size 69 and supplies `Envelope Q 2`. The stronger order-94 profile
does not follow from these inputs as written. In particular the two
alternatives of `ratio_thirteen` both allow $(q,E)=(23,22)$.
A separate calculation on seven eight-link charts and 651 small
source masks rules this row out on paper. No mask covers all
selections at 103 or 104 edges, while six pass at 105. At 24,
excluding degrees 12 and 13 requires different local arguments.
The first remaining Lean task is to certify the excess improvement
at support 23. The research profile would give 24, 24, 22, 20, 20
at support orders 23 through 27 and at least 16 thereafter. These
improvements are not premises or conclusions of the new Lean theorem.
The deletion profile, payment denominator and tagged comparisons
for order 93 still need separate work.

A [second research replay](ReplayWitness93Links.py) gives an alternative
route to ruling out support 23 altogether, described in
[Order93Links.md](Cap14Research/Order93Links.md). It first improves
the degree-eleven exterior bound by one. It then checks three inequalities
on the original 7, 61 and 882 link charts. Respectively 480, 116 and
76 degree labellings pass the local tests, with maximum inequality
violation zero in each class. Summing and using the triangle rank
would force $1794\le64E-N\le1792$. The exterior improvement, the
local labelling inequalities and their sum have **not** been checked
in Lean. This route could replace the excess calculation at 23.
At 24 even the smallest remaining excess gives 108 edges, outside
the 106-edge bound used at 23. The note gives the exact degree ranges
still admitted by the additional order-24 tests. No support-24
exclusion or order-93 colourability claim follows.

### Verification on 26 December 2026

Pinned Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`),
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Serial Windows runs used
`-j1 -M16384 -s65536` and a 16 GiB private memory guard.
[Reproduction instructions](Cap14Research/README.md#reproduction-and-separate-research)
include the new module and replay group. All six commands below
returned exit code zero.

| Check | Seconds | Peak private MiB |
|---|---:|---:|
| General93Witness | 69.5 | 11,415 |
| GeneralImportSmoke | 70.0 | 12,039 |
| Dependencies | 124.3 | 12,301 |
| ReplayDirect order93 | 65.1 | 11,691 |
| ReplayClosure counts | 28.3 | 3,594 |
| ReplayClosure inventory | 56.2 | 11,110 |

Both affected modules were compiled against the actual full imports.
The unchanged dependencies used the verified order-94 cache. A separate
development session peaked at 13,491 MiB. The smoke test had no
warnings or errors. Of 337 axiom reports, 14 were axiom-free, the
rest used subsets of `propext`, `Classical.choice` and `Quot.sound`.
The new theorem used all three. The changed Lean sources introduced
no executable `sorry`, `admit`, `native_decide` or axiom declarations.

* The theorem audit reached 25,294 declarations. It requires the
  specific order-22 profile, cut, local census and exterior lemmas
  and rejects dependencies on the order-94 profile, the existing
  colourability theorems and the old scalar and contact packages.
  The combined audit of 139 proof modules covered 4,173 safe
  entries including 3,247 theorem entries, reaching 32,328
  declarations with the same three axioms.
* The kernel rechecked all 54 new declarations, including 52
  theorem entries, over `General94Floors`. Full discovery read
  11,931 modules outside Lean and reached 952. The fast and full
  inventories agreed on 813 upstream modules and all eight group
  counts. The previous from-Lean transitive replay was reused
  for the unchanged objects. This run did not repeat that two-hour
  replay.
* Before edits, all 10,543 entries of the previous SHA-256 inventory
  matched. After the build, 10,539 unchanged entries still matched.
  Four tracked inputs changed, the smoke source and three audit
  scripts. The new local receipt includes the rebuilt objects and
  evidence, with 10,557 files and digest
  `2d9fa684720dd9c0d84e7c7c5b5e6c8d214236a0cfb3c17546b9e33122e143ca`.
* `ReplayCap94.py` passed all 601 endpoints, 93,708 tagged cases
  and 3,966 cut patterns. `ReplayCap15Direct.py` passed 4,200 triples.
  `ReplayCap14Direct.py` passed all 2,376 order-67 cases with minimum
  reserve five. Both research scripts passed with Python assertions
  enabled. No file in `order67_lean/` or earlier proof certificate
  was changed.

### SHA-256 of the changed inputs

These hashes use the UTF-8 LF bytes in Git. Local objects, logs
and machine paths are excluded from the commit.

| File | SHA-256 |
|---|---|
| `Cap14Research/Dependencies.lean` | `36f6dd5a02abb9be5cad1258f03fa73d3141bea2485630941c9b52698d6d7860` |
| `Cap14Research/Order93.md` | `3c4378f12820858ec74be9330994472e41d0e93d5b371a34f1cbce12bf2c25c2` |
| `Cap14Research/Order93Links.md` | `fb2a85f7f34a2f6ba9e23d47e6e40a244d82e637087a282a9c4890daae0d5c1f` |
| `Cap14Research/README.md` | `6644c564947c49ef7da786fe46397bed9fc844e03d30b3ca3ebef66df011a302` |
| `Cap14Research/ReplayClosure.lean` | `9161ee1db9e3459d2bd58d742d11cdbb73fabc9a39c6df4caba8b8dc0f95bb1f` |
| `Cap14Research/ReplayDirect.lean` | `3c846cc0753b60f108d65fcc3c5104c1a42422b97e9d3a099d371478536d07bc` |
| `General93Witness.lean` | `ed4453e8561402f343911d859894efe288dd60bf3aacd9cd13c57f585e510367` |
| `GeneralImportSmoke.lean` | `fd7e4d4243b965135be5be849ddd46af6cdb54e8e3fd3965ddee350d27a80cca` |
| `ReplayWitness93.py` | `c0c75618861aa0ba064ce4966651eb9005ed56920383d6610f864765eafb42c0` |
| `ReplayWitness93Links.py` | `c6d982ae4d9977a23a1ff4acf406240314f4d76cf09ecea71c03aebe257c7fd6` |

## Support floor 24 from host order 93 after 530ea27b3c

[General93Floor.lean](General93Floor.lean) proves the following in
`Erdos151.GeneralLower.Order27`.

```lean
theorem floor24_of_cap15_from_93 {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 93 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 15) : OrderFloor G 24
```

Thus `floor24_of_cap15_from_93 lo k cap Q w` gives `24 ≤ order Q`
for any `w : Witness G Q`. The cap is literal. There is no completion,
signing, comparison-table hypothesis or assumed finite check. The
proof uses the already verified smaller comparison floors internally.
The result concerns the support of each minimal marked witness.
It leaves marked colourability at order 93 and unrestricted Erdős 151 open.

### Proof

* Start with `floor23_of_cap15`. At equality the host has at least
  70 exterior vertices, giving `Envelope Q 1`. [General93Top](General93Top.lean)
  proves `eleven_cap93`. A degree-eleven vertex has neighbouring
  excess at most five. Equality at six would force seven pool vertices
  and eleven full groups. Counting pool incidences exhausts all seven
  degrees, contradicting `full_meets`. This is where the literal
  ambient cap and the exterior count are used.
* `envelope23_sum` and the degree sum give at most 107 unordered
  witness edges. A lost response at an eleven would force a zero
  cut in a firm link. With only retained responses the six lights
  require at least twelve weighted incidences from five heavies
  supplying at most ten. `top23_of_cap15` bounds the supported
  degrees by ten. Now `edge23_ceiling` gives at most 106 edges.
* [General93Row](General93Row.lean) proves `Link93.actual_row`.
  At every root of degree eight through ten, its numbered link and
  its **actual** masks of degree-eight and degree-ten neighbours
  obey the response test. The lost case uses the exact internal
  ordered mass of the missing set and the 106-edge ceiling. The
  retained case uses firmness after deletion of the selected
  position and the size bound after propagating light neighbours.
* [General93Masks](General93Masks.lean) and [General93Check](General93Check.lean)
  prove `Link93.verify_valid`. A checked cut can force a loss.
  The checker screens missing sets in parallel, then intersects
  words of possible ten masks across all required losses.
  [General93Data](General93Data.lean) discharges `Link93.smallCases`
  and `Link93.tenCases` in 34 and 26 batches respectively by
  `decide +kernel`. The [generator](GenerateWitness93Links.py)
  supplies only cut hints. The test recomputes the costs from
  the original catalogue entries.
* `Link93.links23` applies the verified inequalities to the same
  witness. [General93Sum](General93Sum.lean) proves `sum_links_93`
  by reversing the typed incidences and using the witness triangle
  rank. With degree counts L, N and T and excess E, this forces
  **1794 ≤ 63N + 128T = 64E − N ≤ 1792**. The copy on 67 labels
  transports the support and degrees only. The exterior arguments
  apply before relabelling.

The [proof notes](Cap14Research/Order93Links.md) give the three
inequalities and the remaining research at support 24. With 69
exterior vertices one has only `Envelope Q 2`. Even E = 24 there
would give 108 edges, beyond the 106-edge loss budget. No support-24
exclusion or new order-93 endpoint prices are claimed.

### Replays and development checks

* `ReplayWitness93Links.py` independently passes all 7, 61 and 882
  matrices. The full closure cut test accepts 480, 116 and 76
  labellings. The weaker test used in Lean accepts 480, 116 and
  130. All six maxima of left minus right are zero. Using only
  one step of light propagation at tens failed on 187 labellings
  across ten matrices. Two steps suffice.
* Enumerating ten masks one at a time in a development session
  hit the 16 GiB guard on a nine-link. The replacement uses
  `fits` and `needs` with one bit per ten mask. The population
  count lookup checks all 1,024 nibbles against `PathRank.bits`.
  The catalogue import needs just the numbering and case lists,
  the word lemmas and a small Mathlib import.
* `ReplayWitness93.py` still gives the two rejected order-22 rows.
  `ReplayCap94.py` passed 93,708 tagged cases, 3,966 cut patterns
  and 601 endpoints. `ReplayCap14Direct.py` passed the order-67
  regression of 2,376 cases, minimum reserve five. The hint
  generator reproduced the checked-in source byte for byte.
  All earlier proof tables and `order67_lean/` are unchanged.

### Verification

Pinned Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`),
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The Windows build used
`-j1 -M16384 -s65536` and a 16 GiB private memory guard. All seven
new modules and the smoke test were compiled from source with the
actual imports. Unchanged dependencies used the verified cache.
The [reproduction guide](Cap14Research/README.md) includes the new
build order and the `links93` replay group.

| Final check | Seconds | Peak private MiB |
|---|---:|---:|
| General93Masks | 18.8 | 2281 |
| General93Check | 16.6 | 1990 |
| General93Data | 572.1 | 4695 |
| General93Top | 81.0 | 11432 |
| General93Sum | 64.2 | 11423 |
| General93Row | 71.7 | 11420 |
| General93Floor | 64.9 | 11385 |
| GeneralImportSmoke | 74.5 | 12043 |
| Dependencies | 119.4 | 12307 |
| ReplayClosure inventory | 51.4 | 11116 |
| ReplayClosure counts | 26.8 | 3600 |
| ReplayDirect links93 | 631.5 | 14307 |

* Every final command exited zero. The module logs were clean.
  The smoke consumer applies the theorem at n = 93 to an arbitrary
  witness. Of 346 axiom reports, 14 were axiom-free. The rest used
  subsets of `propext`, `Classical.choice` and `Quot.sound`. The
  final theorem uses those three. No executable `sorry`, `admit`,
  `native_decide` or new axiom declarations occurred in the changes.
* The dependency audit reached 26,930 declarations from the new
  theorem. It requires the degree-eleven argument, the two
  certificates, graph transfer and summation. It rejects use of
  the order-94 floor and profile, the colourability results and
  the previous contact and scalar packages. Across 146 proof modules
  it checked 4,701 safe entries including 3,685 theorems, reaching
  32,881 declarations with only the same three axioms.
* The separate kernel replay rechecked 525 safe declarations,
  including 435 theorems, from the seven new modules over the pinned
  dependencies. Six compiler-only recursive implementations were
  skipped. Three identical generated equations were already present.
  The first replay stopped on duplicate `Link93.full.eq_1`. The
  audit now compares the names, types, universe parameters and proofs
  of that equation and `Link93.num.eq_1` before accepting a duplicate.
* Full inventory discovery read 11,938 modules outside Lean. The
  initial fast search was missing `Nat.testBit_eq_false_of_lt`.
  Adding the discovered module `Mathlib.Data.Nat.Bitwise` made both
  inventories agree on all 814 upstream modules and eight groups.
  Together they reach 960 modules, 26,608 safe declarations and
  18,575 theorems. These are inventory counts. This run replayed
  the new proof bodies, without rerunning the entire upstream
  transitive kernel replay from Lean alone.
* All 10,557 entries of the previous SHA-256 receipt matched at the
  start. After edits all 10,549 unchanged entries still matched.
  The refreshed local receipt covers 10,578 files and has digest
  `2ae6d59f02d39c5a6b901a44984115347f88deafc9221f3e21368ccfd68c824c`.

### SHA-256 of the changed inputs

The hashes below cover the UTF-8 LF bytes staged in Git. Machine-local
logs, object files and the receipt stay outside the repository.

| File | SHA-256 |
|---|---|
| `Cap14Research/Dependencies.lean` | `0077e7a7324fc06d4a932c8d0a14601650a75d902510624220430c30b9d4a315` |
| `Cap14Research/Order93.md` | `7d7569f6628585a066b180647d733e9f46c89f72dbe46aaa6156bb5b474f952b` |
| `Cap14Research/Order93Links.md` | `bcf6c0455b0c3d36d987cb69a4d7d51959e4c390913a721c6f4326a0a7a7b33a` |
| `Cap14Research/README.md` | `50d9a2e5be1901a8a74044df77fa3708f2719aaef1bfb9f0ae3440076c029486` |
| `Cap14Research/ReplayClosure.lean` | `a63276b5e10d4be56e655fbe6d80774d68a0d312c8ef0bca5f0ae386f4272fd2` |
| `Cap14Research/ReplayDirect.lean` | `8e28748f41ce0be7535c2b317f9ad7bc4a1c58718b7f28b022704c29a9d53d00` |
| `Cap14Research/ReplayModules.txt` | `93b0f3d883ef4225760ae7d3c1c25292e63e87be4bea42f697ad115a2d12d900` |
| `General93Check.lean` | `d56cab4f26f43af47e91f566cf9d1c616ba5fc3d0a4a5da14c8d4b5aa0011ec1` |
| `General93Data.lean` | `47e543cb006683c97c13f02e72a4ff7515b42a3bf83324a32533234acb3a2a1f` |
| `General93Floor.lean` | `fab7f424ba6b3e5b1413709c8bfc39279d4737a13a0cafd99c8dcb35fff74d25` |
| `General93Masks.lean` | `1d912ce70052a4238c77fd74878a4300c89d6eccd5d9f9f1ae1aaaf8acdc1fa5` |
| `General93Row.lean` | `5a690036521c7980e873e7f28fc6946d9b84991963ff1760c4aec114cffc3632` |
| `General93Sum.lean` | `caebf0c5d2ee41d7326b2a205c067992fa0ec791a853cc19b4ba4619c7b9856b` |
| `General93Top.lean` | `78c47436e953bfa463675825f0a6c5196d1ca7dce7367cf479560c4fcc52805d` |
| `GeneralImportSmoke.lean` | `4bc5be258de550024e2ec223f558b55d8266b2673d1beb45a575d252bc7be1c6` |
| `GenerateWitness93Links.py` | `75deb486839297fb398c11ebbcce28bfa227b4eb5069d3ae183c8616a98f95f7` |
| `ReplayWitness93Links.py` | `a41323108bd5a6f964d2789e5bcc9d68e63bd8f4b36e4b0622ee0284d6f972df` |
