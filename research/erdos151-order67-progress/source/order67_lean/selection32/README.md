# H32 simultaneous exterior selections

Import `order67_lean.selection32.Selection32`. The namespace is
`Erdos151.Order67.Selection32`. The proof uses Init and the local order-67
graph layer. It gives the necessary signed objective for **every retained
level −1 case**, including the crossing assignments and slack estimates.
The certification of the remaining price rows and the H32 boundary are
separate tasks.

The checkout started at
`08d6ae0c445c50623651dec4d40955f84c3c9d5a` on
`Drefetr/open-math-agents`, branch `research/order67-ten-high`. This is 21
commits after `6be97b7fe59748a78929ef85a2ca8cd6c7f404a1`. The historical
`order67_lower33` and the lower33, integration, exterior41, reduction and
witness directories are unchanged across that comparison. We also use
the checked recurrences in `order67_lean/comparisonfloors/Tables.lean`.

## Public interface

The following types use `open Reduction Exterior41 Lower33` inside the
namespace. The example applications in `Consumer.lean` check the types
in a separate module.

```lean
uniform_selection {G : Host} {i0 : Nat} (k : K4Free G) (cap : Cap G)
    (room : count (inactive G) ≤ i0) (sm : count (inactive G) ≤ 8) :
    ∃ r c, Selection G (uniformSaving G i0) r c

top_selection {G : Host} (k : K4Free G) (cap : Cap G)
    (h32 : highCount G = 32) (low : 26 ≤ supportSize G) (hi : supportSize G ≤ 28) :
    let m := supportSize G - 25
    ∃ a r c, Level G m a ∧ Selection G (topSaving G m a) r c

matched_price {G : Host} {row : PriceCase} (k : K4Free G) (cap : Cap G)
    (h32 : highCount G = 32) (lo : 27 ≤ supportSize G) (fees : Charges12)
    (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (bound : deficit G - exc (J G) ≤ 7) (hit : Matches G row) :
    PriceInequality G row (rowSaving G row)

necessary {G : Host} (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) (h32 : highCount G = 32)
    (floor27 : WitnessCore.OrderFloor G 27) (rank : RankBound G)
    (density : (supportSize G : Int) < 2 * exc (J G)) (upper : exc (J G) ≤ 20)
    (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (five : 1 ≤ count (fives G)) (bound : deficit G - exc (J G) ≤ 7)
    (fees : Charges12) :
    ∃ row, Matches G row ∧ PriceInequality G row (rowSaving G row)

price_columns {G : Host} (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) (h32 : highCount G = 32)
    (b : Boundary G) (fees : Charges12) :
    ∃ row, Matches G row ∧ Columns.target row ≤ Columns.sum G row ∧
      ∀ group : Set67,
        total (fun v => keep (group v ∧ outside G v) ((j G v - Z G (35-row.bot) v : Nat) : Int)) ≤
        total (fun v => keep (group v ∧ outside G v) (into (marked G) (highs G) v))
```

Here `Boundary G` packages the seven arguments from `floor27` through
`bound` of `necessary`. All refer to the same graph. For an identified row,
`matched_price` bypasses the need to derive its parameter ranges.
`price33` in `Modes.lean` specialises this to internal excess 18, support
27 or 28 and between one and nine active fives. The saving uses 11
because the stored lower endpoint is 24. The actual inactive start has
at most eight vertices. The exact case-33 conclusion is

```lean
87*1336 + bareCost G + 174*(if deficit G - 18 < 5 then 1 else 0) ≤
  87*W G - 58*M G + 14*MHH G + 3*546 + profile G (j G) - uniformSaving G 11
```

## Graph proof and source map

Paths in this section refer to `order67_lower33/`. All names in the
module column refer to local Lean files.

| Sources | Modules | Checked step |
| --- | --- | --- |
| Order67Lower33.md §§1–2 | Basic, Counts, Order, Insert, Run | Three symmetric Boolean selections on ambient marks, prefix induction and coverage exactly where needed |
| Order67Lower32/Triple.cpp and Inactive.md | Single, Masks, Covering, Penalty, Step | Covering through six, single extensions through seven, surplus bounds and the first-insertion corrections |
| Inactive.md and StartSix.cpp | Start, Six, Inactive | XOR gives multiplicity one. On at most six positions each triangle-free subset misses a colour. The special seven-position step uses at most eleven copies |
| Order67Lower33.md §3 | Average, Profiles, Selections, Expensive, Ten, TenPivot, ColourTen | Two independent existence proofs, including the four-colouring on ten vertices |
| Order67Lower33.md §4 | Accounting, Charges, ChargeBound, Floors, Score, Bridge | Edge identities, signed local estimate, six comparisons and averaging over active fives |
| CrossCoverage.md | ComparisonMass, Comparisons, Conflict, JoinBits, BipConflict, OddConflict, StableBudget, Parity, Pairing, Restrict | Crossing conflicts, joint budgets and restriction to a fresh active colouring |
| ExteriorSlack.md and BipWidth.md | Slack, Paths, RootSlack, ActiveSlack, EightWidth, EightEdges, RestoredMass, Outer | Active and exterior root deductions, including the degree-thirteen correction |
| Boundary.md, Cases.json, Check33.py | Range, Cases, Modes, Columns, Selection32 | Assignment to a retained case and its objective expressed on graph columns |
| Replay.txt and check inputs | Negative, Consumer, cases.py, check.py, Inputs.sha256 | Regression checks, extraction, import audit and separate optional historical replay |

### Seven spokes and the two orders

`Needed G Y c` asks for at least one selected copy of an old marked edge
only if a vertex outside the prefix has marked spokes to both ends.
`seven_full` gives equality of the ambient marked degree, the exterior
marked degree and the number of old neighbours. By `seven_isolated`
the new high has no later marked neighbour and no active marked
neighbour. Thus a newly uncovered spoke cannot be needed by a later
insertion or by a mixed triangle. `put_needed` preserves this invariant
along with the old bits. Final global coverage is unnecessary.

`covering_extension` uses a bipartite split or a cut with one exceptional
edge. In the latter case the compressed problem has three nonempty
three-bit masks. `Link.templates` verifies all 343 inputs against 14
patterns, and `Link.star_masks` handles the 49 two-mask inputs.
`seven_extension` chooses three independent legal extensions with at most
four copies each. The resulting surplus envelope is
`[0,0,0,0,2,2,3,5]`. Actual surplus is signed. `hh_count` assigns each
marked high-high edge to its earlier endpoint in the sum of j minus s.
`size_count` assigns selected copies to the later endpoint and includes
each initial mark once.

`uniform_order` averages over permutations by exchanging two labels in
a local neighbourhood. Each local rank occurs equally often, even for
overlapping neighbourhoods. `uniform_saved` takes the floor after
multiplication by 102 and minimises over feasible inactive counts.
`Z_exact` and `ell_le_Z` justify the truncated natural expression for that
bound. One order achieves the sum. `fixed_order` builds one triple on it.

Independently, `expensive` chooses exactly T−25 highs at or above a
threshold in {0,2,3,5}, resolving ties and proving the exact cost sum.
`four_ten` proves the required colouring directly. A hypothetical
exception has a degree-six pivot with a triangle on its three
non-neighbours. The final list-colouring argument reserves a pivot
colour. `four_start` uses each initial edge exactly once. `top_price`
applies this saving by itself with the indicated mode and P bounds.
All fifteen retained rows use the uniform argument.

### Comparisons and costs

A is the union of witness supports, T its size, J the restriction of the
ambient marked graph to A, and e the excess of J. A witness Q can omit
edges of J. `deletions_of_span` applies
`WitnessCore.noncolourable_inherited_iff` to each subset missing an active
vertex. A witness on that subset would have order strictly below T.
This is where the hypothesis that **every** witness spans A is essential.
Restrictions always keep the host labels.

`mode_extension` discharges `CrossingExtension`. For each deleted active
five, `comparison_bound` uses the same triple in all six 66-vertex
comparisons. There are no marked crossings at the deleted root. Plain
and slack use opposite active colours and at most three copies per
crossing on average. Parity uses the smaller active colour twice, an
odd internal count after deletion, and a bipartite conflict split for
at most four crossings. For five to seven crossings it pays for the
possible extra copy. This yields the deduction 174 exactly when
D−e < 5 in a parity row.

For slack, `RestorePair` allows the active colouring to change on a
restriction while preserving the crossing budget and exterior bits.
`Outer.pair_slack` restores the deleted vertex in the residual estimate.
The active proof uses a stronger local bound than the historical
width argument. `eight_no_split` and `eight_edges` give at most **12**
edges on the eight marked neighbours of an active five. Their internal
marked degrees sum to at least 64. The resulting lower bound is
64−24−8 = 32. No separate degree-sum-66 premise is needed.
`slack_of_roots` includes both path deductions and the distinct correction
for vertices with thirteen bare neighbours.

`comparison66` uses residual orders 65−k. Restoration also uses 66−k
for positive k. `Charges12` requires the row `reduced12` at orders
52 through 65. [ReducedFloors.lean](ReducedFloors.lean) derives that
row and the full cap-thirteen row from nine numerical premises.

| Input | Independence cap | Orders | Edge lower bounds in order |
| --- | ---: | --- | --- |
| Nine34 | 9 | 29–34 | 58, 66, 72, 79, 90, 99 |
| Ten | 10 | 37–39 | 101, 110, 119 |

Erasure from order 34 gives 105 at order 35, replacing the previous
assumption of 107. Three rational supporting lines at cap ten recover
the needed values at orders 40–42. At cap twelve, the new bounds for
orders 63–65 are 333, 347 and 360. The local slack calculation subtracts
the smaller `local12` row before restoration and uses the full proved
`reduced12` row afterwards. The kernel check `restoration_checks` proves
that the difference still covers the original fee at each degree.
The original fee table and H32 price rows remain unchanged.
`reducedCharges12` uses the nine premises directly. The older
`charges12` still accepts `ComparisonFloors.Nine` and `Ten`.

The local charge proof uses the maximum increment 14 of the penalty.
Together with the coefficient 116 on the surplus this leaves 102 on the
saving. `Selection.score` keeps the order and all three selections fixed.
`Columns.objective_iff` expands the signed inequality into vertex,
unordered marked edge, unordered bare edge and cut contributions.
An edge contributes both oriented endpoint deductions where required.
The slack scale is 14NU and the target includes 960NU. The other two
modes have unit scale. `price_columns` also supplies the marked incidence
inequality for any exterior profile group.

## Case coverage and numerical evidence

`full_active_excess` distinguishes E = e + m from e. The crossing count
m is measured once from A into its complement. `natural_cost` uses
the signed deficit balance before moving to natural numbers. It yields
e ≤ D, m ≤ D−e ≤ 7 and T−P ≤ D ≤ 5(T−P), with P ≤ T. The boundary gives
P ≥ 1. `graph_domain` calls `Lower33.atLeast18` for the lower cut and
`Lower33.skipMiddle` for the exclusion of T = 29, 30, 31 at e = 18.
`domain_cover` uses `Lower33.cover`. `retained_iff`, `tuple_counts`,
`row_unique` and `overlap_count` check the range description and counts
in Lean. The Python extractor checks every tuple independently.

| Internal e | T after cuts | Tuples | One-based rows at level −1 |
| ---: | --- | ---: | --- |
| 18 | 27–28, 32–35 | 858 | 33–35, 39–46 |
| 20 | 27–35 | 1,394 | 47–50 |

The retained list contains four parity, nine slack and two plain rows.
All 28 surviving points in row 36 are already in 33. Removing 33 leaves
the hole (18,27,18,9), proved by `witness_missing33`. `Negative.lean`
rejects a later marked neighbour, an active crossing and reuse of an
uncovered chord. It checks the surplus list and both seven-spoke saving
profiles by kernel reduction.

The historical `Check33.py --small` has a larger domain, 5,052 tuples
before these cuts. The fifteen retained cases account for 505,556 logged
columns. The largest corrected numerator among them is −7,869,726,132
at case 33, with 37,743 columns. These are replay results. The graph
proof and its finite checks do not use the replay as an axiom.

## Remaining obligations for H32

1. On the original host at 32 highs supply the seven fields of
   `Boundary` above. In particular the upper certificates must reach
   e ≤ 20, and the spanning theorem must hold on that branch.
   `Exterior41.original_floor30` can supply the order floor at H = 32
   given its qualifying completed-host inputs `privateGroups`, `failure`,
   `survival` and `prices`. No such floor on a deletion state is used.
2. Supply `Charges12` directly or discharge the nine numerical floor
   premises above. The proof of four-colourability at order ten is
   independent of these Ramsey floor premises.
3. For the fixed-count price system, `exclude_of_prices` explicitly
   requires a high-only closure preserving the marks and the set of
   highs, retaining K₄-freeness and Cap. Establish the boundary on that
   very host. Neither full completion nor NoSigning is an assumption
   of the selection theorems.
4. The next consumer is the lower-price checker. Use `price_columns`
   for the objective and incidence rows, and `Matches`, `Z_exact` and
   `crossing_bounds` for the ranges. The remaining bridge must realise
   the parent system, including its independent `previousScore` and
   all other column constraints, and verify the retained certificates
   in Lean. The first such row is case 33. The case partition alone
   yields no contradiction.

## Reproduction

Use Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
From the repository root run the following commands.

```sh
python3 -B order67_lean/selection32/cases.py
python3 -B order67_lean/selection32/check.py --replay
```

`cases.py --write` regenerates only the marked fragment of `Cases.lean`.
The default checks the fragment against the pinned JSON, reconstructs
the first valid choices in `Masks.lean` and checks the log. The SHA-256
of `Cases.json` is
`a3dabbd89108f122d411a733f6908d0db58f63de77a338636662d53eba24c1e0`.
`Inputs.sha256` pins the 43 external Lean files and the historical
`SHA256SUMS`. The optional replay checks that manifest before comparing
50 certificate lines and five summary lines. Omit `--replay` for the
focused Lean build and extraction alone.

`check.py` rebuilds the import closure in a private temporary directory
with one worker, synchronous elaboration and warnings as errors.
It rejects unimported local Lean files and unexpected axioms.
The current import closure contains 95 modules. The checker audits
84 public declarations against `propext`, `Classical.choice` and
`Quot.sound`. The optional replay compares 50 certificates and five
summaries with the historical record.
