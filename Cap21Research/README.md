# Erdős 151 · Cap 21 at order 173

Every K₄-free simple graph on **at least 173 vertices** has a safe set of
**exactly 22 vertices**. A safe set contains no triangle and no bare edge.
A bare edge belongs to no triangle in the ambient graph.

[Endpoint173.lean](lean/Endpoint173.lean) proves
`Erdos151.Cap21.Nested.safe22` for a graph on `Fin n` from `173 ≤ n` and
`G.CliqueFree 4`. The proof first excludes `graphCap G 21` at order 173
and lifts that exclusion to larger graphs. It then takes a subset of
exactly 22 vertices. The least possible graph threshold is still unknown.

## Full coverage at order 173

At 173 the 105 previous directions leave 25,408 uncovered cells. The
[refined comparison](Refinements.md#nested-degree-comparison-at-173)
charges degree losses inside the two terminal sides. The proof chooses
a deletion score from the initial support size and checks every peak
for that score. A separate argument handles the case of exactly 20
active positions after restricting the graph.

The [small](nested/TrioAll173.lean) and [large](nested/DuoAll173.lean)
support proofs cover **301,975 cells**. Direct prices settle 301,835.
Of the remaining 140, the order and degree bounds exclude 63, and
217 regional prices cover the other 77. The least selected margin is
148. The separate strict degree comparison has slack one.

## Full coverage at order 174

Replaying the 45 order-175 prices covers 286,229 of 302,250 cells.
Requiring the last deletion to attain the peak reduces the 16,021 gaps
to 9,021. The [contact bound](lean/DownContact174.lean) then charges the
active vertices whose direct contacts and bare paths fall short.

[All174.lean](down/All174.lean) covers all 12,090 support and deletion
counts and all 25 peaks with **105 directions** and 1,310 supporting
lines. The minimum scaled margin is **26,179** at support 30, preliminary
count 10 and peak 9, using direction 77 counting from zero. The strict
degree comparison has minimum margin 30.

[DownGate174](lean/DownGate174.lean) applies the full cover to the graph.
See the [proof and replay](Refinements.md#exact-last-peak-at-174) for the
two refinements and the residual search.

## Full coverage at order 175

The 90 certified order-176 directions cover 428,424 of 453,102 cells at
175. The remaining **24,678 cells** guided the search. The new
[walk](lean/PriorityRun175.lean) maximises `2e + B` at each step, where
e is the current live marked degree minus eight and B is the remaining
bare degree. This changes both the deletion sequence and the possible
terminal peaks.

[All175.lean](priority/All175.lean) proves `covered175` independently
over all 12,246 support and deletion counts and every peak from 2 through
26. All **306,150 cells** pass with 45 directions and 571 supporting
lines. The smallest best scaled margin is **1,036,884** at (79, 30, 2),
direction 9 counting from zero. The separate degree comparison has
minimum margin 59.

[PriorityGate175](lean/PriorityGate175.lean) applies this cover to the
graph. The [proof and replay](Refinements.md#priority-walk-at-175)
explain how the old residuals were used for search and how the new
walk is certified.

## Full coverage at order 176

Replaying all 112 capped suffix directions at order 176 covered
433,505 of 458,911 cells. Only the **25,406 residual cells** were
targets for new price searches. The strengthened proof counts contacts
to a chosen set of twenty live vertices, uses the same deletion losses
across all suffixes and tracks the actual remaining bare degree.

[All176.lean](reach/All176.lean) proves `covered176` over all 12,403
support and deletion counts and 37 peaks. The final cover uses 90
directions and 1,169 supporting lines. Six directions reuse prices from
the original 112. The minimum best integer margin is **113,856** at
(71, 36, −18), direction 32 counting from zero. The separate strict
degree comparison has minimum margin 92.

[ReachGate176](lean/ReachGate176.lean) applies this cover to the graph.
See the [proof and replay](Refinements.md#twenty-live-vertices-at-176)
for the contact inequality, the shared loss count and the exact arithmetic
checks. The earlier [order-177 endpoint](lean/Endpoint177.lean) and all
previous results remain available.

## Full coverage at order 177

The [suffix estimate](lean/CappedSuffix.lean) charges at least
**8 + min(e, 8)** energy for each preliminary deletion of live marked
excess e. Applying it after any high-score prefix gives a stronger
trajectory price. The old root price keeps its two counters. The new
suffix price needs no counter discount.

[All177.lean](capped/All177.lean) proves `covered177` for all 12,561
support and deletion counts and all 37 peaks. The 112 directions with
1,550 supporting lines cover **464,757 cells**. The minimum of the
best integer margins is 11,644 at (77, 34, −23), direction 66, with
directions numbered from zero. The separate strict degree comparison
has minimum margin 125. [CappedGate177](lean/CappedGate177.lean)
applies the cover to a graph, allowing unequal terminal degrees at
initially inactive vertices.

The [proof and replay](Refinements.md#capped-suffix-prices-at-177)
explain the change of price family. The [original paired proof](lean/Endpoint178.lean)
at 178 and its [obstruction at 177](lean/Obstruction177.lean) still hold.
The earlier single-cell results below describe the individual arithmetic
models in which they were obtained.

## Marked contacts close one cell at 177

[Frontier177.lean](lean/Frontier177.lean) rules out **all 444 remaining
branch/X pairs** at (94, 35, −20) in both incidence modes. One integer
price works across the full host domain. It compares the marked contacts
that earlier deletions can supply with the losses required by pending
deletions and terminal live survivors. The upper bound is 4,205,779,123
and the target is 4,211,405,765.

The graph theorem for this cell, `frontierCell177`, allows unequal
terminal degrees at initially inactive vertices. The separate weighted
profile theorem, `frontierCensus177`, permits arbitrary denominators and
host reweighting. The full-grid proof uses the suffix estimate
independently of this cell certificate.

See the [inequality and proof](Refinements.md#marked-contacts-at-a-score-threshold)
or run `python3 -B frontier177.py` in this directory for the integer replay.

## Sorted immediate losses at 177

At (94, 35, −20) the 28 sorted fees leave **444 of 1,848 branch/X
pairs** on 48 of the 107 branches. Both incidence modes give the same
table. Each surviving branch admits every integer X from zero to its
maximum. Only the branch with H = Z = 0 and three layers in each
selection reaches **X = 20**.

[Sorted177](lean/Sorted177.lean) proves the classification over the full
host domain. The first fee with j = 1 and ℓ = 0 already gives the same
projection when added to the six-deletion model. It rejects every old
assignment, but reweighting recovers the 444 pairs with all 28 fees.
These are rational profiles.

See the [branch intervals](sorted_ranges177.csv), [all pairs](sorted177.csv)
and [proof outline](Refinements.md#sorted-immediate-losses-at-177).

## Ordered sixth deletion at 177

At (94, 35, −20), **1,848 of 1,867 branch/X pairs survive** the
sixth ordered deletion in both incidence modes. Of the 109 prior
branches, 90 keep their full interval, 17 lose just the largest X and
two lose their only value, X = 0. Both empty branches have ten light
and ten broad extinction layers and positive Z.

[Sixth177](lean/Sixth177.lean) proves the full-domain classification,
the minimum Z and a universal obstruction to the six-deletion price
checker. See the [intervals](sixth_ranges177.csv), [all pairs](sixth177.csv)
and [proof outline](Refinements.md#ordered-sixth-deletion-at-177).

A separate [immediate-loss test](lean/ImmediateLoss.lean) rejects all
the archived four-, five- and six-deletion mixtures. Reweighting at
(5, 5) with H = X = Z = 0 gives [two replacements](lean/Immediate177.lean)
passing all 28 fees through six roots. One has zero missed contacts. The exact table above concerns
the six-deletion model before adding those fees.

## Ordered fifth deletion at 177

**All 1,867 branch/X pairs on 109 branches survive** at (94, 35, −20).
Each branch retains its entire interval of bare crossing counts and its
least high-excess deletion count Z. This holds separately in both
incidence modes over the full host domain.

The distinction between fixed weights and fixed counts matters here.
Of the previous mixtures, 1,784 already admit a fifth state and 83 fail.
A [three-group test](lean/FifthPartition.lean) rules out every choice
of five states on those 83 mixtures. Reweighting restores all 83 while
keeping the first four labels and H, A and Z. The fifth state can always
have marked degree 9, bare degree 12 and live excess 1.

[Fifth177.lean](lean/Fifth177.lean) proves the exact projection and
rules out coverage by the five-deletion price checker at 177.
See the [branch ranges](fifth_ranges177.csv), [all pairs](fifth177.csv)
and [derivation](Refinements.md#ordered-fifth-deletion-at-177).
These are arithmetic profiles.

## Ordered fourth deletion at 177

At (94, 35, −20), **1,867 of 2,127 branch/X pairs survive** in both
incidence modes. The fourth deletion eliminates 260 pairs. One of
the 110 previous branches disappears, 91 lose an upper interval and
18 remain unchanged. Every nonempty range starts at zero. The
[branch summary](fourth_ranges177.csv) gives the exact ranges and the
[complete table](fourth177.csv) identifies the witnesses and exclusions.

[Fourth177.lean](lean/Fourth177.lean) also proves a shorter test.
Start with the three-deletion model. For each shifted score threshold
from 2 through 6, require the cumulative preliminary mass at or above
that score to be at most three units or at least four. After allowing
host reweighting, these five tests give exactly the same branch/X
pairs as reserving a fourth whole deletion state.

The [derivation](Refinements.md#ordered-fourth-deletion-at-177)
explains the bare-edge budgets, the proof for tied states and the
full-domain price checks. The surviving profiles rule out coverage
by the four-deletion checker.

## Ordered third deletion at 177

At (94, 35, −20), reserving a third whole preliminary deletion leaves
**2,127 of 2,266 branch/X pairs** in both incidence modes. Of the 121
previous branches, 11 disappear, 45 lose their largest values of X and
65 keep their entire range. Each of the 110 nonempty ranges starts at
zero. Every surviving pair still attains the minimum allowed Z.

[Third177.lean](lean/Third177.lean) proves the classification and a
shorter equivalent test. On the prior table, splitting the preliminary
score counts at 2, 3 and 4 suffices to obtain the exact projection after
host reweighting. The remaining profiles obstruct every price in the
three-deletion checker.

The [branch summary](third_ranges177.csv) lists the old and new ranges.
The [complete table](third177.csv) records all 2,266 outcomes, the three
chosen states and the Lean endpoint proofs. The
[derivation](Refinements.md#ordered-third-deletion-at-177) explains
how the table, full-domain bounds and graph argument fit together.

## Ordered second deletion at 177

Requiring two whole, ordered preliminary deletions leaves **2,266 of
2,271 branch/X pairs** at (94, 35, −20). The five exclusions hold over
the full host domain in both incidence modes. The branch with H = Z = 0
and layer counts (10, 10) loses its only X. Four other branches lose
just their former maximum. Every surviving pair still works at the
smallest Z allowed by its flag.

[Second177.lean](lean/Second177.lean) proves the exact classification
and the remaining obstruction to the strengthened price checker.
The [table](second177.csv) includes all five exclusions and references
the endpoint proofs for every surviving pair. A single split on the
number of preliminary deletions above a score threshold gives the
same classification after projection to branch and X.
The [derivation and replay](Refinements.md#ordered-second-deletion-at-177)
explain the score threshold and the distinction between a profile and
a graph.

## Integral high-excess deletion counts at 177

Requiring an integer count Z of deletions with excess at least 12
**retains all 2,271 branch/X pairs** at (94, 35, −20). Both incidence
modes give the same result. The minimum is zero on 1,100 pairs and one
on 1,171. The [full table](z177.csv) gives a certificate reference for
each pair, and [Z177.lean](lean/Z177.lean) proves the classification
over arbitrary denominators and host weights.

The positive branches all admit a witness with the entire high unit
at the first deletion type, which has excess 13 and bare degree zero.
The [proof and replay](Refinements.md#integral-high-excess-deletion-counts-at-177)
also explain why a signed price on Z cannot close the cell. The result
concerns the arithmetic checker. No graph at order 177 is constructed.

## Exact integral bare crossing counts at 177

At **(94, 35, −20)** every retained branch admits exactly the integers
**0 through its own maximum**, inclusive. The [branch table](spectrum177.csv)
lists the 122 intervals. The two incidence modes give the same set of
2,271 distinct branch/count pairs. Three branches admit only zero.

[**spectrum177**](lean/Spectrum177.lean) proves this equality on the full
host domain. Within each branch, one choice of the two survivor counts,
first host and denominator suffices for the whole interval. This is a
result about rational profiles of the checker. See the [proof and replay](Refinements.md#exact-integral-bare-crossing-counts-at-177).

## Maximum integral bare crossings at 177

At **(94, 35, −20)**, [maximum177](lean/Maximum177.lean) gives the
exact maximum X for each of the 122 retained branches. X counts bare
edges between the deleted vertices and initially active survivors.
The [table](Refinements.md#maximum-integral-bare-crossings-at-177)
and [CSV](maximum177.csv) give all values. Both incidence modes have the
same maxima, with unrestricted host weights and denominator.

Each of the four choices of support flags has a unique maximum at
**(light layers, broad layers) = (2, 2)**. H counts broad-only nonlive
survivors. Z counts deletions with excess at least 12.

| | Z = 0 | Z ≥ 1 |
| --- | ---: | ---: |
| H = 0 | 34 | 35 |
| H ≥ 1 | 32 | 33 |

Every integer from 0 through 35 is the maximum of at least one branch.
These are arithmetic profiles.

## Positive integral bare crossings at 177

At **(94, 35, −20)**, [positiveClassification177](lean/PositiveObstruction177.lean)
proves that **119 of the 122 retained branches** allow X ≥ 1. They
span 51 layer pairs. All 119 attain X = 1 together with the least
possible H, in both incidence modes.

Three branches force X = 0. They are (10,10) with H = Z = 0 and
(1,8) and (4,10) with H positive and Z = 0. H counts broad-only
nonlive survivors and Z counts deletions with excess at least 12.
Only (4,10) disappears from the set of layer pairs.

[The proof](Refinements.md#positive-integral-bare-crossings-at-177)
uses 36 explicit assignments and 15 separating prices. The exclusions
allow every first host and every positive denominator. These are
statements about the arithmetic checker.

## Integral bare crossings at 177

**All 122 branches survive** at (94, 35, −20). Here X counts bare edges
between deleted vertices and initially active survivors, including
crossings from the last deletion. The same 34 assignments used for the
degree-eight count have X = 0. [bareMinimum177](lean/BareObstruction177.lean)
proves that X = 0 and the minimum H are attained together in both
incidence modes over the full host domain.

[Whole177 fails](lean/BareRepair177.lean) at X = 15/64. Its deletion
rows fix this value regardless of the attached pairs. Dry177 repairs
it at denominator 64 while preserving every ordered degree-pair
frequency and all live entries. [Single177](lean/BareOne177.lean)
also works at X = 1 on the same five pairs, with a larger denominator.
The strengthened checker still fails at 177 and inherits coverage at 178.
See the [proof and replay](Refinements.md#integral-bare-crossings-at-177).

## Integral degree-eight counts at 177

At **(94, 35, −20)** let A count the initially active survivors with
initial marked degree q = 8 that are no longer live. Keep the exact
broad-only count H and first deletion from the previous tests.

**122 of the 123 branches survive.** [eightClassification177](lean/EightObstruction177.lean)
proves the classification over the full host domain in both incidence modes.
Only (4, 10) with H positive and a deletion of excess at least 12 fails.
Even before imposing either integer count, [forcedBand177](lean/EightExclusion177.lean)
forces **457/12 < A + H < 116/3** and first score 13 on that branch.
At the other 122 branches, 34 checked assignments achieve A + H = 38
at the previous minimum H. All 52 layer pairs remain represented.

[Swap177](lean/EightDiagnostics177.lean) fails at A = 2365/64.
[Whole177](lean/EightRepair177.lean) restores A = 37, H = 1 at denominator
64 on the same five pairs while preserving both terminal histograms
and every live entry. This still blocks the strengthened checker at 177.
See the [branch table, proof and replay](Refinements.md#integral-degree-eight-counts-at-177).

## Integral broad-only counts at 177

At **(94, 35, −20)**, enforcing an integer count H of nonlive survivors
selected by g ≤ 8 but omitted by q = 8 rejects FirstLive177 at H = 65/64.
[Exchanging two left degrees](lean/FringeRepair177.lean) restores H = 1
with the same hosts, live entries and two terminal degree histograms.
The repair works at all five original layer pairs.

With only H required integral among these two counts, **all 123 branches survive.**
For light and broad layer counts i and j,
[fringeMinimum177](lean/FringeObstruction177.lean) proves that the minimum H
over all hosts is zero on the zero branches and max(1, j − i) on the
positive branches. Lean checks 33 explicit assignments in both modes.
Even [prices depending on the exact count](lean/FringePrices.lean) and
the entire first host cannot close this cell.
See the [proof and replay](Refinements.md#integral-broad-only-counts-at-177).

## First-deletion integrality at 177

At **(94, 35, −20)** the [new checker](lean/FirstPrices.lean) chooses a
single maximizing first host. [Lean rejects](lean/FirstDiagnostics177.lean)
Fringe177 and BareFork177, which carry only 1/16 and 1/64 of the required
unit. The [new witnesses](lean/FirstSmall177.lean) include FirstLive177
with a whole first vertex, one last vertex and integral live labels.

Of the previous 203 branches, **123 across 52 count pairs** still obstruct
all funded prices, even when prices can depend on the entire first host.
[The obstruction](lean/FirstObstruction177.lean) is unconditional in Lean.
The [full-domain integer replay](search_first177.py) excludes sharp
profiles on the other 80 branches. [Lean checks the branch comparisons](lean/FirstScreen177.lean)
using the externally computed column bounds. See the
[proof, verification boundary and reproduction commands](Refinements.md#first-deletion-at-177).

## Support counts and the outside cut at 177

At **(94, 35, −20)** the [outside cut](lean/OuterCut.lean) gives
**8L + 2d + R ≤ F + B + S**. The [checker](lean/ForkPrices.lean)
prices this bound and distinguishes zero from positive support for
both broad-only survivors and deletions of excess at least 12.

These tests reject Nested177 and all eight previous corners.
[Fringe177](lean/ForkSmall177.lean) survives at (3,4) and (4,4) with
denominator 16, integral live labels, one broad-only survivor and
no high deletion. [Lean proves](lean/ForkObstruction177.lean) that
no funded prices close the cell. It gives universal obstructions on
**203 branches across 111 count pairs**. A separate [integer replay](search_fork177.py)
excludes sharp profiles on the other 592 pairs, including 414 previously
excluded. The [derivation and reproduction steps](Refinements.md#support-counts-and-the-outside-cut-at-177)
give the four branch counts and the scope of each result.

## Shared extinction layers at 177

[Every cut meeting both sides of a minimal K₄-free witness](lean/EightCut.lean)
has at least eight edges. Including the triggering deletion in the
layer gives a [stronger contact bound](lean/SharedLayers.lean).
On equal counts every intermediate selection has the same triggers.

The shared checker at **(94, 35, −20)** combines this bound with the size
tests and all prior prices. It rejects Layers177 and Delay177 at every
count pair. The denominator-12 Nested177 assignment passes at (3,3)
and (4,4). [Lean proves](lean/SharedObstruction177.lean) that no funded
prices close the cell and that **289 of 703** count pairs each have
a universal price obstruction. [Independent integer replay](search_shared177.py)
excludes the other 414 pairs from the sharp profile model.
See the [proof and full-domain replay](Refinements.md#shared-extinction-layers-at-177).

## Coupled integer counts at 177

At (94, 35, −20) the [exact count checker](lean/LayerPrices.lean)
uses the initially degree-eight nonlive survivors and the larger set of
nonlive survivors with at most eight remaining marked neighbours. Write
their layer counts as i and j. The checker tries scalar coverage first,
then enumerates all 703 pairs with 0 ≤ i ≤ j ≤ 36.

[Lean proves](lean/LayerObstruction177.lean) a universal price obstruction
for all 540 pairs with **j ≤ 32 and j ≤ 18 + 7i**. A single
[denominator-10 assignment](lean/Layers177.lean) at (3, 3) already blocks
the cell. Every exact count is used simultaneously at every natural
overflow threshold. [Integer replay](search_exact177.py) excludes the
remaining 163 pairs from the sharp weighted profile model. Those
exclusions are separate from the Lean obstruction theorem.

The [size constraint](lean/LayerSize.lean) further bounds j − i by the
number of additional selected vertices. The assignments at (3, 3) and
(2, 2) survive this additional check. See the
[proof, examples and reproduction commands](Refinements.md#coupled-integer-counts-at-177).

## Integer extinction layers at 177

[Counting nonempty layers](lean/LayerCount.lean) splits the residual cell
(94, 35, −20) by **L ≤ 2** or **L ≥ 3**. Both branches use the same
initially degree-eight nonlive survivors. Each excludes the two
previous profiles. [The checker](lean/SplitPrices.lean) retains a scalar
offer wherever it already works.

[Split177](lean/Split177.lean), with denominator 20, satisfies the ledger
at the integer counts 2 and 3 separately. [The obstruction proof](lean/SplitObstruction177.lean)
rules out every funded offer on each branch, even allowing arbitrary
finite combinations of natural overflow thresholds.

A [separate test](lean/Delayed177.lean) on nonlive rows with g ≤ 8
retains the delayed contacts in both inequalities. It excludes all
three replacements. The coupled checker above handles both sets.
See the [proof and exact comparisons](Refinements.md#integer-extinction-layers-at-177).

## Live link bounds at 177

[Counting link endpoints at deletion time](lean/StageBound.lean) gives

**9F ≤ 6|U| + B + 9S + 10δ**

for every subset U of the initially active survivors outside the last
live set. The proof has no cap or peak restriction. Choosing q ≤ 9
excludes all three degree-nine profiles. The strongest choice on each
nonlive row is **g ≤ 8**, where g counts marked neighbours remaining
among the initially active survivors.

[A denominator-12 assignment](lean/Stage177.lean) satisfies both choices
and all earlier tests. Its entire rowwise boundary allowance of 11 comes
from five neighbours of the last vertex. [The obstruction theorem](lean/StageObstruction177.lean)
rules out every funded offer at (94, 35, −20) in this checker and
preserves the order-178 cover. See the
[proof and reproduction commands](Refinements.md#live-link-bounds-at-177).

## Degree-nine extinction layers at 177

[The survivor bound](lean/SurvivorBound.lean) works for **any subset**
of the initially active survivors outside the final live set. For every
integer M ≥ 5 it gives

**5F ≤ MB + (M + 5)δ + 5O + MS + MP**.

The key saving comes from counting an edge between extinction layers
only when the earlier layer dies. One copy of the initial excess S
pays for the remaining excess, earlier paid contacts and these edges.
The bound is independent of the cap and peak.

Taking all nonlive survivors with initial marked degree at most nine
excludes both previous profiles. At (94, 35, −20), a
[denominator-five assignment](lean/Nine177.lean) passes even when the
checker chooses the stronger contribution on each nonlive row.
[The obstruction](lean/NineObstruction177.lean) excludes every funded
offer in the extended checker at 177 and retains coverage at 178.
See the [proof, counts and reproduction commands](Refinements.md#degree-nine-extinction-layers-at-177).

## Five crossings at 177

[Deleting any vertex of a K₄-free minimal witness](lean/FiveExits.lean)
leaves at least **five edges** across every partition with witness
vertices on both sides. A four-edge path is the last possible shape.
Its colouring extends because the triangle joining the trigger to the two
inner neighbours of the path centre already has both colours.

For caps through 23 this gives [the extinction-layer bound](lean/FiveBound.lean)
**5F ≤ MB + (M + 5)δ + 5O** at every peak. At M = 11 both earlier
assignments fail, with 485 > 405 and 495 > 405 in numerator units.
Two [new assignments](lean/Five177.lean) pass. One has integral live
multiplicities, and the other would pass even if the coefficient
of five were raised to nine throughout the inequality.

[The obstruction theorem](lean/FiveObstruction177.lean) rules out
every funded combination including both four- and five-crossing rates
at **(94, 35, −20)**. The cover at 178 is preserved. See the
[proof and reproducible tests](Refinements.md#five-crossings-at-177).

## Initial links and four crossings at 177

[The new link argument](lean/InitialBound.lean) counts three distinct
endpoints in each paid vertex's initial witness link. Each unpaid
degree-eight vertex can supply at most six centres. A second
[structural argument](lean/FourExits.lean) uses two-exit gluing to
show that every nonempty extinction layer has at least **four** marked
crossing edges beyond its triggering deletion when the cap is at most 23.

Both cuts [reject all three component profiles](lean/InitialProfiles.lean).
Two new [denominator-four assignments](lean/Exits177.lean) satisfy
the strengthened tests simultaneously, including every crossing
threshold from 0 to 23. One has integral live weights, 20 live vertices
and excess 22. Its least crossing surplus is five numerator units at
threshold 11.

[The obstruction theorem](lean/ExitObstruction177.lean) rules out every
funded combination of these prices at **(94, 35, −20)** and lifts the
previous cover at 178. See the [proof and exact comparisons](Refinements.md#initial-links-and-four-crossings-at-177).

## Component prices at 177

For initially active degree-eight survivors that have ceased to be
live, [the component bound](lean/ComponentBound.lean) relates marked
contacts lost to deletions to the size and boundary of that set,
missed contacts and deletion overflow. It works at every peak.
The [new prices](lean/ComponentPrices.lean) use the original survivor
host and attached degree pair, and account for overflow at every deletion.

At **(94, 35, −20)**, threshold 14 [excludes all five previous
profiles](lean/ComponentProfiles.lean). Three [denominator-four
replacements](lean/Component177.lean) satisfy every threshold from
0 through 19 together. Two have integral live weights, with 20 live
vertices and excess 22 or 30. Other host weights remain fractional.

[The obstruction theorem](lean/ComponentObstruction177.lean) rules out
every fitted offer at that cell even with a finite combination of
component prices. It preserves the cover at 178. See the
[proof, row totals and replay](Refinements.md#components-of-degree-eight-survivors).

## A higher excess floor at 177

For translated peak H ≤ 6, let N be the number of live vertices just
before the last deletion, including the last vertex, and E their total
excess over eight. [LightDensity.lean](lean/LightDensity.lean) proves

    E + 2(N − 20) ≥ 22.

In particular, N = 20 forces E ≥ 22. Under the 93-edge bound a ten
has [at most three degree-eight neighbours](lean/TenLights.lean).
Counting incidences from the eights and using the earlier bound
from the nines rules out a 20-vertex witness with excess 20.

The [generator](lean/ExcessPrices.lean) and [terminal graph proof](lean/ExcessTerminal.lean)
use target 60. At **(94, 35, −20)**, IncidenceSix177 and IncidenceSlack177
score 232 and 234 against 240 in numerator units. [Five replacement
profiles](lean/Excess177.lean) pass, all with integral live label
multiplicities and fractional weights elsewhere.

[ExcessObstruction177.lean](lean/ExcessObstruction177.lean) rules out
every fitted offer at 177 and carries forward the cover at 178.
[`excessBarrier177`](lean/ExcessBarrier177.lean) extends the obstruction
to any finite list of extra linear prices in N and E whose inequalities
hold at **(N, E) = (20, 30)**. See the
[proof and arithmetic checks](Refinements.md#the-excess-floor-at-twenty-live-vertices).

## Incidences into the tens at 177

For H ≤ 6, let N count all live vertices just before the last deletion,
E their total excess over eight, and T₁₀ the number of live tens. Lean
now proves both the [initial bound of 80](lean/LiveIncidence.lean) and
the [sharper inequality](lean/SharpIncidence.lean)

    E + 12T₁₀ + 16(N − 20) ≥ 82.

The [incidence count](lean/TenIncidence.lean) uses four ten-neighbours
at each eight and three at each nine in a small minimal witness.
The [eight-link check](lean/EightPair.lean) forces two of the tens to
be adjacent whenever an eight exists. Of ten independent masks across
seven links, zero pass the omission test.

At **(94, 35, −20)** the [two targets](lean/IncidencePrices.lean) are
384 and 386. With denominator four, the two previous profiles score
1,488 and 1,501. The [first replacement](lean/Incidence177.lean) meets
1,536 exactly and fails 1,544. Two further assignments score 1,564
and 1,584. The latter has six eights, eight nines and six tens, with
integral multiplicities on every live label.

[IncidenceObstruction177.lean](lean/IncidenceObstruction177.lean)
excludes every fitted offer at this cell for either target and retains
the order-178 cover. The assignments have fractional weights. See the
[derivation and replay](Refinements.md#incidences-into-the-tens).

## Four tens and adjacent eights at 177

At a translated peak H ≤ 6, [LiveLink.lean](lean/LiveLink.lean) proves

    2T₁₀ + 3(N − 20) + 8Z ≥ J₈ + 8.

Here N counts all terminal live vertices, T₁₀ counts the tens, Z is the
last excess, and J₈ counts the last vertex's marked contacts with live
eights. [FourTenLink.lean](lean/FourTenLink.lean) rules out adjacent
eights when a thin witness of maximum degree ten has exactly four tens.
The [separate census](lean/LinkCensus.lean) gives 3,622 eligible links,
126 firm links and zero surviving firm links.

The [generator](lean/LinkPrices.lean) and [graph proof](lean/LinkTerminal.lean)
use target 65. At **(94, 35, −20)** the old profiles score 256 and 258
against 260. [Two new denominator-four profiles](lean/Link177.lean)
score 260 and 262. One has integral multiplicities on every live survivor
label and one last host. Both have fractional weights elsewhere.

[LinkObstruction177.lean](lean/LinkObstruction177.lean) proves
`linkObstruction177` for all fitted offers, `linkNotCovered177` for the
full checker and `linkCovered178` for the existing cover. See the
[proof and replay](Refinements.md#four-tens-and-adjacent-eights).

## Effective clients at order 177

For H ≤ 6, [LiveClients.lean](lean/LiveClients.lean) proves

    T₁₀ + 2(N − 20) + 3Z ≥ J₈ + 3.

Immediately before deleting z, N counts the whole live set, T₁₀ counts
its degree-ten vertices, Z is the excess at z, and J₈ counts its
degree-eight marked neighbours. [EffectiveClients.lean](lean/EffectiveClients.lean)
counts effective incidences in a minimal witness through z. The
[price generator](lean/ClientPrices.lean) and
[graph estimate](lean/ClientTerminal.lean) use target 41 without a
size branch.

At **(94, 35, −20)**, the previous profile scores **156 of 164** in
numerator units. [Two new denominator-four profiles](lean/Client177.lean)
score **164** and **165**. The first attains equality in the density,
degree-ten contact and effective-client bounds. The second has slack
in all three. [ClientObstruction177.lean](lean/ClientObstruction177.lean)
proves that no fitted offer covers this cell and that the cover at 178
still works. See the [counting proof and data](Refinements.md#effective-clients-at-low-peaks).

## Intrinsic witness bounds at 177

At translated peak H ≤ 6, [the density proof](lean/LiveDensity.lean)
gives **2E + N ≥ 60**. Here N counts the entire terminal live set
immediately before deleting the last vertex z, and E is its total
excess over degree eight. If J of z's marked neighbours have live
degree ten and z has excess Z, [the local proof](lean/LiveTens.lean)
gives **J + (N − 1) + 4Z ≥ 23**. Both bounds enter the
[generator](lean/IntrinsicPrices.lean) and the
[graph estimate](lean/IntrinsicTerminal.lean) without a size test.

At **(s, k, m) = (94, 35, −20)**, each inequality excludes the previous
live profile. A [new denominator-four profile](lean/Intrinsic177.lean)
attains equality in both. It has N = E = 20, Z = 0 and J = 4.
[IntrinsicObstruction177.lean](lean/IntrinsicObstruction177.lean)
proves `intrinsicObstruction177` for every fitted offer,
`intrinsicNotCovered177` for the full checker and
`intrinsicCovered178` for the existing cover. This result concerns weighted
assignments. See the
[derivation and replay](Refinements.md#intrinsic-witness-bounds-at-low-peaks).

## Live survivors at order 177

At **(s, k, m) = (94, 35, −20)**, the first denominator-four profile fails
the live reserve. [Lean checks](lean/Live177.lean) three upper bounds
in numerator units. Terminal width permits 69. Accounting for the tight
bare crossing leaves 64. Of these, 52 require a marked edge to the last
vertex, which can supply 32. Thus at most **44 of the required 76** can
be live. The proof allows splitting a tag across several assignments.

A **different denominator-four profile** meets the stronger conditions.
It has 76 live units, 32 marked contacts with the last vertex and 64
units of live excess. Six bare losses use the entire crossing. Two
units of marked deficit use the entire marked slack.

[LiveObstruction177.lean](lean/LiveObstruction177.lean) proves
`Erdos151.Cap21.Paired.liveObstruction177` for every fitted offer of
the strengthened checker. `liveRejects177` rejects every generated
direction, `liveNotCovered177` excludes full coverage and
`liveCovered178` transfers the 178 result. The new witness obstructs
the arithmetic criterion.

[LiveModel.lean](lean/LiveModel.lean) adds prices for the live reserve,
live excess and final marked contacts. [LiveTrial.lean](lean/LiveTrial.lean)
derives the labels and budgets from a graph at the chosen peak.
[LiveTerminal.lean](lean/LiveTerminal.lean) proves the terminal estimate.
[LiveGenerator.lean](lean/LiveGenerator.lean) proves the soundness of
exact enumeration. See the [derivation and search](Refinements.md#live-survivors-before-the-last-deletion).

## The earlier paired obstruction at 177

[Obstruction177.lean](lean/Obstruction177.lean) proves that no fitted
offer exists at **(s, k, m) = (94, 35, −20)**. The strict degree comparison
still has minimum margin 125, attained at degree 21. Reusing the 64
directions and 219 lines from 178 covers 442,941 of 464,757 cells
in 29,744,448 exact comparisons. This leaves 21,816 cells with the original prices.

The [denominator-four profile](lean/Seven177.lean) satisfies
`jointWithSeven`. Its weighted rows defeat **every** price allowed by
the paired checker, even with an arbitrary survivor cost function and
an unrestricted list of thresholds. In `Erdos151.Cap21.Paired`,
`obstruction177` rules out a fit, `rejects177` rejects each generated
direction and `notCovered177` rules out full coverage. The companion
`pairedCovered178` transfers the existing grid to the same interface.
The [proof and search details](Refinements.md#why-the-paired-checker-fails-at-177)
explain the scope of this obstruction to the original paired checker.

## Parameterised paired checker

* [PairedModel.lean](lean/PairedModel.lean) defines
  `Erdos151.PriceCheck.Paired.model` from a cap, order, witness order,
  excess floor, repair bill and child comparison floor. `Fits` checks
  the deletion fees, crossing and penalty budget, terminal pairs and
  strict comparison of the weighted totals. `Covered` ranges over the
  model's entire grid.
* [PairedGenerator.lean](lean/PairedGenerator.lean) computes the six bounds
  for a bid with a nonempty list of supporting lines. The theorem `sound`
  turns Boolean acceptance into a proof of `Fits`.
* [PairedTerminal.lean](lean/PairedTerminal.lean) applies the terminal
  bounds to the graph at the actual remaining order n − 1 − k, given
  a proof of the child floor. It prices the inactive degrees separately.
* [PairedBridge.lean](lean/PairedBridge.lean) checks the cap-20
  specialisation against `model162` and proves `fits178_iff` for the
  archived layout. The order-178 graph proof uses the generic terminal
  theorem. Further graph applications still require the corresponding
  host inequalities and witness and comparison proofs.
* [paired_domain.py](paired_domain.py) computes integer prices at the
  specified cap and order. Only the [178 adapter](paired178.py) shifts
  the bounds to reuse the packed 179 columns. The arithmetic tests
  also exercise caps 20 and 22 with different witness parameters.

## Paired certificates at 178

The [order-178 graph reduction](lean/PairGate178.lean) uses
`Trial.reduceSeven`. The support size s, preliminary deletion count k
and peak m determine one [fitted direction](lean/PairFit178.lean).
The [lower bound](lean/PairLower178.lean) keeps the marked credit
and the bare crossing. The upper bound attaches the two terminal
degrees to each surviving initially active vertex and charges the
seven-neighbour deficit. [PairTerminal178.lean](lean/PairTerminal178.lean)
tests the two inactive degrees separately. No equality of those degrees
or other `joint` hypothesis is needed.
[Details of the inequalities](Refinements.md#the-full-grid-at-178)
include the extra marked-edge credit and the translation of the host columns.

| Check | Exact result |
|---|---:|
| Strict comparison, minimum over 22 degrees | 158 |
| Supports, 20 through 178 | 159 |
| Support and deletion pairs | 12,720 |
| Peaks, −23 through 13 | 37 |
| Cells | 470,640 |
| Uncovered with the 52 original directions | 6,234 |
| After adding the seven-neighbour direction | 5,903 |
| After also pairing the original directions | 5,756 |
| Final directions and supporting lines | 64 and 219 |
| Direction comparisons in the final replay | 30,120,960 |
| Uncovered in the final replay | 0 |
| Minimum scaled margin | 74 |
| Limiting (s, k, m), zero-based table | (98, 40, −19), 48 |

[paired178.py](paired178.py) reconstructs the bounds and selectors
from [prices178.json](prices178.json). For the first three counts it
enumerates all ordered degree pairs subject to the original width
bound. The final cover uses supporting lines, so Lean can check 22
one-degree inequalities per line. It also checks every admissible host
and deletion label for the columns in use, including interior choices.
The integer replay takes the best margin over all 64 directions.
The Lean selector only needs a positive margin for each cell.

[PairColumns178.lean](lean/PairColumns178.lean) and
[PairTable178.lean](lean/PairTable178.lean) prove soundness for each
selected support, deletion count and peak. The 16 batches check the
64 directions against the shared `Inputs179` columns. Each row selector
combines the successful peaks of one to seven directions.
[PairSelector178.lean](lean/PairSelector178.lean) proves soundness of
the packed comparison and the 20 bands prove the resulting rows.
[All178.lean](paired/All178.lean) combines these into `covered178`.

## Why the original checker stops at 179

[Minimum21.lean](lean/Minimum21.lean) proves `Erdos151.Cap21.minimum21`.
The least order satisfying `Closes` is 179. This criterion combines the
strict degree comparison with the cap-20 child floor, witness order 20,
excess floor 16, the adaptive score, the six groups of rows and the
crossing price. [Endpoint179.lean](lean/Endpoint179.lean) preserves
the original theorem `Erdos151.Cap21.safe22` and its scalar checker.
Pairing changes the arithmetic criterion, so the new result is
consistent with `minimum21`.

* At each order through 172, a degree in the range 0 to 21 fails the
  strict comparison. A kernel computation checks the entire range.
* At **every order from 173 through 178**, support 94, deletion count 35
  and peak −20 defeat **every bid**, including bids with arbitrary lists
  of integer thresholds. The six exact [weighted profiles](lean/Profiles21.lean)
  have denominator 1,024 through order 177 and 65,536 at order 178.
  They need only satisfy the arithmetic constraints. No realisation by a
  graph is assumed.
* [Limit21.lean](lean/Limit21.lean) bounds each sample by the scalar
  maximum for its group. [Dual21.lean](lean/Dual21.lean) checks group
  sizes, exact cancellation of all three signed flows and the lower
  bounds for every nonnegative price. A threshold at most −20 contributes
  zero. The two energy bounds suffice for thresholds above 13. Lean checks
  the remaining 33 thresholds individually. Summing the sample inequalities
  contradicts strict price separation.
* At 179 the comparison succeeds, and the selector supplies an accepted
  bid in every cell. Minimality within this criterion therefore follows
  independently of how the prices were found.

## Testing the arithmetic relaxation

The [integer and parity tests](Refinements.md) revisit the original
cap-20 obstructions and examine the cap-21 obstruction cell. They preserve
the definition of `Closes`. In particular, the proofs of minimum order for
the original checker do not assert minimality for a strengthened checker.

[TrialInterface.lean](lean/TrialInterface.lean) generalises the
graph-to-checker interface over the cap, order and witness parameters.
A trial records one row per vertex, the actual deletions, and both
terminal degrees for each vertex. The interface supplies necessary
parity, initial selection, local degree and marked-edge constraints.
The order-179 proof uses the same scalar certificate for every trial
in a given grid cell.

The [active-survivor inequality](Refinements.md#pairing-the-active-survivors)
rules out every pairing of the eight archived degree histograms. Five
orders allow new tagged degrees with the original host counts. At 161,
176 and 178, the [fixed-host bounds](lean/FixedHosts.lean) force a
change in the host data. Reweighting the same host types gives
[joint assignments](lean/Reweighted.lean) there too.

At order 178, [Lean proves two minimum denominators](lean/Denominators178.lean)
for the original `joint` predicate. Arbitrary reweighting of the 33
archived host labels has minimum denominator **two**. With the full
host domain, [an integral joint profile](lean/Unit178.lean) uses 11 new
labels and passes both side comparisons with sums 0 and 6. Thus all
eight cells have integral joint profiles when host types are free.
See the [proof and exact
replay](Refinements.md#minimum-denominators-at-order-178).

The [marked-edge count](Refinements.md#marked-edges-used-by-deletions)
rules out eight of the first ten joint assignments, including the three
then known at 178. Only 174 and 175 pass `jointWithEdges` among these examples.
[Lean proves](lean/MarkedPayment.lean) that a joint profile passes the
cut exactly when its paid surplus covers twice the number of marked
edges from deleted to initially inactive vertices.

At 178, [two new full-domain witnesses](Refinements.md#full-domain-jointwithedges-at-178)
satisfy `jointWithEdges`. The [integral profile](lean/EdgeUnit178.lean)
requires all 331 available marked edges. The [half-integral
profile](lean/EdgeHalf178.lean) requires all 667 in numerator units.
Both have zero paid surplus. In each, the deleted rows have no marked
contacts with initially inactive vertices.
[EdgeDenominators178.lean](lean/EdgeDenominators178.lean) proves
existence at both denominators and minimum denominator **one**.

The [seven-neighbour bound](Refinements.md#seven-marked-neighbours-at-equality)
excludes both assignments from the stronger `jointWithSeven` predicate.
Equality forces each surviving initially active vertex to have at least
seven marked neighbours among those survivors. The first tagged pair
in each assignment has degree sum 28 where at least 31 is required.
[Seven178.lean](lean/Seven178.lean) proves these failures and checks
the version with positive slack on the assignments at 174 and 175.

[SevenDomain178.lean](lean/SevenDomain178.lean) proves the
[full-domain exclusion](Refinements.md#full-domain-exclusion-at-178).
At support 94, deletion count 35 and peak −20, **no positive denominator**
admits a `jointWithSeven` profile at order 178. The full deficit inequality
alone suffices among the three new tests. The proof covers arbitrary host
types and multiplicities within this cell. The paired checker extends the
argument to the full order-178 grid.

## The original graph reduction at 179

[Comparison21.lean](lean/Comparison21.lean) advances the cap-20 edge floor.
[Host179.lean](lean/Host179.lean) checks the repair envelope on all 253
degree pairs. [Peak179.lean](lean/Peak179.lean) bounds the adaptive peak
between −23 and 13. [Crossing179.lean](lean/Crossing179.lean) proves the
nonnegative crossing sum from the [cap-20 argument](../Cap20Research/README.md).
For each deleted vertex it charges twice the bare degree at selection,
less the initial bare degree and the bare degree outside the initial
support. In the sum this counts bare edges to the surviving active vertices.

[Balance179.lean](lean/Balance179.lean) combines the trajectory inequalities.
[Gate179.lean](lean/Gate179.lean) derives the graph exclusion from the
coverage criterion. [Generator179.lean](lean/Generator179.lean) uses the
parameterised scalar price generator from caps 19 and 20, retaining the
full list of cuts and the crossing coefficient. It proves both directions
between acceptance and existence of fitted bounds. The endpoint goes
through `checked179` and `covered179` with all six [fit obligations](lean/Bid179.lean)
and the strict total inequality.

## Certificate arithmetic at 179

| Quantity | Exact value |
|---|---:|
| Integer directions | 52 |
| Support sizes | 160 |
| Support and deletion pairs | 12,880 |
| Integer peaks | 37 |
| Cells | 476,560 |
| Direction comparisons | 24,781,120 |
| Uncovered cells | 0 |
| Minimum scaled margin | 29,392 |
| Limiting support, deletion count, peak | 80, 37, −23 |
| Winning direction there, indexed from 1 | 21 |

[replay.py](replay.py) uses integer matrices with overflow checks.
[generate.js](generate.js) uses the BigInt engine with the archived
[prices](prices179.json) and emits the Lean certificates. The terminal
shortcut in that engine requires the crossing price to be at most twice
the paid price. Lean checks all admissible labels, including interior
marked degrees and both sides of score ties.

[Rows179.lean](lean/Rows179.lean) covers 12,188 inactive rows and 27,132
labelled live rows. [Blocks179.lean](lean/Blocks179.lean) joins four
separately checked parts of each live column. [Threshold179.lean](lean/Threshold179.lean)
reconstructs the two clipped quotients for all 36 cuts from six columns
indexed by residues modulo three. [Axes179.lean](lean/Axes179.lean) proves
that the vector checks imply the scalar bounds. [Sheet179.lean](lean/Sheet179.lean)
proves soundness of each row selector. [All179.lean](generated/All179.lean)
combines the proofs for all 160 support sizes.

[Certificates.sha256](Certificates.sha256) pins the generated sources and
replay report at 179. [Paired.sha256](Paired.sha256) pins the 39
generated sources at 178. [Capped.sha256](Capped.sha256) pins the 51
generated sources at 177. [Reach.sha256](Reach.sha256) pins the 61
generated sources at 176. [Priority.sha256](Priority.sha256) pins the 43
generated sources at 175. [Down.sha256](Down.sha256) pins the 60
generated sources at 174. [Nested.sha256](Nested.sha256) pins the 209
generated sources at 173. [Verification.txt](Verification.txt) records
2,551 modules, their kernel replays and 7,304 axiom reports. The permitted axioms
are `propext`, `Classical.choice` and `Quot.sound`. No solver is needed to check the proofs.

## Reproduction

Use Lean 4.33.1, the pinned Lean134 dependencies, Node.js 18 or newer,
Python 3 and NumPy. Run these commands from the repository root for a new
checkout. The initial steps follow the [cap-19 build](../Cap19Research/AdaptiveClosure/README.md).

```sh
extension="$PWD/Cap21Research"
python3 Cap18Research/Lean134/prepare.py
cd Cap18Research/Lean134/project
lake update
lake exe cache get
lake env python3 rebuild.py
python3 -B ReplayPrices19.py
lake env python3 -B "$extension/verify.py" --deps "$PWD/build" --jobs 2 --replay
```

The script builds the AdaptiveClosure core and the eight required cap-20
modules, then checks the new sources in a fresh build directory. It
regenerates all certificate files, audits the axiom reports and runs
`leanchecker -v` on each module with `--replay`, including thirteen additional
Lean134 witness modules. The build stages `NineTens.lean` in the temporary
directory from [Nine.lean](../WitnessOrder/Nine.lean) through `nine_loss`
and [TightCuts.lean](../WitnessOrder/TightCuts.lean) from `fine_cut` onward.
It imports `WitnessOrder.Drop` for this subset, preserving the proof bodies
and avoiding dependencies outside the Lean134 build. Allow several
gigabytes per worker. With the matching compiled AdaptiveClosure
modules available,
`--cap19 /path/to/oleans` reuses them.

For arithmetic alone, run `python3 -B verify.py --arithmetic-only` in this
directory. Run `python3 -B paired177.py` for the 177 grid, direct checks of
the earlier witness and the two parameter controls. Run
`python3 -B live177.py` for the live bounds through the split profiles.
Run `python3 -B search_exact177.py` for the coupled count grid and
`python3 -B search_shared177.py` for the shared layers and sizes.
Run `python3 -B link177.py` for the independent census of links.
Run `python3 -B search_maximum177.py` for the exact maxima replay.
Run `python3 -B search_spectrum177.py` for every intermediate assignment.
Run `python3 -B search_z177.py` for the integral Z witnesses and their first deletion types.
Run `python3 -B search_second177.py` for both ordered units and all five full-domain exclusions.
Run `python3 -B search_third177.py` for the three-deletion classification and endpoint mixtures.
Run `python3 -B search_fifth177.py` for the five-deletion table and the fixed-weight tests.
Run `python3 -B search_fourth177.py` for the four-deletion table, interval witnesses and signed price trees.
Run `python3 -B search_sixth177.py` for the six-deletion classification.
Run `python3 -B immediate177.py` for the subset fees and the reweighted assignment.
Run `python3 -B search_sorted177.py` for the sorted fees and all 1,848 pairs.
Run `python3 -B frontier177.py` for the marked-contact certificate and the 444 exclusions.
Run `python3 -B capped177.py` for the full order-177 grid.
Run `python3 -B reach176.py` for the capped replay and the full order-176 grid.
Run `python3 -B priority175.py` for the 90-direction replay and the full order-175 grid.
Run `python3 -B down174.py` for the 45-direction replay and the full order-174 grid.
Run `python3 -B descend173.py` for the 105-direction replay and the full order-173 grid.
To regenerate the certificates separately, run
`python3 -B descend173.py /path/to/new-173-directory`,
`python3 -B down174.py /path/to/new-174-directory`,
`python3 -B priority175.py /path/to/new-175-directory`,
`python3 -B reach176.py /path/to/new-176-directory`,
`python3 -B capped177.py /path/to/new-177-directory`,
`python3 -B paired178.py /path/to/new-178-directory` or
`node generate.js /path/to/new-179-directory`.

The optional searches below used NumPy 2.3.5 and SciPy 1.17.0. Solver
versions may affect the chosen prices or profiles. Choose fresh output
paths and run the commands in this directory.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B search_down174.py
OPENBLAS_NUM_THREADS=1 python3 -B search_priority175.py
OPENBLAS_NUM_THREADS=1 python3 -B search_reach176.py /tmp/new-prices176.json
OPENBLAS_NUM_THREADS=1 python3 -B search_capped177.py /tmp/new-prices177.json
OPENBLAS_NUM_THREADS=1 python3 -B search.py /tmp/new-prices179.json
OPENBLAS_NUM_THREADS=1 python3 -B profiles.py /tmp/Profiles21.lean
```
