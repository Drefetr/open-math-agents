# Erdős 151 · Cap 21 at order 178

Every K₄-free simple graph on **at least 178 vertices** has a safe set of
**exactly 22 vertices**. A safe set contains no triangle and no bare edge.
A bare edge belongs to no triangle in the ambient graph.

[Endpoint178.lean](lean/Endpoint178.lean) proves
`Erdos151.Cap21.Paired.safe22` for a graph on `Fin n` from `178 ≤ n` and
`G.CliqueFree 4`. First `no_cap21_178` excludes the cap at order 178.
Then `no_cap21_of_178_le` lifts the exclusion to every larger order.
Finally `twenty_two` gives at least 22 vertices and `safe22` takes a subset.
The proof gives a sufficient order. Minimality for graphs and for the
paired checker remains open here.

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
generated sources at 178. [Verification.txt](Verification.txt) records
350 cap-21 modules, their kernel replays and 655 axiom reports. The permitted axioms
are `propext`, `Classical.choice` and `Quot.sound`. Neither search program
is needed to check the proof.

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
`leanchecker -v` on each module with `--replay`. Allow several gigabytes
per worker. With the matching compiled AdaptiveClosure modules available,
`--cap19 /path/to/oleans` reuses them.

For arithmetic alone, run `python3 -B verify.py --arithmetic-only` in this
directory. To regenerate either set of certificates separately, run
`python3 -B paired178.py /path/to/new-178-directory` or
`node generate.js /path/to/new-179-directory`.

The optional searches below used NumPy 2.3.5 and SciPy 1.17.0. Solver
versions may affect the chosen prices or profiles. Choose fresh output
paths and run the commands in this directory.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B search.py /tmp/new-prices179.json
OPENBLAS_NUM_THREADS=1 python3 -B profiles.py /tmp/Profiles21.lean
```
