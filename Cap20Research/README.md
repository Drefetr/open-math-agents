# Erdős 151 · Cap 20 at order 162

Every K₄-free graph on at least **162 vertices** has a safe set of exactly
**21 vertices**. A safe set contains no triangle and no ambient bare edge.
An edge is bare if it lies in no triangle of the original graph.

[Endpoint162.lean](lean/Endpoint162.lean) proves `Erdos151.Cap20.safe21` for
an arbitrary simple graph on `Fin n`. The only hypotheses are `162 ≤ n` and
`G.CliqueFree 4`. The theorem `twenty_one` gives the version with at least
21 vertices. The proof rules out `graphCap G 20` at 162 and lifts the
exclusion by restriction. Safety passes to a subset of exactly 21 vertices.

## What is minimal

[Minimum20.lean](lean/Minimum20.lean) proves `Erdos151.Cap20.minimum20`.
The least order satisfying `Closes` is 162. This criterion uses the strict
degree-by-degree comparison with the cap-19 child floor, witness order 20,
excess floor 16, the adaptive score, the six row groups and the prices
defined here. Whether 161 vertices suffice for the **graph theorem** remains
open in this calculation.

* At every smaller order through 159, at least one degree fails the strict
  comparison test. Lean checks this finite disjunction directly.
* At both 160 and 161, support 70, deletion count 26 and peak −18 defeat
  **every** bid. The proof permits arbitrary signed flow prices,
  nonnegative integer prices and unrestricted lists of integer thresholds.
  [Profiles20.lean](lean/Profiles20.lean) gives a weighted collection of
  rows at each order. Its denominator is 1 at 160 and 1,024 at 161.
* [Limit20.lean](lean/Limit20.lean) bounds each sample by the scalar
  generator's corresponding maximum. [Dual20.lean](lean/Dual20.lean)
  proves that the group counts match, the signed columns cancel and each
  unsigned column reaches its target. Thresholds at most −18 contribute
  zero. Those above 12 follow from the two energy bounds. Lean checks the
  remaining 30 thresholds. Summing the row bounds contradicts strict
  separation, regardless of the search procedure. These are obstructions
  in the arithmetic relaxation. No graph realisability is assumed.

## The price that closes the grid

The graph reduction uses the [adaptive walk](../Cap19Research/AdaptiveClosure/Trajectory.md).
Let S be the initially active set, F the vertices remaining after the
terminal deletion, and A the deleted vertices. For each deleted vertex x,
let b be its initial bare degree, h its bare degree outside S and B its
bare degree at selection. Then

    ∑ over x in A of (2B − b − h) = number of bare edges from A to F ∩ S ≥ 0.

An edge inside A is counted once at its earlier endpoint in the sum of B
and twice in the sum of b. Edges into the initially inactive set cancel
against h. [Crossing162.lean](lean/Crossing162.lean) proves the inequality
by telescoping bare mass. [Balance162.lean](lean/Balance162.lean) adds the
nonnegative crossing price to the selected rows. The other four coordinates
still use the original parameterised generator.

[Comparison20.lean](lean/Comparison20.lean) advances the comparison floor
to cap 19. [Host162.lean](lean/Host162.lean) checks the repair envelope on
all 231 degree pairs. [Peak162.lean](lean/Peak162.lean) proves the peak
range −21 through 12. [Gate162.lean](lean/Gate162.lean) connects coverage
of the finite arithmetic grid to the graph exclusion.

## Computation and trust

The optional [search](search.py) uses SciPy to propose prices. The archived
[81 directions](prices162.json) suffice for reproducibility. [replay.py](replay.py)
uses integer coefficient matrices with an overflow check. [generate.js](generate.js)
uses the shared BigInt price engine and writes Lean input, direction and
selector modules. Its terminal shortcut requires the crossing price to be
at most twice the paid price. Lean checks **all** admissible labels, including
interior marked degrees and both sides of score ties.

| Quantity | Exact value |
|---|---:|
| Support sizes | 143 |
| Support and deletion pairs | 10,296 |
| Integer peaks | 34 |
| Cells | 350,064 |
| Direction comparisons | 28,355,184 |
| Uncovered cells | 0 |
| Minimum scaled margin | 35,395 |
| Limiting support, deletion count, peak | 67, 25, −15 |
| Winning direction there, indexed from 1 | 46 |

[Rows162.lean](lean/Rows162.lean) covers 10,206 inactive rows and 18,564
labelled live rows. It joins encoded words by marked degree.
[Threshold162.lean](lean/Threshold162.lean) reconstructs the two clipped
quotients for each cut from six columns indexed by residues modulo three.
[Axes162.lean](lean/Axes162.lean) proves the vector checks imply the scalar
bounds. [Sheet162.lean](lean/Sheet162.lean) checks each selected direction,
all six coordinates and the strict inequality for every row. The proof
of [All162.lean](generated/All162.lean) combines the support modules.
[Generator162.lean](lean/Generator162.lean) proves that fitted bounds imply
acceptance by the scalar generator and that acceptance produces fitted
bounds. The endpoint passes through both statements.

[Verification.txt](Verification.txt) lists all 282 compiled modules, their
kernel replays and 266 axiom reports. [Certificates.sha256](Certificates.sha256)
pins the generated sources and the arithmetic report.

The kernel checks the arithmetic proofs. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`. Neither the optimiser nor
the external replay programs supply axioms.

## Reproduction

Use Lean 4.33.1, the pinned Lean134 dependencies, Node.js 18 or newer,
Python 3 and NumPy. Run the following from the repository root for a new
checkout. The first steps follow the [cap-19 build](../Cap19Research/AdaptiveClosure/README.md).
The verification script builds the required cap-19 modules before cap 20.
Allow several gigabytes per worker for kernel reduction.

```sh
extension="$PWD/Cap20Research"
python3 Cap18Research/Lean134/prepare.py
cd Cap18Research/Lean134/project
lake update
lake exe cache get
lake env python3 rebuild.py
python3 -B ReplayPrices19.py
lake env python3 -B "$extension/verify.py" --deps "$PWD/build" --jobs 2 --replay
```

With the matching compiled modules available on the Lean search path,
`--cap19 /path/to/AdaptiveClosure/oleans` reuses them. The script creates a
fresh output directory for cap 20. It checks the inventory, regenerates
the certificate sources and replay report, audits axiom output, and runs
`leanchecker -v` on every cap-20 module with `--replay`.

For arithmetic alone, run these commands in this directory.

```sh
python3 -B verify.py --arithmetic-only
node generate.js /path/to/new-directory
```

To repeat the optional search, run
`OPENBLAS_NUM_THREADS=1 python3 -B search.py /path/to/new-prices.json`.
The recorded search used NumPy 2.3.5 and SciPy 1.17.0. Different solver
versions may return different valid directions.
