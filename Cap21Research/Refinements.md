# Integer profiles and terminal degrees

The cap-20 tests use the single cell `(s,k,m) = (70,26,−18)` at orders
160 and 161. The cap-21 tests use `(94,35,−20)` at orders 173 through 178.
These are local feasibility tests. They do not search a new grid.

## What changes at cap 20

The original [profile at 160](../Cap20Research/lean/Profiles20.lean) has
total bare degree 2,177. Each bare edge contributes two, so this is
impossible. At 161 the total is 2,249,484 / 1,024, which is not an integer.
[Refinement20.lean](lean/Refinement20.lean) proves both facts and checks
new integer weights on subsets of the same respective sample lists.

| Order | Weights | Total bare degree | Initial maximum | Degree sum per terminal side |
|---|---|---:|---:|---:|
| 160 | Reweighted | 2,190 | 7 | 1,964 |
| 161 | Reweighted | 2,176 | 8 | 2,000 |
| 160 | New types, paired | 2,172 | 9 | 1,968 |
| 161 | New types, paired | 2,182 | 6 | 2,002 |

All four assignments use denominator one. They satisfy the original
`feasible` predicate, including the six group counts, signed flow
equalities, price inequalities and threshold checks. They have even bare
and marked degree sums on the whole vertex set, the active set, and its
complement. The terminal multisets can be split into two identical sides,
each with the correct counts, even degree sum and nonnegative comparison
sum. In particular these tests do not rely on odd entries cancelling
between the two sides.

The first deletion is a further constraint. While the full support is
present, its selected labels must be the initial labels and its score
must attain the maximum among the active rows. The score column above is
`3e + 2B − 2(C−8)`. The first parity-only reweightings failed this test.
The displayed reweightings enforce it as well. Theorems `refined160` and
`refined161` check them, and `stillBlocked160` and `stillBlocked161` apply
weak duality to arbitrary bids.

## A stronger necessary inequality

At an initially inactive vertex x, let W be the initial marked degree
plus twice the initial bare degree. Write d₀ and d₁ for the two terminal
side degrees **at x**. Both count bare edges and each surviving marked
edge belongs to just one side. Deletions can only decrease the total.
Hence d₀ + d₁ ≤ W. The definitions of the six price groups use `d0` for
both inactive side degrees and `d1` for both active side degrees.

This local inequality rules out every assignment confined to either
original cap-20 sample list. In both lists the last vertex has two marked
neighbours outside the initial support. Consequently some inactive vertex
has a marked neighbour in the support. Every such inactive type on those
lists has W < 32, yet each available inactive terminal degree is at least
16. Theorem `excluded_supports` proves the contradiction with arbitrary
multiplicities. It uses the last row, the inactive rows and the inactive
terminal degrees only.

Summing the pointwise inequality after taking positive parts gives the
following additional test for each integer r, where (u)₊ = max(0,u).

    ∑ inactive (2r − W)₊ ≤ ∑ inactive [(r − d₀)₊ + (r − d₁)₊]

[TrialBudget.lean](lean/TrialBudget.lean) proves this inequality for every
ready trial. At r = 16, all eight original profiles have right side zero.
The table gives the left side in units of the indicated denominator.

| Order | Denominator | Left side numerator |
|---|---:|---:|
| 160 | 1 | 26 |
| 161 | 1,024 | 44,642 |
| 173 | 1,024 | 29,693 |
| 174 | 1,024 | 25,519 |
| 175 | 1,024 | 16,211 |
| 176 | 1,024 | 22,880 |
| 177 | 1,024 | 23,788 |
| 178 | 65,536 | 1,642,673 |

The two cap-20 integer reweightings violate the inequality by 36 and 48.

## Allowing new row types

[Paired20.lean](lean/Paired20.lean) and [Paired21.lean](lean/Paired21.lean)
record new assignments. Each inactive row is assigned the same integer
degree d on each terminal side, with 2h + r′ ≤ 2d ≤ W. Here h and r′
count bare and marked neighbours outside the initial support. These
neighbours all survive. Assigning equal degrees is a choice in the
construction. General graph trials may have different side degrees.

The assignments at 160, 161 and 173 through 177 pass all the preceding
arithmetic tests. In particular `all_cuts` holds for every integer
threshold. The proofs expand each inactive sample into one initial row
and two side degrees, then check the original dual conditions with
denominator one. The existence of these assignments prevents this
combination of tests from ruling out the corresponding cells.

At 178, a new assignment with denominator **four** passes the paired
budget and the initial maximum test. Theorems `paired178` and
`paired_block178` certify it. The positive-part inequality holds for
every integer threshold by `all_cuts`. The search for denominator one at
this cell is inconclusive. A rational assignment can obstruct a linear
price argument while leaving an integer refinement open.

None of the profiles is a graph construction. They omit, among other
things, consistency of the full sequence of live sets and the joint
realisation of the two terminal graphs. The cap-20 and cap-21 minimum
theorems refer to their respective original scalar checkers.

## Using the general interface

[TrialInterface.lean](lean/TrialInterface.lean) defines `Trial`, indexed
by the graph order. `Trial.route` takes a parameterised price model, the
order and excess floors for witnesses, and a proof that the original graph
is not colourable. It extracts the ledger from the adaptive walk.
`Trial.ready` derives the integer trial conditions from the actual series
and its terminal colouring. The proof of the degree bound applies the
terminal load identity to a singleton.

`Trial.Solves` permits a checker to inspect the complete trial as well as
the support size, deletion count and peak. `Trial.reduce` gives the proof
consuming the checker the same series and terminal colouring. The current
[order-179 application](lean/Gate179.lean) uses a uniform fitted bid per
cell. A more selective checker can use the per-vertex labels and degree
pairs, provided its proof discharges that same interface.

## Repeating the tests

Run `python3 -B check_profiles.py` here for a separate integer replay.
It checks the archived Lean data against the coefficient formulas,
including the sign of each threshold inequality. The full Lean build
checks every theorem and does not call a solver.

For a fresh paired search, run the following with an unused output path.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B paired_search.py 160 /tmp/paired160.json
OPENBLAS_NUM_THREADS=1 python3 -B paired_search.py 178 /tmp/paired178.json
```

The program solves one LP with the extra thresholds, keeps near-maximal
rows, then imposes integer counts, parity and a prescribed first score.
The JSON file records the order and denominator, followed by rows with
a multiplicity, role and seven integers
`[marked, bare, bare into support, marked into support, e, B, d]`.
The search at 178 defaults to denominator four. Use `--denominator 1`
for the integer test. The solver only proposes data. Every returned solution is checked with
unbounded integers. Changing the radius, score, time limit or solver
can change the answer. Failure to find an assignment gives no certificate
of infeasibility.

The search uses SciPy 1.17.0 and NumPy 2.3.5. The optional CP-SAT and
SCIP backends used OR-Tools 9.15.6755 and PySCIPOpt 6.4.0 respectively.
The fixed solver settings in the script select the backend for each
order. Use `--solver highs` for SciPy alone.
