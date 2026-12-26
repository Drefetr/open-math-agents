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

## Pairing the active survivors

Let A be the initially active vertices left after the preliminary and
final erasures. It has s − k − 1 members. At **each** surviving vertex x,
the sum of the two side degrees lies between two quantities on the
initial row.

    2h(x) + r′(x) ≤ d₀(x) + d₁(x) ≤ W(x)

The singleton terminal load is the surviving marked degree plus twice
the surviving bare degree. Initially inactive neighbours are never
erased, giving the lower bound. Including all initial neighbours gives
the upper bound. [TrialInterface.lean](lean/TrialInterface.lean) proves
both in `Trial.ready`, identifies A in `tagged_record` and counts it in
`Ready.tagged_card`. The original inactive bound remains available as
`Ready.budget`.

[TrialBudget.lean](lean/TrialBudget.lean) proves `Ready.activeCut` for
every integer r.

    ∑ x ∈ A (2r − W(x))₊ ≤ ∑ x ∈ A [(r − d₀(x))₊ + (r − d₁(x))₊]

The two sides depend only on the initial survivor rows and the pooled
tagged degree counts. Each archived `d1` sample contributes **twice**
its recorded multiplicity. [SurvivorProfiles.lean](lean/SurvivorProfiles.lean)
proves all eight violations and `noMatching20` and `noMatching21`.
Even arbitrary reassignment between sides and further rational splitting
of the weights cannot pair these two histograms. The archive is unchanged.

| Order | r | Left | Right | Violation |
|---|---:|---:|---:|---:|
| 160 | 11 | 23 | 0 | 23 |
| 161 | 12 | 42 | 0 | 42 |
| 173 | 11 | 24 | 0 | 24 |
| 174 | 12 | 57 | 42 | 15 |
| 175 | 13 | 73 | 0 | 73 |
| 176 | 12 | 54 | 0 | 54 |
| 177 | 13 | 90 | 52 | 38 |
| 178 | 13 | 359/4 | 0 | 359/4 |

## What can change when degrees are chosen anew?

At **160, 173, 174, 175 and 177**, changing just the tagged degree values
suffices. [JointProfiles.lean](lean/JointProfiles.lean) retains every
host multiplicity, deletion label and inactive degree. A tag block
contains a count, a zero-based index in the surviving active rows and
two degrees. The checker requires the blocks to exhaust each row
exactly. It checks both bounds at that row before expanding to the
original six groups. It also tests each side separately for both group
counts, even total degree and nonnegative comparison sum.

At **161, 176 and 178**, even replacing every terminal degree on both
sides fails with the original host counts and deletion labels.
[FixedHosts.lean](lean/FixedHosts.lean) uses only the two width
histograms, the cap and the two degree budgets. The signed inactive flow
fixes the inactive sum I. If P is the host contribution to the paid
inequality, the active sum is at most P − I. The combined comparison
must be nonnegative. The bounds below are in the original profile units.

| Order | Active budget | Inactive budget | Combined comparison at most |
|---|---:|---:|---:|
| 161 | 1,032 | 2,972 | −120 |
| 176 | 1,452 | 2,676 | −128 |
| 178 | 6,210/4 | 10,924/4 | −2,996/4 = −749 |

For the one-degree comparison contribution z, take the difference
u = z(t) − z(t−1). For each width W, bound z(l) + z(r) − u(l+r) by
evaluating it at the balanced split of min(W,2t). Lean verifies u ≥ 0
and checks **every** ordered pair l,r in [0,C] with l+r ≤ W. Summing and
using the degree budget proves the bound even after clearing a further
denominator. The active values of t are 13, 14 and 15 respectively.
The inactive value is 17 throughout. The Python replay instead takes
the maximum directly over all allowed pairs.

### Reweighting the same host types

[Reweighted.lean](lean/Reweighted.lean) changes multiplicities and
degrees at the three remaining orders. The `usesHosts` test checks that
each role, initial cut row and deletion label already occurred at the
same order. The following are the new joint assignments. Entries in the
last two columns are numerators with the indicated denominator.

| Order | Host multiplicities | Denominator | Side degree sums | Side comparison sums |
|---|---|---:|---|---|
| 160 | Fixed | 1 | 1,970 and 1,968 | 2 and 4 |
| 161 | Reweighted | 1 | 2,002 and 2,002 | 14 and 6 |
| 173 | Fixed | 1 | 1,954 and 1,954 | 120 and 170 |
| 174 | Fixed | 1 | 2,022 and 1,996 | 3,506 and 94 |
| 175 | Fixed | 1 | 2,048 and 2,032 | 2,274 and 178 |
| 176 | Reweighted | 1 | 2,070 and 2,070 | 128 and 128 |
| 177 | Fixed | 1 | 2,108 and 2,108 | 6 and 18 |
| 178 | Reweighted | 3 | 6,436 and 6,436 | 0 and 0 |

[JointCuts.lean](lean/JointCuts.lean) proves that the checked blocks give
a matching of the prescribed histograms and that all eight new profiles
pass the active cut for every integer r. The inactive degrees still come
in equal pairs on their original rows. The `joint_block` theorems apply
weak duality to the original scalar checker.

At 178, evenness is checked on the **scaled** sums. The denominator-three
profile is a rational obstruction. Whether an integral assignment exists
there remains unresolved. None of the profiles constructs a graph or
certifies a complete deletion sequence. Both graph endpoints and the
scope of the original minimum theorems are unchanged.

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

Run `python3 -B check_profiles.py` here for a solver-free replay of the
archived and new Lean data. This independently checks both sides of the
eight cuts, all three fixed-host bounds and each joint profile. The full
Lean build also checks every theorem without calling a solver.

The optional searches below use fresh output paths. The first keeps
the host counts and inactive degrees fixed. The second reweights only
host types present at the given order. Neither requires a price search.

```sh
for n in 160 173 174 175 177
do
  OPENBLAS_NUM_THREADS=1 python3 -B paired_search.py "$n" "/tmp/fixed$n.json"
done
for n in 161 176 178
do
  OPENBLAS_NUM_THREADS=1 python3 -B paired_search.py "$n" "/tmp/reweighted$n.json" \
    --hosts reweight --restrict-degrees
done
```

The default fixed search enumerates every possible ordered active pair
within the two bounds. The optional `--restrict-degrees` flag limits the
proposal ranges for the reweighting experiments. Omitting it allows all
ordered pairs for both groups. At 178, the original counts are in units
of one quarter and the reweighting search defaults to thirds. Use
`--denominator 1` with `--hosts reweight` to try integral weights.
Only `--hosts shortlist` runs a new LP to propose other host types.

Each JSON row contains a multiplicity, one of the four host roles and
eight integers `[marked, bare, bare into support, marked into support,
e, B, left, right]`. Erased rows have zero degree placeholders. The
integer solver receives both degrees together on one column. The exact
replay expands a surviving row into one host and one degree on each
side. No free-standing terminal samples can be proposed.

The searches use SciPy 1.17.0 and NumPy 2.3.5. The fixed searches and
the reweighting at 161 use HiGHS. The reweightings at 176 and 178 use
PySCIPOpt 6.4.0. Use `--solver highs` for SciPy alone or `--solver cp`
for OR-Tools 9.15.6755. Solver versions and time limits may affect which
assignment is returned. Failure to find one gives no infeasibility proof.
