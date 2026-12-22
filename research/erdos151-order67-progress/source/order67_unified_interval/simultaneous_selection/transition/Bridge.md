# Original and reduced hosts with a common marked support

This calculation is for an **original** noncolourable obstruction
with 33 highs. All results are necessary conditions. In particular
the lists describe projections, without asserting any graph exists.
Subscript 0 means original, s signed before completion, 1 reduced
after completion. Except where specified, use unadorned letters for
the completed host. In this file m always counts marked crossing edges
from A to its exterior O. In the integration files this count is c.

## Two signs and one starting population

Use the changed set in [BeforeCompletion](BeforeCompletion.md). Minimize
the number of positive signs on this set as in [Canonical](Canonical.md).
Consider both this signing and its complete reversal, each followed
by its own diameter completion. They have the same marked graph,
critical union R, active vertices, k, E, internal marked excess e and
crossings m. They need not have the same bare graph, D, H, X or
inactive vertices. Even the signed and final bare graphs on one side
may differ.

For u the sum of total degree deficits on A, and z the number of bare
edges internal to A, in each host

    m=D−e−u,      K=5a−e−u−2z.

Here K counts all cut edges. Bound z by the respective range of K,
nonnegativity and the [ambient cap](../../inactive_recurrence/Coverage.md)
on 2z+e. Only 0≤z≤39 is needed. The possibilities form an integer
interval. Keep one common z₀ on the two sides.

Exactly i=(e₀−e)/2 internal marked edges and c=m₀−m crossing edges
change status. Of these let p and q become bare respectively. The
other i−p and c−q are deleted. The reverse side interchanges these
counts. A changed internal edge lies in an original triangle, all
three edges of which are internal or crossing. Both signs must occur
among the changed internal and crossing edges if i>0. If i=1, c=0
is therefore impossible. No change touches R.

    D_s=D₀−2p−q,      u_s=u₀+2(i−p)+c−q.

For gain G=D₀−D, the numbers of completion insertions inside A and
across the cut are z−z₀−p and G−2(z−z₀)−q. Nonnegativity gives
G≥2p+q. For a final interval [lo,hi] for z we need

    lo−⌊(G−q)/2⌋ ≤ z₀ ≤ hi−p.

The code intersects the two sides' masks of z₀ before accepting any
record. It does not require the same terminal record. Both sides
must pass the [joint integration projection](../../integration/JointProof.md).
Only on a side with 2(2p+q)≥2i+c require the stronger active-debt
route there. This inequality holds on at least one side, and both
in a tie. Minimizing total positives need not minimize active debt.

## Exterior transport

All active vertices remain low because k≥8. No original high can
cease being high. The number of promotions is H−33≤34−a. On the
minimum-positive side apply the [promotion DP](Promote.md) to the
original and final inactive-defect masks and the signed active
shortfall D_s. Its inputs include b₀,h₀, the two kinds of signing
incidence and the final b,h. The DP and the signed loss price give
the X threshold in Bridge.py. Relaxing the opposite side to defect
monotonicity and taking independent extrema of the other quantities
can only enlarge the resulting tables.

Use [SmallCut](SmallCut.md) and [Eleven](Eleven.md) in both completions.
At m≤11 there are at most two marked exterior vertices and at most
one exterior marked edge, possible only at m≥9. Hence

    W ≤ 18a−2D+e+2m+2[m≥9]+18H+2X+10r,     r=67−H−a.

Indeed the active contribution is 18a−2D+e+m. The exterior has at
most m+2[m≥9] marked incidences. Use b≤5 on inactive lows and
b≤9+(b−9)₊ on highs. Apply [Complete](Complete.md) on any **final**
side with H=33. The tighter original cuts give e₀≤22 so each active
deletion terminates, j=1 in the integration convention.

## Reproducible join

Run `python3 -B Bridge.py`. It checks the source digests and compares
all three generated tables. Add `--write` to update the tables.
The stability input comes from active_contacts at f6c588d3 and the two
gzip tables from integration at 0510b76c2453d2f5c58ff32c674f0f25892ee9f2.
If these directories advance, use `--stability path/to/stability.csv`
and `--joint path/to/integration` for the pinned inputs. For each
six-key record only the certified outer X interval is used. The
minimum-X assignment printed there need not realize a route.

Pre.csv is a lossless projection onto the fields used here from the
12,172 detailed records on the 3,978 predecessor-compatible states of
99c1335919996baa3dd5d9b40fdd51cc6259b2f1. Its pairs column records
active slack and the corresponding inactive-defect bit mask. To check
it, set new to the absolute path of this transition directory. Run in
order67_unified_interval/integration of that baseline checkout, with
the baseline prerequisites of the interval README.

```sh
d=$(mktemp -d)
python3 -B scan.py --contacts --output "$d/all.jsonl"
python3 -B join.py "$d/all.jsonl" "$d/frontier.csv" "$d/final.jsonl"
python3 -B "$new/Scope.py" "$d/final.jsonl" "$d/pre.jsonl"
python3 -B "$new/Extract.py" "$d/pre.jsonl"
```

Scope.py reproduces the baseline README screen, saving its detailed
positive records. Extract.py checks the CSV byte for byte after
newline normalization.

## Reading the tables

* [Original.csv](Original.csv) gives the first exclusion of each of
  the 514 original triples. IDs start at zero in Open33.csv order.
  Of 181 passing the original cuts, two more fail this join. These
  are (34,20,20) and (34,20,21). No promotion is possible at a=34.
  Complete forces e=18 and m=0, so one internal edge changes. The
  triangle containing it needs another changed edge. A crossing in
  an original triangle needs a second crossing, forcing m₀≥2 and
  D₀≥22. The remaining 179 have X₀≥41.
* [States.csv](States.csv) classifies all 3,978 baseline states.
  Order24, No14, Restart and support25 remove respectively 330,
  486, 416 and 520. The record intersection removes 1,443 more.
  Of the remaining states, 522 have no joint transition, leaving
  261 on the minimum-positive side. These are counts conditional
  on a 33-high predecessor and the choice of signing.
* [Routes.csv](Routes.csv) refines the 261 states to 788 records
  keyed by H,a,E,D,e,m. Bit i of parent_bits identifies a possible
  original ID. Other lists and extrema are separate projections.
  They cannot in general be combined arbitrarily. The last four
  columns track original crossings, internal and crossing positive
  edits and shortfall before completion.

| H | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| States | 6 | 46 | 46 | 51 | 39 | 25 | 19 | 17 | 12 |
| Minimum X | 87 | 83 | 82 | 80 | 80 | 79 | 79 | 79 | 79 |

In particular some completed successor has **X≥79** and at most
eight promotions. This does not put that bound on the original X₀.
