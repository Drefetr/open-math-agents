# The deficient centre closes separately

Use the [common hypotheses](README.md) for B = 4 and induced e = 20.
If u = 1, integrality gives one active v₀ of ambient degree twelve.
All others have ambient degree thirteen. The total across the cut is 96.
The three input possibilities occur at each of E = 16, 18, 20.

| D | Marked cut c | Mixed marked degrees | Lower charge | Available |
|---:|---:|---|---:|---:|
| 21 | 0 | none | 33 | ≤28 |
| 26 | 5 | 5 | 1,422 | 1,248 |
| 27 | 6 | 6 | 1,494 | 1,248 |

The first row uses the pure score below. The other two use the scaled
mixed score. No bound on the number of highs with three contacts is needed.

## Placement and the pure case

[Shapes.py](Shapes.py) generates every image of nine triangle-free
four-edge shapes on their nonisolated support. It compares their disjoint
union with direct enumeration of all four-edge subsets on four through
eight labelled positions with no isolated vertex and no triangle.
The [31 orbits](Shapes.csv) include the outside position in every shape.
The orbit sizes sum to 25 for each shape. A wedge counts two bare spokes
through one anchor. No wedge can doubly block an exchange at intersection
one or two by [Pure, part 2](Pure.md). This argument also applies when
v₀ is the common anchor, a spoke endpoint or outside the wedge. The
orbits classify positions in the bare graph only. All other incidences
are allowed to vary without any symmetry assumption on the host.

If v₀ has b internal bare spokes its internal degree d belongs to
[8+b,12]. In the notation of [Pure, parts 1–3](Pure.md), v₀ has only
T−1 exterior contacts. Use T = 13−d for the payment denominator and
as an upper bound on the cost of adding a partner. The entire payment
at v₀ is at most (T−1)rᵥ₀/T. In particular at d = 12 it pays nothing.
The lost incidence lowers the budget by exactly 2d−p(d), with respective
minima 15, 16, 18, 41/2 and 31 at b = 0, 1, 2, 3, 4. This is a degree
correction to the score identity. It does not invoke the saturated Hall
inequality at v₀.

Thus the charge is at most 43−15 = 28. The exterior lower bounds give
at least (11/4)(96−2·42) = 33. This excludes D = 21.

## One mixed high

Use the [mixed score and odd-cycle argument](Mixed.md) without its
N ≥ 15 step. At v₀ the price is at most 60, and 60d−price ≥ 450,
including at b = 0. This removes at least 450 from 1,698 at every
placement. The incidence payments still fit since there are at most
13−d exterior contacts. The mixed high y has all its j = c marked
contacts in A. By reduction its triangle-free marked link contains an
odd cycle. At least five distinct active roots earn the additional
loss 60 each, even if v₀ is among them. This uses the signing obstruction
at y. Membership of y in an individual critical witness is unnecessary.

If y has k total contacts, the other 41 highs use 96−k slots, and
together contribute at least 78(14−k). Hence the total is at least

    78(14−k) + 300 + max(102j−90, 210k−690).

At j = 5, k = 5 gives 1,422. For k ≥ 6 the second term inside the
maximum gives at least 1,494 in total and the bound increases by 132
per slot. At j = 6 only k ≥ 6 applies. Both exceed 1,248.

Run `bash replay.sh deficient` for the finite local tests. [Cuts.csv](Cuts.csv)
uses Deficient.md for all nine rows, removing 384 histogram/X pairs.
