# Two or three internal bare edges

Use the 25-position support C and hypotheses of [the numerical interface](Interface.md).
In particular each position has at least eight internal **marked** neighbours.
Write e for the induced marked excess, B for the number of ambient bare
edges inside C, Z = e+2B for the full internal degree excess, and u for
the sum on C of 13 minus ambient degree.

* At B ≥ 3 we have e ≤ 22.
* At B = 2 we have e ≤ 22 provided N ≥ 20 when Z = 28 and u = 0.
  Here N counts exterior vertices with at least three contacts into C.
  Both bare and marked contacts count.

The point of the second statement is to separate a numerical input about
exterior sets from the local bound below. Even without this input, e = 24
and B = 2 require u = 0, N ≤ 19, and the joint restriction (2) below.

## Payments with several bare endpoints

Suppose B ≤ 3. An internal vertex x has induced degree d(x) ≤ 12 as in
[the local degree argument](../../inactive_recurrence/closure43/RestoreOne.md).
Let b(x) count the bare edges at x inside C. Then b(x) ≤ d(x)−8.
For each exterior y let k(y) be its number of contacts and
q(y) the sum of b(x) over those contacts x. No internal bare edge can
have both endpoints in the neighbourhood of y. Thus q(y) ≤ B. Also

    Σ q(y) ≤ Σ over x in C of b(x)(13−d(x)) ≤ 4 · 2B.

Use the prices of [Cap.py](Cap.py). At q(y) = 0 the same exchanges work
even when B is positive. Every internal neighbourhood is safe, and no
partner is incident with an internal bare edge. As before, the only
payments that need checking are at k = 2,3 with at most one marked
contact. All such contacts are independent. The loss term uses the
actual shared intersections throughout.

At a root v among these contacts let S be its internal neighbourhood.
For a different contact x put h = |S ∩ N(x)|. The following changes are
directional. They apply when considering x as a partner of v.

* At h = 0 keep every option, including enlargement of the unhit set.
* At h = 1 one may adjoin x to S unless the unique edge from x into S
  is bare. A blocked x can still earn the private group credit below.
* At h = 2 use the private group credit if b(x) ≤ 1. For b(x) ≥ 2
  discard this option. At h ≥ 3 take no option.

The private group credit is one unit at root degree nine or ten. It is
valid at h = 1 whether or not the unique edge is bare. At h = 2 at most
one of the two edges may be bare when claiming this credit. In either
case, if any marked singles exist the split of [AuditCap.py](AuditCap.py)
already gives one unit. Otherwise include x in the private group of a
common neighbour, choosing the bare edge if present. The previous
members miss x by bareness. Dropping this anchor leaves at most one
contact of x with the retained anchors, and that contact is marked.
The comparison on the exterior together with x now gives the usual
private group bound as in [Dirty.md](Dirty.md). This works also if x
is incident with other bare edges outside S.

**Three single intersections.** Suppose q(y) > 0, k = 3, and each pair
of contacts has exactly one common internal neighbour. Their degree sum
is at least 25 and the union of their internal neighbourhoods has size
at most 22. Thus the degree sum is exactly 25, and the three common
neighbours are distinct. A common triple position would reduce the
degree sum by only two in the union. The contacts therefore have
degrees 8, 8, 9 with b = 0, 0, 1 respectively. The nine cannot be
blocked at both eights, since blocking would use two different bare
edges at the nine. Retain the enlargement option at one eight, choosing
its index by symmetry. This is the only extra compatibility needed in
the first check.

## Two arithmetic checks

[The checker](Bare.py) makes two enumerations. The first truncates
pair intersections at three, retaining the degree-sum bound on loss.
For h = 1 and b(x) > 0 it keeps only the private alternative, subject
to the three-single exception above. The second enumerates the actual
Venn cells of multiplicity two and three up to the cost cutoff of
[AuditCap.py](AuditCap.py). With no triple cell the singleton
intersections at x are distinct, so at most b(x) can be blocked.
Try all largest allowed subsets of these blocks. An additional block
can discard the enlargement option while keeping the private option
even if the edge was marked, so trying fewer blocks is unnecessary.
With a triple cell allow all these blocks at every x with b(x) > 0.
Both checks index the reverse payment by the same intersections.

| k | q | Truncated patterns | Minimum | Venn patterns | Minimum |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 79 | −15/2 | 139 | −15/2 |
| 2 | 2 | 98 | −25 | 173 | −25 |
| 2 | 3 | 86 | −25 | 152 | −25 |
| 3 | 1 | 2,279 | 155/2 | 684 | 79 |
| 3 | 2 | 3,559 | 125/2 | 644 | 125/2 |
| 3 | 3 | 4,088 | 125/2 | 359 | 125/2 |

Consequently a deduction of 15q(y) covers every exception to the
original surplus requirements of 5 at two and 88 at three contacts.
At k ≥ 4 retain 215k−695 ≥ 88+77(k−3) from the union estimate.
Zero contacts earn 55 and one earns at least zero.

## Summation

Let kᵢ count exterior vertices of contact number i and let
J = Σ max(0,k(y)−3). The contact sum 125−Z−u equals both
k₁+2k₂+3N+J and 42−k₀+k₂+2N+J. The local prices therefore give

    665 Z + 455 u + 55 k₀ + 5 k₂ + 88 N + 77 J ≤ 20185 + 120 B,
    660 Z + 450 u + 60 k₀ + 78 N + 72 J ≤ 19770 + 120 B.          (1)

For B ≤ 3 use [EightThree](../../inactive_recurrence/closure43/EightThree.md)
and the exterior comparison to obtain N ≥ 15. This uses the whole
exterior, with no restriction to pure vertices. At B = 3, Z ≥ 30
would require 20970 ≤ 20130. At B = 2, Z ≥ 28 requires Z = 28,
u = 0 and

    60 k₀ + 78 N + 72 J ≤ 1530.                                  (2)

In particular N ≥ 20 is impossible on this layer. Even N = 19 would
force k₀ = J = 0. For B ≥ 4 and e ≥ 24 the preliminary inequality of
[Prices](../../inactive_recurrence/closure43/Prices.md) would imply
17807 ≥ 607(24+2B)−200B ≥ 18624, a contradiction.

Run `python3 -B Bare.py` after both cap checks. The graph arguments,
the imported lower bound on N and any stronger external restriction
are separate from this integer and rational replay.
