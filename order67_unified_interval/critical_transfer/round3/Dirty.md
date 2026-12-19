# A single internal bare edge

Under the assumptions of [the numerical interface](Interface.md), let C be
the 25 positions, e the excess of the internal marked degree sum over 200,
B the number of internal bare edges and Z = e+2B. Let u be the sum over C
of 13 minus ambient degree.

**At e = 26 we must have B = 0 and u ≤ 2.** In particular an embedded
113-edge witness fills the entire induced graph on its support. The same
conclusion about B and u applies to the 25-position union at e = 26,
even if its individual witnesses have fewer edges. We also obtain
Z ≤ 26 whenever B ≤ 1. We do not infer this last bound at B ≥ 2.

## Changing the payments at one endpoint

Assume B = 1. Use the score, private group split and local prices
of [the cap check](Cap.py). An exterior vertex y is affected if it
sees an endpoint x of the unique internal bare edge. It cannot see
both endpoints, since this would give a triangle on that bare edge.
Each endpoint has internal degree at least nine by the minimum of eight
**marked** neighbours. Hence at most eight exterior vertices are affected.

Only the independent pairs and triples need attention. At an incidence
from y to v write S for the internal neighbours of v, and h for the number
of those positions seen by a partner. A partner with h = 0 retains all
its options. The test with h = 1 allowing enlargement of S remains valid
unless the partner is x, since the edge to its unique common neighbour
could then be bare. In this one direction replace the h = 1 options by
the h = 2 options. The opposite direction keeps its ordinary options.
This change concerns payments only. The loss uses the real shared value
of h in both directions.

Indeed at h = 2, or at h = 1 in the exceptional direction, a partner
still earns the single unit of private group credit at d = 9 or 10.
With any marked singles the original split alone gives this credit.
Otherwise, put the partner into the private group of one of its common
neighbours, choosing the endpoint of the bare edge if necessary. This
group is independent since its previous members have bare edges to
that anchor. Its size is at most 14−d ≤ 5 by dropping the anchor.
After that anchor is dropped, the added partner sees at most one retained
anchor and any such edge is marked. The original unhit positions miss all
anchors. Other included private groups miss every retained anchor as well.
Thus the comparison on the exterior together with this partner still
gives the private group independence inequalities.

## Exact bounds

[Dirty.py](Dirty.py) checks the changed charges by both truncated pair
intersections and exact Venn cells. Unaffected vertices and all cases
with at least two marked contacts use the original bounds. The following
minima are over the affected independent cases with any additional
marked-single loss ignored.

| Contacts | Truncated patterns | Venn patterns | Minimum surplus | Original requirement |
|---:|---:|---:|---:|---:|
| 2 | 79 | 166 | −15/2 | 5 |
| 3 | 2,279 | 915 | 67 | 88 |

Thus deducting 21 at each affected exterior vertex covers both changes.
By [restoration of seven](Seven.md) at least 20 exterior vertices have
three or more contacts. Their total required surplus, even after all
deductions and ignoring the positive original pair charges, is at least

    20 · 88 − 8 · 21 = 1592 > 1565 = 25 · 715 + 42 · 55 − 28 · 665.

This excludes Z ≥ 28 for B = 1. The same argument without deductions
works for B = 0. For B ≥ 2 and e ≥ 26 the preliminary bound from
[Prices](../../inactive_recurrence/closure43/Prices.md) would require

    17807 ≥ 607(e+2B) − 200B ≥ 607 · 30 − 400 = 17810.

Finally B = 0 and e = 26 require 455u ≤ 25 · 715 + 42 · 55 − 26 · 665
− 20 · 88 = 1135, giving u ≤ 2.

Run `python3 -B Dirty.py` in this directory after the two cap checks
and the separate seven-position replay. The deduction depends on the
same imported graph inputs. This extra check is outside Lean.
