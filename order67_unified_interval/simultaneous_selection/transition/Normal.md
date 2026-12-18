# A signing that keeps every low bare degree

**Original H=33 now requires 26≤a≤32 in the noncolourable branch.**
This is a separate reduction from a full signing followed by diameter
completion. In particular [Omit](Omit.md) excluded a=34 at the origin
and the present argument removes all 24 triples at a=33.

## A local move

Let x be a high with positive marked degree, at most one marked low
neighbour and bipartite link on its marked neighbours. Assign opposite
signs to the spokes on each side of this bipartition, orienting the
component with a low neighbour to give that spoke a minus. Delete the
negative spokes. Every triangle at x contains a positive spoke, which
has now become bare. Any previously marked chord that has lost every
triangle can also be deleted. This last deletion destroys no additional
triangle. A safe set after the move would have been safe before it.

Only high-high edges become bare. All low bare degrees remain fixed.
Every high stays high. No low-low edge changes, since the touched
triangles have at most one low vertex. Every critical witness is on
the lows and persists, and the marked graph only shrinks. Consequently
the move preserves H, R, A, E, e, D and k on A. Width, marked crossings
and X can change. Repeat to termination, then complete among the highs
only. The completion adds no triangle and the terminal marked graph is
unchanged. Use this one host for all the following comparisons.

## Vertex restrictions

A triangle-free nonbipartite graph on h vertices has h≥5 and no
independent set of size h−2, as in [Complete](Complete.md). Completion
of the link in the column enumeration can only decrease its independence
number k (distinct from critical degree). So whenever a high has
positive h with h≤4 or k>h−3, it needs at least two marked low neighbours.

Use the vertex columns of [Layer](Layer.md), where j marked neighbours
belong to A and s to inactive lows. For these highs require s≥2−j.
The coefficients are affine in s. If this lower bound falls strictly
between the old endpoints, the checker adds the exact interpolated
column before using the two new endpoints. In particular at a=33 there
is room for only one inactive neighbour.

Also apply both pure-root bounds of [Omit](Omit.md) to **all** 34 lows
in place of A. The applicable high-domination hypothesis holds by
completion among highs. For the root, the low bare count is b−t, and
for each of its neighbours y use b_y−t_y. These are exactly the
[Families](../../pure_neighbourhoods/Families.md) inequalities with
the original low set. No lower degree bound is imposed on the lows.
The crossing and width bounds used in Layer are applied afresh to
the resulting graph, since it too has 33 highs and the same triple.

## Integer replay

Run `python3 -B Normal.py` after the [Omit](Omit.md) and Bridge checks.
The four simultaneous starter thresholds at a=33 give the following
largest corrected numerators over 24 cuts each at U=1378. The Layer
caps on these cuts are at most 1374.

| Threshold | Upper numerator |
|---:|---:|
| 0 | −94467931892 |
| 2 | −276071044609 |
| 3 | −367393569855 |
| 4 | −459001017160 |

The checker also tests the orders 26–32 with the same construction.
No extra whole triple is excluded by these particular prices there.
The number in [Original3.csv](Original3.csv) is the largest corrected
numerator across the relevant thresholds. Negative suffices for
exclusion. The calculation uses the integer scaling of Layer and all
rounding allowances. No floating point solver is needed.

[Routes3.csv](Routes3.csv) filters the earlier masks to the remaining
original IDs. Its other fields are outer ranges inherited from Bridge.
[States3.csv](States3.csv) marks a state excluded when no parent remains.
The earlier projection at fixed original data can be intersected on the
unchanged triple, without identifying the normalized graph with either
signed successor in Bridge.
