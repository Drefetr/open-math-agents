# The three exterior selections at 33 original highs

Combine Upper33, Upper40 and Collapse here with
[the three selections](../../../order67_lower33/Order67Lower32/Order67Lower32.md)
and [the active receipt estimates](../../../order67_lower33/Boundary.md).
All estimates concern the same high-completed host. Use a for active order,
e for induced marked excess, D for the total active bare deficit and q=D−e.
The original high count, the active population, e and D are unchanged by
this completion. The contact system includes both clipping bounds from
Upper40, the summed high-root comparison at the stated excess cap, and
the old weighted deletion score. It also includes the following bounds.

* At each vertex let g count marked edges across the active boundary.
  There are at most q such edges in total. Consequently g ≤ q at each
  vertex, and g+13−d ≤ q at each active vertex. Every crossing forms a
  triangle with a second crossing at one of its endpoints. Thus summing
  g over vertices with g≥2 gives at least the crossing count.
* As in Boundary.md use the actual ordered pairs at distance two in marked
  links as units. A donor y supplies at most 12−b_y−p_xy to x on a marked
  edge xy with p_xy common neighbours. At an active recipient any witnessing
  link has at least ten edges by the eight- and nine-link bounds and
  minimum degree two at higher orders. Thus the sum of p_xy on internal
  marked spokes is at least 20 and on all spokes at least 20+g. These
  are group inequalities. Neither uses that every witness spans A.

## Why the optimal sequence can stop after one step

For e≤32, a nonempty child has excess at least 14 and each continuing
deletion costs at least eight excess. Thus at most three deletions are
possible. The shifted costs are at least 534 apiece and the terminal
losses at depths 1,2,3 are 12,63,56. The checker verifies these against
the inherited comparison floors. Every row used for the exterior
comparison has deletion loss L≤736 in the Upper32 recurrence. Since
both longer alternatives exceed 736, there exists a terminating vertex
with 546+102y−58p ≤ L, for bare degree 5−y and induced marked degree
8+p. This argument does not require every vertex to terminate.

At q≤7 take the exterior triple from Upper32, Section 3. There are
34−a ≤ 10 inactive lows. Their marked graph has a proper four-colouring
by the earlier finite check, hence the starting surplus is zero even
at a=24. With at most seven crossing edges, the crossing surcharge is
at most one extra copy across the two comparisons and is zero through
four. Each of the three selections uses its own pair of comparisons.
For j_v the exterior marked degree, M the exterior marked edge count
and M_HH the high-high marked count the resulting row is
$$
87W-58M+14M_{HH}+174[q\ge5]+3L+
\sum_{v\text{ high}} (116Q(j_v)-\Phi(b_v,j_v))\ge87\cdot1336 .
$$
Q=(0,0,0,0,2,2,3,5) and Φ is the sum of the three θ penalties after
splitting j+Q(j) as evenly as possible among three copies of b, exactly
as in Upper32.py. The threshold proof just given supplies the only
needed information about the terminating choice. The high-root row
may use other choices and colourings.

## Integer replay

Run Upper33.py, Upper40.py, Collapse.py, then Triple.py with assertions
enabled. Profiles33.csv bounds the required ranges at 26 through 32.
At 26 and 28 use the exterior selection only through q=7.
For q≥8 take the old weighted deletion score as objective,
retaining all contact and high-root constraints. The two larger-debt
prices therefore require no extension argument through eight crossings.
The integer verifier includes all rounding allowances at scale 10⁸.

| e | a | q | Corrected upper numerator | Earlier open rows removed |
|---|---|---|---:|---:|
| 32 | 28–34 | 0–2 | −6,390,574,553 | 14 |
| 30 | 25–34 | 0–6 | −132,724,990,345 | 47 |
| 28 | 24–34 | 0–7 | −5,280,652,767 | 81 |
| 28 | 24–34 | 8–9 | −62,607,193,120 | 6 |
| 26 | 24–34 | 0–7 | −8,903,481,362 | 88 |
| 26 | 24–34 | 8–12 | −366,994,000,369 | 33 |

This proves e≤24 in the original noncolourable 33-high case.

## Smaller excess and debt

Residual.py uses the same method across all smaller excesses. Every price
uses e≤22 or e≤24 in the high-root row. It uses the triple for 0≤q≤7 and
the weighted comparison alone for q≥8, retaining the contact rows in
both cases. The latter calculations use respectively q≤18 and q≤15.
Exactly one cut column has mass one, determined by a,e,D. Keep its signed
residual and add the largest nonnegative error in every other family
multiplied by its mass limit. Thus a negative corrected numerator for a
single cut suffices even when the full collection has no negative bound.
Residual.csv records the best of the applicable prices on each cut.

Intersect with the previous tables. At e=24 all 88 cuts in the range
8≤q≤15 have negative numerator, the largest being −47,550,809,240.
At e=22 every previously open cut with q≥10 is excluded. Together with
SmallSelection.md and the previous larger-excess exclusions this gives
**D≤31** at 33 original highs. Hence at least a−31 active vertices
have bare degree five when a≥32. Run Residual.py before Frontier.py.
