# Exact incidences toward inactive lows

Assume the noncolourable original 33-high hypotheses and the inputs of
[Order24](Order24.md). For $25\le a\le34$, $e\le20$ and $q=D-e\ge8$,
[Incidence25.csv](Incidence25.csv) excludes 45 of 101 remaining entries
from [Open33.csv](../Open33.csv). This is an independent test, so
intersect it with the other exclusions when counting survivors.
No signing is needed.

At $e\le20$ every critical witness spans $A$ by
[SmallSelection](../SmallSelection.md). Use the basic weighted deletion
rows in [Triple](../upper/Triple.md), as well as the improved pure-thirteen
raw demand including low contacts and the bonus row of Order24.
Indeed $2(D-a)\le12<14\le e$ throughout the tested rows, so an
active vertex with $2b+a_v\ge17$ exists. The bonus estimate only needs
this fact and colourability after any one active deletion.

## Splitting marked incidences

Write $I$ for the inactive lows, $r,a_v$ for bare and marked neighbours
in $A$, and $l=b-t-r$ for bare neighbours in $I$. Split each vertex
column by its exact number $s$ of marked neighbours in $I$.
Then $0\le s\le\min(h-a_v,9-l-[v\in I])$. Match the sum of $s$
within each original group to the actual marked edges directed from
that group into $I$. These are the new equalities toI. The exact number
of marked high neighbours is now $h-a_v-s$, giving the correction
$-2(13-d)s$ in the summed high-root row. See [Upper40](../upper/Upper40.md).

Use the two contact directions from
[Order67Small29](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/prior/order67_lower/Order67Small29.md).
For $I$ to $A$, the upper allowance for a middle vertex is
$2r(l+s)+a_v s$. The last term counts all paths marked on both
steps, but every marked edge from an inactive root to an active endpoint
closes at least one such path to an adjacent endpoint. These paths are
distinct and cannot contribute to the sum over nonadjacent pairs.
Therefore we may subtract $a_v$ at each inactive root. With $g$ the
basic root deficit, the row ia becomes
$$
4a(34-a)\le\sum_v (2r(l+s)+a_v s)+\sum_{v\in I}(4r+3a_v+g).
$$

In the doubled nonisolated-contact inequality from $A$ to $I$, each
closing path saves two. Use the same private supplement as in
Order67Small29. The row ai2 becomes
$$
4a(34-a)\le\sum_v (2(l+[l>0])(r+a_v)+2a_v s)
                    +\sum_{v\in A}(4l+2s+g[d<13]).
$$
These use independent contact estimates on the same population. Every
column coefficient is affine in $s$, so the endpoint columns cover every
intermediate value by interpolation. Vertex multiplicity is unchanged.

## Replay

Run `python3 -B Incidence25.py` in this directory. It checks Debt25.json
by integer arithmetic and reconstructs the whole CSV. Each candidate has
one cut of mass one and all other families pay their largest positive
residual times their existing mass bound. At scale $10^8$ the largest
negative corrected numerator is −917,257,508. A nonnegative bound only
means the cut passes this particular price.
