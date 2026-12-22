# Restoring eight exterior labels with four internal bare edges

**Claim.** Let $G$ be a $K_4$-free order-67 host with no safe fourteen.
Suppose the 25-set $A$ has minimum internal **marked** degree at least
eight and at most four internal bare edges. Every safe eight-set $S$
outside $A$ has at least **17** contacts with $A$, counting all edges.
In particular no such eight consists entirely of vertices with at most
two contacts each.

## Reduction

Call the members of $S$ labels. Suppose there are at most sixteen contacts.
Let $z$ positions of $A$ be missed, and $P$ see exactly one label. Then
$z\ge9$ and $P\ge2(25-z)-16$. These $P$ private positions are grouped by
label. Within each group move a maximum independent set of positions
whose label contact is marked into the missed set. Call the resulting
base $F$ of order $n=z+m$, with $m$ moves and $b$ internal bare edges.
No bare edge or triangle straddles $F$ and $S$, so $F$ has no safe six.

The table bounds the total size of at most eight independent private
groups outside $F$, with no bare edge between groups or to $F$.
A dash means that no such base exists. Columns 0 and 1 come from
[RestoreOne](../../../../inactive_recurrence/closure43/RestoreOne.md).
The replay below checks the other columns.

| $n$ | $b=0$ | $b=1$ | $b=2$ | $b=3$ | $b=4$ |
|---:|---:|---:|---:|---:|---:|
| 9 | 10 | 11 | 13 | 14 | 15 |
| 10 | – | 8 | – | 12 | 13 |
| ≥11 | – | – | – | – | – |

Thus $m\le1$. Every private bare contact is isolated within its group.
If $m=1$, all remaining private marked contacts share the moved
position's label and are adjacent to that position by maximality.
They form an independent set by $K_4$-freeness. If $m=0$ all private
contacts are bare. Discard at most $4-b$ remaining members, one per
internal bare edge outside $F$ that affects the groups. At least
$P-m-(4-b)$ members remain. This is at least $12+b$ for $n=9$ and
$10+b$ for $n=10$, contradicting the table.

## Exact tests

[Restore.cpp](Restore.cpp) fixes the bare graph on its nonisolated
vertices. The possible shapes, ignoring isolates, are as follows.

| Shape indices | Shapes in order |
|---|---|
| 0–3 | $K_{1,3}$, $P_4$, $P_3+K_2$, $3K_2$ |
| 4–7 | $C_4$, $P_5$, $K_{1,4}$, a claw with one edge subdivided |
| 8–12 | $P_4+K_2$, $K_{1,3}+K_2$, $2P_3$, $P_3+2K_2$, $4K_2$ |
| 13–14 | $P_3$, $2K_2$ |

These exhaust triangle-free graphs with two to four edges by component
sizes. Add arbitrary further edges on those endpoints subject to no
$K_4$ or triangle on a bare edge. Extend by reversing maximum-degree
deletion among the remaining vertices. Each new neighbourhood must be
safe, and each old safe five must meet it in an edge. Duplicate rejection
requires an explicit isomorphism preserving the bare pairs. At $b=4$
there are 115,439 bases on nine vertices and 1,224 on ten. No base
reaches eleven.

Represent a group member $x$ by its safe neighbourhood $M_x$ in $F$.
Say it misses a set if the intersection with $M_x$ is independent.
Dropping the label of any $t\ge2$ members of one group shows that they
cannot all miss a safe $(7-t)$-set. The replay excludes groups of four.
For $t\ge4$ members drawn from two groups, any commonly missed safe
$(8-t)$-set must meet $M_x\cap M_y$ for some cross edge $xy$.
Otherwise remove the two labels and restore the members and that set,
giving a safe fourteen. Only independent intersections are eligible for
a cross edge, by $K_4$-freeness.

**Forced edges.** Take two members of each of two groups. If a commonly
missed safe four meets the eligible intersection of just one cross pair,
its edge is forced. A triangle of forced edges cannot have a common
neighbour in $F$ or a common forced neighbour among the members.
For every member $x$ with $r$ forced neighbours in $q$ distinct groups,
require
$$
|M_x|+r-q\le5.
$$
Indeed $M_x$ and those neighbours form a subset of a neighbourhood.
Adjoin all labels except those $q$ to obtain a safe set. At a base
vertex use the same test with its base neighbourhood and all its known
group neighbours.

Apply the internal degree bounds and total mask budget of RestoreOne.
Degrees are at most twelve. At degree twelve the sum of the neighbours'
excesses above eight is at most four. Each base vertex $v$ needs at least
$8+b_v$ neighbours, where $b_v$ counts its incident bare pairs in $F$.
Use its partial degree or this lower bound, whichever is larger, to
charge its excess. For the minimum degree test allow each unused
position at most one hit on a vertex and at most one hit on the two
ends of a bare pair combined, since a bare pair is in no triangle. If only pairs remain to be selected, a
vertex absent from all remaining masks cannot gain those hits.

To exceed a finite cap $L$, choose a subsystem contributing exactly
$L+1-8$ members beyond the first in each nonempty group. Singles are
unneeded. Try all mixtures of triples and pairs, allowing repetitions,
in nondecreasing total mask size within each size class. If $k$ pairs
remain and the next pair costs $a$, retaining any later candidate of
cost $c$ requires $(k-1)a+c$ to fit the remaining budget. This uses
$a$ as the lower bound on intervening costs. The triple phase uses the
cheapest available pair as a lower bound on all pairs.

## Replay

Run with assertions enabled. Compare all lines with [Restore.txt](Restore.txt).

```sh
g++ -O3 -std=c++17 Restore.cpp -o /tmp/restore4
/tmp/restore4 | diff -u Restore.txt -
```

Optional arguments select an inclusive range of shape indices. The visit
counts run from the requested contribution down to zero. The last field
counts complete candidates submitted to the forced-edge test. The only
ones reaching it are 3,401 candidates with $n=9$ and a bare matching of
size four. Each fails the test.
