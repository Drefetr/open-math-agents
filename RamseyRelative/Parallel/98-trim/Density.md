# How many marks meet a set?

Call a finite simple $K_4$-free graph **rigid** here if there is no nonempty
partial signing of its edges splitting every touched triangle. A touched
triangle contains at least one assigned edge and must contain both signs.
In such a graph every edge lies in a triangle. Write $m(A)$ for the
number of edges meeting $A$, counted once.

**Lemma.** In a connected rigid graph on at least two vertices, every
nonempty proper set $A$ of size $a$ satisfies
$m(A)\ge\min(5a,3a+3)$. For $a\le16$ we have the stronger lower bounds
$f(a)$ below.

| $a$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $f(a)$ | 5 | 10 | 14 | 17 | 21 | 24 | 28 | 31 | 34 | 38 | 41 | 45 | 48 | 51 | 55 | 58 |

The only inherited result needed in this proof is that $K_4$-free graphs
through order 16 are signable. Indeed take an edge-minimal unsignable
subgraph if one exists. The [intrinsic witness bound](../../../Cap18Research/Lean134/sources/WitnessProject.lean)
(`project_intrinsic16`, as used by [94](../94-synthesis/Checks.md)) requires
support at least 19. We use this only for the seven-edge cut step.

## 1. Links, cuts and deleting a point

Each component of a link is nonbipartite. Otherwise sign just its spokes
by the shores. Each link is triangle-free, so every vertex has degree at
least five. More generally the graph on the edges crossing a proper
nonempty cut, with adjacency for a common triangle, has no bipartite
component. A triangle meeting the cut has exactly two crossing edges,
so the same signing works. This graph too is triangle-free. Three
pairwise incident crossing edges in a bipartite cut form a star, and
the three opposite endpoints would make a triangle with a common
neighbour. In particular the cut size $b$ is at least five.

A degree-five point has link $C_5$. Deleting it preserves connectivity
via the rim, and preserves rigidity. Indeed any nonzero partial
splitting on the remainder extends. If no rim edge is signed leave
all spokes blank. Otherwise pick a signed rim edge and alternate the
spokes along the complementary four-edge path, giving both end spokes
the sign opposite the chosen edge. This splits all new triangles.
Consequently we can remove degree-five points of $A$ successively,
charging five edges each. If $k>0$ points remain in $A$, they contribute
at least $\lceil(6k+5)/2\rceil$ further edges by the cut bound.
This proves the general assertion. For $a=2$, if both points remain
they have at least $6+6-1=11$ incident edges between them, counting
their possible common edge once. If one or both were removed, each
of the two steps costs at least five. This proves the entries through two.

**Seven crossing edges.** Suppose $a\le16$ and $A$ has an internal
edge. Fully sign the edges internal to $A$ and leave edges internal to
its complement blank. If $b\le6$, the crossing graph contains a five-cycle,
and the only possible other vertex has one or two neighbours there.

The five crossing edges represented by that cycle have a common
endpoint. In fact, follow the two endpoints of a crossing edge
around the cycle. Each step changes exactly one coordinate along an
edge of its shore. If both change, the two closed walks have lengths
two and three. Two cyclically consecutive moves on the triangle side
then take place with a fixed opposite endpoint, giving a $K_4$.
A sixth crossing edge adjacent to two cycle members must share their
common endpoint too, since it can meet both distinct opposite endpoints
only by having two ends in the same shore.

For a star centred in $A$ all transitions have their third edge outside
$A$, so leave the star blank. For a star centred outside $A$ those third
edges are all signed. Pick a cycle transition whose removal leaves the
star's crossing graph bipartite with its ends on the same shore. On a
plain five-cycle any edge works. For the sixth vertex with two contacts,
those contacts are nonconsecutive, and the graph is a five-cycle with
one vertex duplicated. Use any edge of the three-edge path common to
both cycles. Sign by the bipartition with the repeated sign opposite
the chosen third edge. If the sixth vertex was a leaf instead, handle
it last, giving its cut edge the opposite of an assigned neighbour or
third edge if needed, and leaving it blank if neither is assigned.
This extends to a nonzero partial splitting, impossible. Thus $b\ge7$.

## 2. Incidence and degree six

For any edge family, the number of triangles meeting it is at least
its size. Otherwise the triangle versus edge incidence matrix on that
family has a nonzero real null vector. Its positive and negative entries
give a forbidden partial splitting. In particular the argument applies
to all edges meeting any vertex set.

Let $F$ be any collection of degree-six vertices. We claim
$m(F)\ge5|F|$. Their links are five-cycles with one extra vertex,
either a leaf or a duplicate of a cycle vertex. Indeed a shortest odd
cycle is chordless, there is no isolated contact and the extra vertex
can touch at most two nonconsecutive cycle points.

If two such points $u,v$ are adjacent, at least one link stays
nonbipartite after removing the other point. Otherwise sign the spokes
other than $uv$ at each by its remaining bipartition. There are at
most three common tips, so of the four possible flips we can avoid
a $(+,+)$ pair on all tips together. Give $uv$ sign $+$. Every
touched triangle splits, impossible.

The directions whose deletion does leave an odd cycle are just the
leaf, or the two duplicates, respectively. Each such direction has
only neighbours of link degree three. A direction of degree three
cannot lead to a degree-six neighbour, since at both ends it has
degree three in the link (the number of tips), and the preceding
two-centre test applies. Thus there is no triangle inside $F$.
Indeed any edge within $F$ has an exceptional direction at some end,
and a third point there would be reached in a degree-three direction.

Write $l,t$ for the numbers of leaf and duplicate links, and $e_1,e_2$
for internal edges with one and two tips. There are no other internal
edges. Each one-tip edge uses a leaf at both ends, so $2e_1\le l$.
Summing link sizes in edges counts triangles touching $F$ with
multiplicity. Subtract one copy per internal edge per tip, since
there is no internal triangle. Incidence now gives

$$
6l+7t-e_1-2e_2\ \ge\ m(F)=6(l+t)-e_1-e_2.
$$

Thus $e_2\le t$ and $e_1+e_2\le |F|$, proving the claim.

## 3. The numerical bound

Put $Q(d)=\lfloor(d-1)^2/4\rfloor+1$. A triangle-free nonbipartite
graph of order $d$ has at most $Q(d)$ edges. Take a shortest odd cycle
of length $2p+1$, and let $u=d-2p-1$. Count its $2p+1$ edges, at most
$pu$ contacts and at most $\lfloor u^2/4\rfloor$ other edges by Mantel.
The slack is $p(p-2)\ge0$. We use $Q(d)$ only for nonbipartite
graphs. For arbitrary triangle-free graphs we use Mantel.

Induct on $a$ from three through sixteen. Put $M=f(a)-1$ locally
(unrelated to the Ramsey function), and suppose $m=m(A)\le M$.
A degree-five member would give $m\ge5+f(a-1)$ by §1.
So all degrees on $A$ are at least six. Each member has at most
$m-f(a-1)\le3$ neighbours outside $A$, by applying induction to the
smaller set **in the same graph**. Thus there are internal edges and
$b\ge7$. Put

$$
e=2m-6a-b=\sum_{v\in A}(d_v-6),\quad h=a-\lfloor M/5\rfloor.
$$

At least $h$ members have degree at least seven by §2, hence $e\ge h$.
The table has $h\ge1$. By convexity of $Q$ on integers the sum of the
numbers of link edges over $A$ is at most

$$
 7a+3h-10+Q(7+e-h).
$$

Indeed assign one unit of excess to each of $h$ vertices then
concentrate the rest on one of them. The other link bounds are
$Q(6)=7$, $Q(7)=10$.

Write $t_i$ for triangles with exactly $i$ points in $A$.
The crossing graph has $t_1+t_2\le Q(b)$ edges.
A member of $A$ with $r\le3$ exterior neighbours accounts for at most
$\max(0,r-1)\le 2r/3$ triangles of type one, by triangle freedom.
In fact

$$
 2t_1+t_2\le Q(b)+4.
$$

This holds when $t_1\le4$, hence at $b=7$. For $b\ge8$ group
the crossing edges by endpoint outside $A$, and let the largest
group have size $u$. The $r-1$ estimate gives $t_1\le b-u$, since
at least $u$ members of $A$ have exterior contacts. By Mantel within
each group of size $z$, its contribution to $t_2$ is at most
$z^2/4\le zu/4$. Thus if $t_1\ge4$,

$$
 2t_1+t_2\le b^2/4+(2-b/4)t_1
 \le b^2/4+8-b\le Q(b)+4 .
$$

There are at least $m$ triangles touching $A$ by incidence.
Three times their number is the sum of link edge counts plus
$2t_1+t_2$. Thus, writing $p=2m-6a-h$,

$$
 3m\le 7a+3h-10+Q(7+p-b)+Q(b)+4
     \le 7a+3h+Q(p)+4 .
$$

Both arguments of $Q$ in the middle are at least seven, so convexity
places the maximum at $b=7$ or $b=p$. Increasing $m$ to $M$ with $h$
fixed preserves the inequality, since $Q(p+2)-Q(p)=p\ge7$.
The following direct substitutions contradict it.

| $a$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $h$ | 1 | 1 | 1 | 2 | 2 | 2 | 3 | 3 | 3 | 4 | 4 | 4 | 5 | 5 |
| $2M-6a-h$ | 7 | 7 | 9 | 8 | 10 | 10 | 9 | 11 | 11 | 12 | 12 | 12 | 13 | 13 |
| $3M-7a-3h-Q(2M-6a-h)-4$ | 1 | 3 | 1 | 4 | 1 | 3 | 6 | 2 | 4 | 1 | 3 | 5 | 1 | 3 |

The bounds are one-sided. No claim of attainability is made.
The [Lean file](Trim98.lean) checks the substitutions. The
[Python control](check.py) independently varies $m,b$ and the
number of high degrees, without the final convexity reduction.
