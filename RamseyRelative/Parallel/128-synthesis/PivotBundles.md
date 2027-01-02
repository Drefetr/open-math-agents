# Recovering two sites per pivot with repeated bare contacts

[SampledRows](SampledRows.md) starts with expensive independent
rows. Here the deleted vertices themselves supply the price.
A pivot can have arbitrarily many bare neighbours repeated across
its two rows. We use **one label for that pivot**, irrespective
of the size of this bundle. The new graph uses only bare additions
and can spend a common deletion of up to one point per pivot.

## 1. A local return test

Let $G$ be four-clique-free at safe cap $C$ (safety forbids bare
edges and triangles). Open an independent set $P$, delete also
$Y$ disjoint from it and put $K=G-P-Y$. Use any triangle-free
graph $Q$ with independent labels $P$, remaining vertices $S$
called sites, and $\alpha(Q)=|P|$. There is no requirement that
$Q$ occur in $G$. Write $D_s=N_Q(s)\cap P$.

For each site choose an independent row $I_s$ in $K$, disjoint
from $I_t$ when $st$ is a site edge. Require that every intrinsically
safe selection of $K$ missing $I_s$ can take each $u\in D_s$
back individually in $G$. A local sufficient test for $u$ is to
include in $I_s$ all its surviving originally bare neighbours and
meet every edge of its surviving link that has a tip in $K$.
Indeed the other link edges are now bare and cannot occur.

Install $Q[S]$, each site seeing precisely its row. Every added
edge is bare by the triangle and row conditions. For any safe
output selection write $J$ for its sites and $T$ for its old part.
Then
$$
 |J|\le \left|\bigcup_{s\in J}D_s\right|,
$$
since $J$ together with all unseen labels is independent in $Q$.
All seen pivots can be returned to **this same** $T$ simultaneously,
by independence of $P$. The old part is safe in $K$ and hence in
$G$. Thus the output cap is at most $C$ and the net order gain is
$$
                         |S|-|P|-|Y|.                              \tag{1}
$$
At maximum order and then minimum marks, even equality is impossible
if the opening or deletion touches a mark.

There is a useful relaxation. A site need only guard its pivots
on selections $T$ of size greater than $C-|J|$ missing all rows
of the actual independent set $J$ containing it. Smaller selections
cannot witness an excess. One may even choose the requests anew
on such a $T$ provided their union covers at least $|J|$ distinct
returnable pivots. The installed rows stay fixed.

## 2. A uniform two-shore construction

Here is a sufficient condition involving only the old graph.
Partition $P$ into groups of four. In each group $A$ let $B_u$
be the surviving originally bare neighbours of $u\in A$.
Require within this group:

* The $B_u$ are disjoint and their union $B$ is independent.
* There are two disjoint independent shores $R_0,R_1$ in $K$,
  disjoint from and anticomplete to $B$, each meeting every
  surviving link edge of every $u\in A$ having a tip in $K$.

The shores may depend on the group. For instance take the endpoints
of those live edges, require their **induced** graph bipartite
and anticomplete to and disjoint from $B$, and use its two colours.
No separation, disjointness or consistent colouring is required
between groups. All groups use the same $K$.

Then one recovers $2|P|$ sites. In particular in a maximum-order,
minimum-marked first failure any such common deletion satisfies
$$
                 |Y|\ge |P|+\mathbf 1_{\{P\cup Y
                             \text{ touches a mark}\}}.           \tag{2}
$$

**Proof.** Use disjoint copies of the three-part graph from the
[JointParts checks](joint_parts.py). On $0,\ldots,11$ join differences
$\pm1,\pm5$ modulo 13. Its independent parts are
$$
 L=\{0,2,9,11\},\quad S_0=\{1,3,5,7\},\quad S_1=\{4,6,8,10\}.
$$
There is no triangle by the difference set. For the independence
bound work even on the full circle of 13 points. Five independent
points would have cyclic gaps at least two, summing to 13.
The possible multisets are $(5,2,2,2,2)$, $(4,3,2,2,2)$ and
$(3,3,3,2,2)$. The first has gap five and each other has adjacent
gaps two and three. All give a forbidden distance. Thus the
independence number is four.

Identify $A$ with $L$. For $s\in S_i$ use
$$
                  I_s=R_i\cup\bigcup_{u\in D_s} B_u.
$$
Adjacent sites have opposite colours and disjoint requests since
$Q$ is triangle-free. Their rows are disjoint. Each requested pivot
passes Section 1. This proves (2).

In fact only bundles requested **together** need be anticomplete.
Only bundles requested at opposite ends of a site edge need be
disjoint. For the assertions about bundles here retain their
individual independence and separation from the shores. One may
also give each pivot its own two shores and use only requested
shores in each row, checking independence and disjointness directly.

For an arbitrary independent pool, take any packing of admissible
quartets tested in the remainder of the **whole** pool and deletion.
If every leftover pivot has one independent blocker cover there,
give it a single site on that cover (an isolated label-site edge
in the auxiliary graph). With $q$ quartets the right side of (2)
becomes $4q$ plus the mark indicator. Thus common costs are charged
once even if a deletion is essential to every individual cover.


## 3. A Ramsey screen before selecting pivots

Let $Y$ be fixed, $y=|Y|$. Consider any region $E$ of marked
vertices outside $Y$. For each $u\in E$ form its surviving bare
bundle and two shores as in Section 2, first testing just this
vertex in $G-Y-u$. Assume these individual tests pass. On $E$
put a conflict graph $F$ on **nonadjacent** pairs in $G$ where
the two sets of data cannot be combined by simply taking unions
of like shores and bundles. In detail record intersections of
bundles, edges inside either combined shore or the combined
bundle, intersections of opposite shores, and intersections or
edges between the combined bundle and either shore. Fix all shore
orientations before forming $F$. Write
$$
 b=4\max(0,\lceil y/4\rceil-1),\qquad
 z=\max\{|U|: U\subseteq E\text{ independent in }G,
                          \ \alpha(F[U])\le3\}.
$$
Then with $m=b+z$,
$$
 \alpha(G[E])\le m,\qquad |E|\le m(1+M(m)).
                                                               \tag{3}
$$
If $E$ lies in a neighbourhood, $|E|\le M(m)$ instead.
One may replace $z$ by $3(1+\Delta(F))$ by greedy colouring.

Indeed in any independent subset of $E$ repeatedly take four
vertices independent in $F$, leaving at most $z$. Open just
the extracted groups together. Every live link edge in this
remainder was live at the individual test, and restricting
rows to survivors retains all necessary hits. The pair tests
ensure all union conditions within a group. Hence by (2) at most
$b$ vertices were extracted (including the case of no groups).
Each neighbourhood in $G[E]$ is triangle-free, so its order is
at most $M(m)$, where $M(j)$ denotes the maximum triangle-free
order at independence at most $j$. Greedy colouring now gives
(3). If $G[E]$ itself is triangle-free the direct bound applies.

For a **maximum** independent set in $E$, the ungroupable
remainder must have size at least
$\min\{r:M(r)\ge |E|\}-b$ when $E$ lies in a neighbourhood.
This prices interactions inside actual independent sets and
allows unrestricted conflicts **across** the recovered groups.

### Keeping the last groups

There is a second bound that is useful for dense conflicts.
The same two-shore hypotheses on two or three pivots recover
respectively three or five sites. For two labels take a pentagon
with any independent pair as labels and bipartition the remainder.
For three take the eight-cycle with opposite chords, using labels
$0,2,5$ and shores $1,3,6$ and $4,7$. This graph has no triangle,
and an independent four-set on the cycle would be alternating,
which the chords forbid. Use exactly the same requested rows as
in Section 2. A singleton uses one site.

Thus an independent set $U$ of eligible pivots can be partitioned
into $F$-independent groups of sizes one through four in **any**
way. With $n_j$ groups of size $j$, nonempty $U$ forces
$$
             4n_4+2n_3+n_2\le y-1.
$$
For $y=0$ this already forces $E$ empty. Otherwise, pairing
greedily until a clique remains gives
$$
            |U|\le 2(y-1)+\omega(F[U]).
$$
So an independent pool larger than $2(y-1)$ forces a pairwise
conflicting subpool of size at least $|U|-2(y-1)$. One may
use $2(y-1)+\omega(F)$ in place of $m$ in (3). Also every
simultaneously independent set in $G$ and $F$ has size at most
$y$, by taking quartets and a single remaining group if needed.
These conclusions hold for every fixed choice of the individual
data, with the conflicting pairs allowed to change.

## 4. Shared cost with nonbipartite links

Fix $p$ a multiple of four and $1\le g\le p$. Take $p$ independent
pivots joined to every point of $g$ disjoint pentagons. For each
cycle edge give it a separate further tip seeing its endpoints
only. Give each pivot $l$ private leaves, $l$ arbitrary. There
are no other edges. This graph is four-clique-free since the
common links are triangle-free and the extra tips have degree two.

Even after opening **all** pivots, every surviving cycle edge
has an external tip. For one pivot two disjoint independent
shores meeting all live cycle edges require at least $g$ further
deletions. One must touch each cycle or one of its private tips,
since otherwise alternating the shores round that cycle is
impossible. Even a single independent vertex cover is impossible
on an untouched odd cycle. Deleting one cycle vertex per cycle
suffices for all pivots simultaneously. Use the alternating
colours of the remaining paths. The private leaves are precisely
the bundles. The gain is $p-g$, with strict mark reduction at
$g=p$. This works for arbitrarily large $l$ with no grouping
or deletion charge proportional to $l$.

For comparison, on the two full shore rows of one group, the
repeat set contains all $4l$ leaves. Keeping every repeat as
a separate label in one bin of capacity four would require
discarding at least $4l-4$. This is a comparison with that
specific use of the repeat count. Other repairs of this control
are possible. It is far below extremal order.

The [checks](pivot_bundles.py) verify the template and physical
decoding, the shared odd-cycle cost and the quartet extraction
bound. What is missing is a guarantee of a sufficiently large
eligible region with a cheap common deletion and manageable
conflicts in an actual first failure. Neither (2) nor (3) gives
that existence theorem.
