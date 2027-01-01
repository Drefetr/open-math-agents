# When shared contacts prevent pair recovery

[FewPairs](FewPairs.md) required disjoint contact bundles. One
can pay only for overlaps along short paths of the proposed
schedule. In particular at linear order budget a quadratic supply
of compatible pairs forces a quadratic supply of overlapping
pairs, even after a common deletion.

The converse difficulty is real. We construct two shores with
all cross-pairs compatible and **every pattern of group misses
paid exactly**. At most three new vertices per two groups are
possible, even allowing arbitrary edges among new vertices and
arbitrary rows inside the prescribed contact pool. Equality holds.
The obstruction uses safety of marked edges, not just a bound for
a particular template. The host has a cheaper deletion elsewhere.

## 1. A sparse-overlap bound

Use the [site rule](FewPairs.md#1-a-site-per-compatible-pair).
For clarity, work on an old four-clique-free graph with safe cap
$C$, using fixed bare edges and triangles as conflicts. Old
vertices have positive integer weights, implemented by independent
classes, and a common deletion is allowed. Write $W$ for the
surviving weight. For each surviving safe $S$ suppose
$$
                        w(S)+|A(S)|\le C
$$
where $A(S)$ is the set of available indices among $t$ indices.
A row is safe, and whenever $S$ avoids its isolates and takes no
row edge, the requested indices must belong to $A(S)$.
Use the original tests even after the deletion. Assume that each
singleton has a row, and that all rows for requests $J$ lie in
the union of bundles $B_i$ for $i\in J$. Bundles may overlap.

Let $O$ join indices whose surviving bundles intersect. Let $D$
be **any** graph of pairs admitting rows and having disjoint
bundles at their two ends, so $D$ avoids $O$. Pairs can make
different choices at a common index. Write $K=L(C)-W-t$ for the
order still available after one singleton site per index, where
$L(C)$ is maximum order at cap $C$. Singleton sites without edges
show $K\ge0$. An upper bound on this slack suffices throughout.

For a bipartite subgraph $J$ of $D$ with $m$ edges and maximum
degree $\Delta\ge1$, let $P_i$ count simple paths of length $i$
in $J$ with ends joined in $O$, counting each unoriented path
once. For every power of two $q\ge2\sqrt{\Delta}$,
$$
        \boxed{\quad K\ge \frac{m}{2q}-\frac{P_2}{q^2}
                                        -\frac{P_3}{q^3}.\quad}    \tag{1}
$$

First take a bipartite four-cycle-free schedule $F\subseteq J$
with no counted path. Use one singleton per index and one
pair site per edge as in FewPairs. The only intersections that
matter are between adjacent sites. Their requests are disjoint,
and some index in one request is joined by an edge of $F$ to
some index in the other (the inherited adjacency in the ordered
construction). Every cross-pair of indices is therefore connected
by a path of length at most three, since a two-index request is
itself an edge. No such pair overlaps. Hence adjacent sites have
disjoint rows. The same decoding gives order $W+t+e(F)$ at cap
$C$, so $e(F)\le K$. No independence between different row
choices is needed.

To find $F$, use the [affine incidence sampling](FewPairs.md#2-a-bound-on-every-subgraph)
over the field of order $q$. Map one shore independently to
uniform points and the other to uniform nonvertical lines. Keep
incidences, discarding an edge if either endpoint has another
neighbour with the same image as its partner. This leaves no
four-cycle and retains each edge with probability at least
$(1-2(\Delta-1)/q^2)/q\ge1/(2q)$. Before discards, a fixed simple
path of length $i$ survives with probability exactly $q^{-i}$
by exposing one new vertex at a time. Delete one edge for each
surviving counted path. Taking expectations proves (1).

### Two consequences

Put $\Delta=\Delta(D)\ge1$ and $b=\min(\Delta,\Delta(O))$.
On a cut retaining at least half the edges, $P_2\le 2mb$ and
$P_3\le 2m\Delta b$ by choosing an oriented first edge and
constraining the last step. Take the least power of two at least
$8\sqrt{\Delta(1+b)}$. The two penalties together are at most
$(1/4+1/32)m/q$, so
$$
              e(D)\le 160K\sqrt{\Delta(1+b)}.                     \tag{2}
$$
In particular for $K=O(t)$ even maximum overlap degree $o(t)$
forces $o(t^2)$ compatible pairs.

There is no need for a maximum degree assumption on overlaps.
If $K\le At$ and $e(D)\ge\epsilon t^2$, choose a fixed
$c>0$ with $2c(A+1)<\epsilon/8$ and a power of two
$ct\le q<2ct$. For large $t$ multiply (1) by $q$ on a cut
with $m\ge e(D)/2$. Then $P_2/q+P_3/q^2\ge\epsilon t^2/8$.
Since $P_i\le e(O)t^{i-1}$ by fixing the two ends,
$$
                 e(O)\ge \frac{\epsilon t^2}{8(1/c+1/c^2)}.        \tag{3}
$$
These bounds can be applied after each further deletion, adding
its weight to $K$ and recomputing the bundles. In particular if
the dense compatible graph persists, deleting the most heavily
shared points at linear total cost still leaves quadratic overlap.
The count is of index pairs, not necessarily distinct contacts.

## 2. An abstract upper bound even for marked sites

We next isolate the mechanism that makes (3) necessary. Let
$a\ge1$. Suppose the old graph has rank $C$ and an independent
contact pool $U$ containing disjoint pools $Z_L,Z_R$. Assume

* a safe set of size $C-2a$ avoids $U$,
* for every $a$-subset of each $Z_i$ there is a maximum meeting
  $U$ exactly in the union of those two subsets,
* for either shore and every $a$-subset of its $Z_i$ there is a
  safe set of size $C-a$ meeting $U$ exactly in that subset.

Assume $|Z_i|\ge 2a(a-1)+a2^{2a}$ on both sides. Add a set $Q$ of
vertices with arbitrary edges among them, joining them to old
vertices only in $U$. Keep the old graph fixed. If the result
is four-clique-free of rank at most $C$, then
$$
                               |Q|\le3a.                            \tag{4}
$$

First any subset of $Q$ safe with witnesses in the output can
accompany the set avoiding $U$. Thus every such subset has size
at most $2a$. Each site must touch all but at most $a-1$ points
of at least one $Z_i$, or it can accompany a maximum. Assign it
one such side. Any three assigned to the same side have a common
old neighbour since $a2^{2a}>3(a-1)$. They cannot be a triangle.
Also any two have a common neighbour, so any edge between them
is marked. Each side is therefore safe and has size at most
$2a$, giving $|Q|\le4a$ at first.

In fact to find uniform contacts on $Z_L$, all but at most
$2a(a-1)$ points see **every** site assigned left. Partition
those points by adjacency to the at most $2a$ sites assigned
right. By the assumed bound
$$
                     |Z_i|\ge 2a(a-1)+a2^{2a}                     \tag{5}
$$
on both sides, some $a$ points $T_L$ have identical site
neighbourhoods. Choose $T_R$ symmetrically. Every site sees
all of at least one of these two sets. Let $l,r,m$ count the
sites seeing just the left set, just the right set, or both.
All sites seeing $T_L$ together are safe by their common tip,
and likewise on the right. Thus $l+m,r+m\le2a$. The $l$ sites
can accompany the old selection of size $C-a$ using $T_R$,
since they have no contacts with it. Similarly $r\le a$ and
$l\le a$. Adding $l+m\le2a$ and $r\le a$ gives (4).

All uses of old safety are valid since the old edges and tips
remain and triangles on old points have not changed. The proof
requires neither a triangle-free site graph nor a prescribed
decoding of individual sites.

## 3. Realizing the hypotheses with exact payments

Take $2a$ indices, $a$ per side, and $B$ common points $z$ per
side, giving $Z_L,Z_R$. At each index take a separate full
binary tree with $B+1$ leaves. Use the following old graph.

* As in [SeparateTemplates §4](SeparateTemplates.md), give each
  node $v$ a point $x_v$ and each nonroot also a mate $y_v$
  adjacent to it. At each internal node put a triangle on $x_v$
  and the two child mates. Label one leaf neutral and the rest
  by the $B$ points of the index's side. Write $p_{iz}$ for
  the $x$-point of leaf $z$ at index $i$.
* At each common point add a mate $\bar z$ and the edge
  $z\bar z$. Join $\bar z$ to all $p_{iz}$ on that side.
* For each $z$ and unordered pair of indices $i,j$ on its
  side, add a private edge with one end joined to $p_{iz}$
  and the other to $p_{jz}$.

There are no other edges. Only the tree triangles occur, and
all mate and private edges are bare. Let $C$ count all tree
nodes plus all common mate pairs and all private edges. This
bounds the rank by the pair constraints and one place per root.
The independent pool $U$ consists of all common points and the
neutral $x$-leaves. Group $i$ comprises the singleton tests
of its side's common points and its own neutral point.

**Simultaneous price.** For every safe $S$,
$$
                    C-|S|\ge \#\{\text{missed groups}\}.           \tag{6}
$$
A tree below its node count can pay its own miss. A full tree
forces a path from the root to a selected $x$-leaf. At a missed
full tree this must be some $p_{iz}$ with $z$ absent. If $s$
missed full trees choose the same $z$, the pair at $z$ is empty
and all $\binom s2$ private edges between those choices are
empty. These losses are distinct and $1+\binom s2\ge s$ for
$s\ge1$. This proves (6).

Every pattern of misses occurs at equality. Take all $y$ in
each missed tree and use a path to the neutral leaf in each
other tree, selecting $x$ along that path and $y$ elsewhere.
Use all $\bar z$ and one endpoint per private edge. In
particular the rank is $C$. Every test is needed even at
deficit zero. To use $z$ as the sole hit of a particular
group route that one tree to $p_{iz}$, switch $\bar z$ to
$z$, and choose all private endpoints away from selected ports.
All other trees may use their neutral paths.

More generally assign distinct common points to any chosen
indices on each side, using the corresponding paths. Use all
$y$ at the remaining indices. The same mate and private-edge
choices work because no pair of selected ports has the same
$z$. This gives all three selection properties of §2. Deleting
any common or neutral points in advance preserves those
properties on surviving common points, since the deleted
vertices belong to no triangles. Choose $B$ larger than (5)
by any desired deletion allowance.

**Sharpness.** Match indices across the two sides. For each
matched pair add two adjacent sites, one seeing each group,
and an isolated site seeing their union (isolated among sites).
The endpoints have disjoint rows, so all new edges are bare.
One selected site requires at least one miss within the pair,
and two require both. Hence (6) pays all $3a$ sites at cap
$C$. The old maximum remains safe. There are $a^2$ compatible
cross-pairs on these prescribed bundles, while (4) bounds
the gain over the $2a$ singleton sites by $a$. Even arbitrary
rewiring among sites with contacts in $U$ cannot do better.

This is a restriction on a contact pool, **not** a candidate
first failure. Deleting all roots costs $2a$ and reduces rank
by $2a$ by the pair bound, allowing a disjoint Ramsey graph of
order $M(2a)$. The entire host has order at most $2C$. The
open question is whether heavy overlap forced by (3) can
always be bypassed using vertices outside the pool at genuine
maximum order.

[Checks](overlap_paths.py) test the schedule estimate, the
selection arguments and the shared-contact construction.
