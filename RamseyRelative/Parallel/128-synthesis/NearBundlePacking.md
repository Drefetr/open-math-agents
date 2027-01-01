# Near-maximum tests and disjoint triangle witnesses

There are two different ways to weaken the bundle test of
[RotatingContacts](RotatingContacts.md). Restricting the test to
near-maxima alone does **not** evade its deletion obstruction.
Recomputing which pairs have become bare can change the answer.

We give a finite alternative. Either an induced deletion buys a
smaller cap, or all but at most $h-1$ tickets can be matched to different
bundles in each of many rounds, with **all supporting triangles
vertex-disjoint across all rounds**. At packet scale this supplies
$\Omega(n)$ triangles. Reusing a bundle at the same label forces
edges that lost all exterior support. Testing with original
witnesses forbids that reuse entirely.

## 1. The graph and the test

Suppose $C$ is the first failing cap, $n>M(C)$ the input order,
and $M(j)$ the triangle-free Ramsey order at independence at most
$j$, including $M(0)=0$. Use a four-clique-free opening $H$ of
order $n-k$ with independent labels $I$ of size $L$ and
positive integer tickets of total $B=b(I)$ satisfying
$$
             |S-I|+b(S\cap I)\le c=C-d,\qquad d\ge1               \tag{1}
$$
for every safe $S$ of $H$. Safety forbids triangles and edges
without a common neighbour. All comparisons below use this one
opening, including its actual tips.

Remove $I$ and an optional deletion $D$ to obtain $E$. On the
exterior use the triangles of $E$ and any fixed set $F$ of
forbidden pairs between the surviving bare edges of $H$ and the
bare edges of $E$, inclusive. Call these selections traces.
For instance $F$ may be the exterior edges bare after a legal
installation which keeps exterior edges and gives no bare edge
of $H$ a tip. Every intrinsic safe selection after further
induced deletions is a trace, and every trace is safe in $H$.

For a label $x$ list the surviving singleton bare neighbours in
$H$ and the pairs completing triangles with $x$ in $H$. Partition
the labels into blocks. Pay once for $W\subseteq V(E)$ meeting
all permanent blockers. One row per block detecting the permanent
blockers suffices, at cost at most $tc$ for $t$ blocks. There
is no compatibility assumption between those rows. Put
$$
 U=V(E)-W,\quad k_0=k+L+|D|+|W|,\quad
 P=n-M(c-h)-k_0,\qquad 1\le h\le B .
$$
Assign the remaining blockers contained in $U$ to bundles in
their block, at most the block's ticket total, padding to equality.
Test **only** traces $S\subseteq U$ of size $>c-h$. In each
bundle the blockers contained in $S$ must be hittable with at
most one point. Maximal such traces suffice by extension inside
$U$. This is a hypothesis on all these traces, including ones
that need not be compatible with a particular nonempty choice
of sites.

There is a useful conditional version. Suppose the installed
exterior has pair set $F$ and each block has a chosen site
requesting it and detecting all its permanent blockers. Include
these sites' rows in $W$, costing at most $tc$. Then every
trace inside $U$ can accompany **each chosen site individually**.
It is enough to have the one-point test for a block on near-maxima
compatible with its chosen site alone. Even maximal traces subject
to that compatibility suffice by extension. This does not cover
a test imposed only when enough sites are jointly selectable to
exceed the cap.

The price $P$ is usable at every step. After fewer than $P$
further deletions inside $U$ an intrinsic selection of size
$>c-h$ must remain. Otherwise the actual induced graph beats
$M(c-h)$ at that cap. Neither optimality of the clearing nor
monotonicity of individual Ramsey jumps is required.

## 2. Near-maxima already test small patterns

Suppose $P>4(c+1)$. Every trace $X\subseteq U$ on at most four
points extends to a tested trace. Delete its closed neighbourhood
inside $U$ for the comparison only. This costs at most $4(c+1)$
because neighbourhoods in $H$ are safe. An intrinsic survivor
joins $X$ by anticompleteness. This is the small-set version of
the price in [RankLoss](RankLoss.md).

In particular two disjoint blockers in a bundle must have a
forbidden pair or triangle on their union. Also the one-point
test now holds for **all** traces. Indeed a pairwise intersecting
family of singletons and pairs without a common point must
contain the three edges of a triangle, impossible in a trace.
This argument only needs four points even for an unbounded list.

For the original bare-edge choice of $F$, all the blockers of a
single label in one bundle therefore have a common point if
nonempty. They occur together inside the trace $N_H(x)\cap U$.
Deleting at most $b(\text{block of }x)$ points per label and
returning all labels gives the direct bound
$$
 n-M(c-B)\le k_0+\sum_{x\in I} b(\text{block of }x).             \tag{2}
$$
One may replace the summand by the actual number of nonempty
bundles for that label. This recovers the mixed deletion of
RotatingContacts even though whole neighbourhoods were never
required to be near-maximum.

## 3. A simultaneous packing when support can disappear

For any allowed $F$, let $r\ge1$ satisfy
$$
             P>\max\{4(c+1),\ 2B+3(r+1)B\}.                      \tag{3}
$$
In each of $r$ rounds there is a matching of at least $B-h+1$
individual tickets to distinct bundles. A ticket of $x$ matched
to a bundle is witnessed by an assigned pair $uv$ of $x$ in
that bundle and an exterior tip $z$, with $uvz$ a triangle in
$H[U]$. All these triples are disjoint, even between rounds.
In particular each gives a diamond with $x$ in $H$. The labels
may repeat. Each pair separately extends to a tested trace.

**Single-trace Hall bound.** There are at most two distinct
singleton blockers per bundle. Any two would have to form a
pair in $F$ by §2, and three mutually bare edges are impossible.
Exclude all these points, costing at most $2B$ in total.

Allow any further exclusions keeping the cumulative cost below
$P$. Choose one intrinsic selection $S$ of the remainder of
size $>c-h$, writing $a=c-|S|$. Join each individual ticket to
all bundles containing a live pair of its label in $S$. All
these pairs have a supporting tip in that same remainder by
intrinsic safety. For **every** ticket subset $A$,
$$
                         |N(A)|\ge |A|-a .                       \tag{4}
$$
Indeed remove at most one point per neighbouring bundle from
$S$. All labels represented in $A$ can now be added in $H$.
Their full ticket sum is at least $|A|$, so (1) proves (4).
In particular this single graph has matching number at least
$B-h+1$ by Hall with $a$ dummy neighbours. This matching by
itself does not give disjoint physical witnesses.

**Augment with fresh triples.** Build the rounds successively.
Inside a round keep a matching with disjoint triples avoiding
all earlier rounds. Suppose its size $s$ is below $B-h+1$.
Start an alternating forest at all unmatched tickets. At each
search step exclude

* the singleton points,
* all triples of earlier rounds and of the current matching,
* every triple on a forward edge already stored in the forest.

The last list costs at most $3B$: store one forward edge only
when it discovers a new matched bundle, and immediately follow
the matching back to its ticket. Paths share their prefixes.
Thus (3) permits another use of (4).

If $A$ is the reached set of tickets, the reached bundles are
exactly $|A|-(B-s)$ in number. But
$|N(A)|\ge |A|-h+1>|A|-(B-s)$. Choose a forward edge to a
new bundle from the fresh trace, with its actual supporting
triple. If the bundle is matched, continue as above. Otherwise
flip the path. All forward triples are physically disjoint and
avoid all retained matching triples. Discard the unused forest
and restart. There are at most $B$ discoveries per search and
each augmentation raises the size by one.

This permits the traces to change during augmentation. It proves
simultaneous disjointness of the **records**, not simultaneous
membership of all final pairs in one trace. If any required
intrinsic selection is absent the exclusions at that step give
the smaller-cap reduction directly.

## 4. What the packing forces

Two recorded pairs of the same bundle cannot have a common tip
in $E$, even outside $U$. Its neighbourhood restricted to the
four points would be a trace, contrary to §2. The same holds
for a new site in an installation defining $F$, since those
four points in the site's neighbourhood would again be a trace.
In such an installation a site detecting all recorded pairs of
that bundle must therefore detect all but at most one via
**isolated** row points. More generally, if this site detects
all records of a set of bundles, their total record count cannot
exceed $c$. Indeed the pairs are disjoint even across bundles,
so each needs its own point of the site's safe row in $H$.

For pairs in the same bundle belonging to the same label $x$,
their union lies in $N_H(x)$. It has no triangle. The required
conflict must be a crossing edge of $F$, bare in $E$ but tipped
by $x$ in $H$. In particular **every** tip of that edge in
$H$ lies in $I\cup D$. If $F$ is defined after installation
none of the new sites can restore that edge's support.

Let $N=r(B-h+1)$, retaining exactly this many records. Let
$K$ be the number of allowed label-bundle incidences, at most
$\sum_x b(\text{block of }x)$. The number of distinct edges
that lost support as above is at least
$$
                  \frac{N}{2}\left(\frac{N}{K}-1\right).         \tag{5}
$$
Indeed if an incidence receives $m$ records, each of its
$\binom m2$ pairs needs a different crossing edge since all
recorded pairs are disjoint. Apply Cauchy-Schwarz. If $K=0$
the packing is already impossible. With original witnesses we
must have $N\le K$.

For example take equal tickets at the [PacketOwners](PacketOwners.md)
scale, $B=\Theta(C)$, $L=\Theta(C\log\log C/\log C)$, and
$t$ balanced blocks with
$$
             \log\log C=o(t),\qquad t=o(C/\log C).
$$
Suppose $k+|D|=O(C)$, $|W|\le tc$, $h=\lfloor B/2\rfloor$.
By disjoint union $n-M(c-h)\ge M(h)$, so
$P=\Omega(C^2/\log C)$ by [Ramsey growth](RankLoss.md).
Choose $r=\Theta(C/\log C)$ sufficiently small in (3).
Then $N=\Omega(C^2/\log C)$ and $K=O(LB/t)$.
Thus even with the intrinsic trace relaxation the test requires
$\Omega(C^2t/(\log C\log\log C))$ distinct edges losing support,
inside an array of disjoint actual exterior triangles. The
original-witness version is impossible. The finite test (3)
also applies at smaller depths whenever the actual price allows.

## 5. A local distinction

Use one label $x$ joined to both shores of a complete bipartite
graph on $u_i,v_i$ for $1\le i\le m$. Add tips $z_i$ seeing
just $u_i,v_i$. This graph is four-clique-free. After removing
$x$, diagonal pairs still have tips and off-diagonal edges
become bare. Put the diagonal pairs in one bundle and treat
the off-diagonal pairs as automatically excluded on intrinsic
traces. The latter are separate blockers for the original test.
Two diagonal pairs can never be live together intrinsically,
but all are live in the original neighbourhood. This local
example illustrates the support distinction only. It does not
assert the order or ticket hypotheses of §3.

The remaining gap is to exclude or exploit the lost-support
arrays, or work with a test conditional on a particular site
selection. [Checks](near_bundle_packing.py) exercise the small
patterns, Hall inequality, fresh augmentations and edge count.
The general results are paper proofs.
