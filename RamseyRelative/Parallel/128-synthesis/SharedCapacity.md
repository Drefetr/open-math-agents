# How many sites can share the same requests?

The two-shore ceiling in [OverlapPaths](OverlapPaths.md) leaves open
how recovery grows with the number of shores. There are two scales.
For $r$ labels of capacity $a$ each, set $c=ar$. With at most two
labels requested per site the sharp order is
$$
                     \Theta\big(\min\{ar^2,c^{3/2}\}\big).          \tag{1}
$$
This includes marked sites. The lower bound uses parallel classes
to reuse a physical contact pool across many pair requests. With
unrestricted request length, a representation of a positive fraction
of Ramsey order at $c=C$ requires $a=O(\log\log C)$. This last
restriction applies in any proposed first failure admitting the
representation. Existence of such a representation at large $a$
is an additional hypothesis.

## 1. The two hypotheses and the upper bound

Fix a set $Q$ of sites in a four-clique-free graph. Use ambient
safety, excluding bare edges and triangles with all witnesses fixed.
Each site $v$ has a nonempty set $D_v$ of labels from $[r]$. Assume

* all sites using any one label together form a safe set,
* for every safe $J\subseteq Q$,
  $|J|\le a|\bigcup_{v\in J}D_v|$.

In particular the sites using a label number at most $c$. The
neighbours within $Q$ of any site form a safe set (the site
supports their edges), so the site graph has maximum degree at
most $c$ as well. Write $N_q$ for the number using at most $q$
labels. Counting all incidences gives $|Q|\le rc$.

For $N_2$ there is a short proof of the other bound in (1).
Keep the singleton requests and those pair requests across a cut
of the labels retaining at least half the pairs. Among these $n$
sites put an edge in $F$ for each host edge joining disjoint
requests. An independent set of $F$ is safe. Indeed a bare pair
cannot share a label. In a triangle avoiding $F$ the three requests
intersect pairwise. They have a common label since they are
singletons or edges of a bipartite graph (three distinct two-sets
meeting pairwise without a common point would form a triangle).
This contradicts safety of that label's users.

Keep each label with probability $p=c^{-1/2}$ independently and
retain sites whose requests survive, with a further independent
coin of probability $p$ at singleton sites. Retention has
probability $p^2$ at each site and $p^4$ across edges of $F$.
Deleting an endpoint of every retained edge gives
$$
           np^2-\tfrac12 ncp^4\le arp,\qquad N_2\le 4c^{3/2}.
$$
This extends the [pair ceiling](SparseRequests.md#4-why-pairs-have-a-ceiling)
to a graph with arbitrary marked edges. The cut is needed in
the projection argument.

## 2. Arbitrary request sizes and Ramsey order

Here is a grouped version of the [adaptive splitting argument](OmissionRecords.md#1-a-deletion-price-for-outsiders).
For every positive integer $q$ and $c\ge2$,
$$
                     N_q\le 2048 a q^2 c^{2-1/q}.                    \tag{2}
$$
The labels need not be physical vertices. The proof uses only
triangle-freeness of each user class and the request inequality
on graph-independent sets, together with the two degree and size
bounds above.

Write $N=N_q$, $s=a(16q)^2$, $p_0=2s c^{-1/q}$. If $p_0\ge1$
use $N\le rc\le c^2$. Otherwise start all $N$ sites at weight one.
Process labels successively. For the current total user weight
$W$ of a label, activate it with probability
$$
             p=\max(p_0,\min(1,W/(16aqc))).
$$
When $p=1$ do nothing. Otherwise, among its users repeatedly take
out the neighbourhood of any remaining user with remaining
neighbour weight greater than $W/s$. This gives at most $s$
independent classes and a residue. On activation choose the
residue with probability $1/2$ or each class with probability
$1/(2s)$, choosing nothing on the unused probability. Zero all
unchosen user weights (all users on nonactivation), dividing
each chosen weight by its overall inclusion probability. Other
weights do not change.

Weights preserve conditional mean and never exceed
$(2s/p_0)^q=c$. For ordered edge weight (sum of products over
ordered adjacent pairs), only edges internal to the users can
increase in conditional expectation. Only the residue contributes
there, at most $2W^2/(sp)\le cW/(8q)$ when $p<1$.
Since the sum of expected $W$ is at most $qN$, expected final
ordered edge weight is at most $9cN/8$. The expected **capacity**
of activated labels is at most
$$
              ar p_0+a qN/(16aqc)=c p_0+N/(16c).
$$

Sample sites independently at final weight divided by $2c$.
The expected sampled size minus unordered edge count is at
least $N/(2c)-9N/(64c)>N/(3c)$ for $N>0$. After pruning those
edges the independent sites can request only activated labels.
Thus $N\le4c^2p_0$. This gives (2).

Consequently if $c=C$ and $|Q|\ge\eta C^2/\log C$ for fixed
$\eta>0$, the incidence bound first gives $a\le(\log C)/\eta$.
Take $q=\lfloor\log C/(10\log\log C)\rfloor$. By (2) only
$o(C^2/\log C)$ sites have at most $q$ requests. Counting
incidences again yields
$$
             a=O_\eta(\log\log C).                                 \tag{3}
$$
Only the preliminary incidence bound and (2) are needed here.
At a least failure the order exceeds $M(C)=\Omega(C^2/\log C)$
by [classical Ramsey growth](RankLoss.md), so this applies to
any positive-density set of sites with such a representation.

For example, partition a maximum safe $T$ into equal parts of
size $a$ and let each outsider request all parts where it has
neighbours. The second hypothesis follows by returning all
untouched parts. Every outsider has some neighbour by maximality.
The first hypothesis is the substantive one. For $a$ growing
faster than $\log\log C$, only $o(n)$ outsiders can be retained
with that property. In particular the union of outside
neighbourhoods at each part cannot be made safe throughout by
discarding a small common set of outsiders. No choice of a sparse
or optimal maximum is involved.

### An incidence packing in the original failure

In fact for **every** maximum $T$ and **every** partition into
at most $\delta C/\log\log C$ parts, for sufficiently small absolute
$\delta>0$ and sufficiently large $C$, one can pack
$$
                     \Omega(n\log C/\log\log C)
$$
records with disjoint contact edges. A record consists of an
original bare edge or triangle outside $T$, and one contact into
the **same part** of $T$ from each of its vertices. Contact edges
cannot repeat anywhere in the packing. The exterior conflict itself
may recur with different contacts. At least two points of the part
must occur since one neighbourhood is safe.

Here is the proof. The sampling argument for (2) works without
change for labels of different integral capacities at most $a$
and total capacity at most $2C$, with $c=2C$ as an upper bound
throughout. The requested capacity now sums the individual
capacities. Each user class is still required to be safe. The
activation term is at most $2Cp_0+N/(16c)$ by using the total
for the first term and the largest capacity for the second.

Refine the partition to parts of size at most $a=\lceil\log C\rceil$,
adding at most $C/a$ parts. Take a maximal packing of the indicated
records within the refined parts. Set aside all contact edges
it used. For each part the outside vertices with a remaining
contact there form a safe set, by maximality. Give each such user
the part as a label of capacity its size. For each set-aside edge
give its outsider the corresponding top point as a label of
capacity one, using one additional label per top point. Its users
are safe inside the neighbourhood of that point.

The total capacity is $2C$. For a safe set of outsiders remove
from $T$ all requested parts and individually requested points.
The remainder is anticomplete to the outsiders, so the capacity
inequality holds. Every outsider requests something. With the
same $q$ as above, (2) at $c=2C$ leaves only $o(n)$ outsiders
requesting at most $q$ labels. Thus we need at least
$(n-C-o(n))q$ incidences. The part labels supply at most
$C(\delta C/\log\log C+C/a)$ since every user set is safe.
By $n=\Omega(C^2/\log C)$ this is less than half the required
count for small enough $\delta$. The rest come from set-aside
edges, at most three per record. This proves the assertion.
It is uniform over partitions because the finite estimate applies
after the choice, with no union bound. No equality of extremizers
or compatibility between independently obtained selections is used.

### A projection bound without a chosen partition

Make the contact edges themselves the vertices of a graph $P$.
For **every** original exterior bare edge or triangle and every
choice of one contact at each of its vertices, select any pair
of those contacts with different ends in $T$. Put that pair in
$P$, counting duplicates once. Such a pair exists by neighbourhood
safety. Write $m=n\log C/\log\log C$. For every such projection
and any deletion $Y$ of at most $\gamma m$ contact edges for
sufficiently small absolute $\gamma>0$,
$$
                e(P-Y)=\Omega(m C/\log\log C).                    \tag{4}
$$
Indeed randomly permute $T$ and divide into consecutive parts
of length $\lceil 2\log\log C/\delta\rceil$, allowing a shorter
last part. For every outcome the packing gives $\Omega(m)$
vertex-disjoint projected edges lying within parts. Deleting $Y$
loses at most $|Y|$ of these. Each fixed surviving projected edge
has probability $O(\log\log C/C)$ of lying within a part because
its ends in $T$ differ. Take expectations.

Each such edge records an actual length-three path between points
of $T$. Its middle edge lies in the original exterior conflict.
The paths can share vertices. Since there are at most $C^2$ contacts
and $m=\Omega(C^2/\log\log C)$, pruning vertices of degree below
a sufficiently small constant times $C/(\log\log C)^2$ leaves
a nonempty subgraph of at least that minimum degree. This is a
counting conclusion in the original graph, with no assertion
that the projections preserve safe rank.

## 3. Actual interchangeable contact pools

Suppose an old graph of rank $C$ has an independent contact
pool $U$ containing disjoint sets $Z_1,\ldots,Z_r$. Assume that
for every subset $I$ of the shores and every choice of $a$ points
in each $Z_i$, $i\in I$, there is an old safe set of size
$C-c+a|I|$ meeting $U$ exactly in those chosen points.
Assume $|Z_i|\ge a2^{rc}$ and $c\le C$.

Install arbitrary new sites with old neighbours only in $U$,
retaining four-clique exclusion and cap $C$. Every safe set of
sites has size at most $c$ by using $I=\varnothing$. Each site
sees all but at most $a-1$ points in some $Z_i$, or an old
maximum can accompany it. Assign it one such shore. For $r\ge2$
any three assigned together have a common tip since
$|Z_i|>3(a-1)$, and so do any two. Thus each assigned class
is safe and there are at most $rc$ sites. For $r=1$ the same
inequality holds since $a2^a>3(a-1)$.

Take $a$ points of identical site neighbourhood in each shore
by pigeonhole. Give a site precisely the labels of the selected
blocks it sees. Every site uses a label. All users of a label
are safe by the common tip. For any safe site set $J$, use the
old selection taking exactly the blocks missed by $J$. This
gives the second hypothesis of §1. Thus (1) bounds the sites
touching at most two shores, and (2) applies to all request
sizes. The exponential width is a sufficient condition for
this reduction. It is unnecessary if such common blocks are
already known.

## 4. Attaining both ranges

Use the [shared-contact trees](OverlapPaths.md#3-realizing-the-hypotheses-with-exact-payments)
on $r$ shores instead of two, each with $a$ indices and $B$
common points. There are no edges across shores. Include in $U$
all common points and the neutral leaves. Let $C$ be the sum of
the tree node counts and the counts of common mate pairs and
private edges. The earlier proof works separately on each shore.
In particular, for every safe old $S$,
$$
           C-|S|\ge a\cdot\#\{\text{shores missed entirely in }U\}.
                                                                    \tag{5}
$$
Indeed each missed shore misses all its $a$ groups. For each
full tree with a missed group, a forced port at some $z$ loses
the mate pair there. When $s$ trees use that port index, the
additional $\binom s2$ private losses cover the repetitions.
Distinct chosen ports on a shore realize the old traces in §3
by taking one path per tree. Choose $B$ at least the width
there. In fact (5) works at every $B\ge a$.

Use auxiliary indices, at most $a$ per shore. An abstract
singleton site asks for the entire shore of its index. A pair
site asks for both entire shores. We use the
[ordered pair construction](FewPairs.md#1-a-site-per-compatible-pair)
on a bipartite four-cycle-free schedule on the indices.
If different indices of the same shore have distance at least
four in the schedule, then adjacent sites see disjoint shores
by the short path argument of [OverlapPaths §1](OverlapPaths.md).
Thus all site edges and crossing edges are bare, and the output
is four-clique-free. An independent site selection requests
at least its size in distinct indices by reversing the schedule.
Each requested shore is missed by the old selection, so (5)
pays for the sites. The old maximum still works.

Over the field of order $b$ a power of two, use as indices the
$b^2$ points and the $b^2$ nonvertical lines, with the $b^3$
incidences as schedule. There is no four-cycle. Partition the
points by first coordinate and lines by slope. Within each of
these $2b$ classes the indices are on the same side and have
no common neighbour, as required.

* If $r\ge16a$, take the largest power of two $b\le\sqrt{ar}/2$.
  Then $b\ge a$. Split each class into parts of at most $a$,
  assigning each part a different shore. The number of shores
  used is at most $2b\lceil b/a\rceil\le4b^2/a\le r$.
  This gives $\Omega(c^{3/2})$ sites.
* If $4\le r<16a$ and $a\ge2$, take the largest power of two
  $b\le\min(a,r/2)$. Use one shore per class and stack
  $\lfloor a/b\rfloor$ disjoint copies with those same shores.
  Indices in different copies have infinite distance, and the
  per-shore budget is respected. Since $b>r/32$ the order is
  $\Omega(ar^2)$.
* For $r<4$, or $a=1$ and $r<16$, simply install $a$ independent
  singleton sites per shore. This gives the claimed order up
  to an absolute constant in these bounded ranges.

The threshold for the change of scale in (1) is $a=r$.
These hosts remain below first-failure order and allow the
root deletion from OverlapPaths. The unrestricted comparison
still needs a way of forcing a useful representation or recovery
in an actual failure. The upper bounds do not impose common
blocks on arbitrary exterior contacts.

[Checks](shared_capacity.py) test the projections, the two
schedule ranges and the sampling inequalities.
