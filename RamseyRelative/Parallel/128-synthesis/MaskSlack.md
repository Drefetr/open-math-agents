# Spending ticket slack on a mask without deleting it

[RequestDensity](RequestDensity.md) pays for physical points
that obstruct simultaneous requests. We can instead leave every
one of them in the graph and omit selected **contacts**. Only
the cost of lifting the actual exterior trace must then be met,
and only when at least one site is used. This extends the
representative correction in [PacketAnchors §1](PacketAnchors.md)
to mixed requests with a joint ticket budget.

There is a separation at the exact Ramsey difference. On a family
approaching Ramsey order in ratio, every full-neighbourhood
template with common deletion loses at a fixed opening, even
allowing arbitrary triangle-free site graphs under the independent-set rule
and all admissible positive integer ticket allocations. A single
mask with no physical deletion pays at that opening. The family
is below first-failure order and does not exclude other partial
rows or deeper openings.

## 1. A joint correction

Use the cleared four-clique-free graph $H$ of order $n-k$,
independent labels $I$ of size $L$, exterior $V$ and positive
integer tickets $b_i$ with
$$
 |U-I|+b(U\cap I)\le c=C-d\qquad(U\text{ safe in }H).
$$
Here $b$ sums tickets, safety excludes triangles and edges
in no triangle, and $d\ge1$. Pay for any physical deletion
$D\subseteq V$. Replace $I$ by a triangle-free site graph $Q$.
Site $s$ requests $T_s\subseteq I$ and sees a row
$R_s\subseteq N_H(T_s)-D$. Require

* each row is safe in $H$ and every original bare neighbour of
  a requested label in the row is isolated there,
* adjacent sites have disjoint rows.

For an independent site selection $J$ put $T=\bigcup_{s\in J}T_s$.
For an exterior trace $S\subseteq V-D$ safe in $H$ and compatible
with $J$ in the output, let $e_S(A)$ be the minimum number of
points to remove from $S$ to insert $A\subseteq T$ in $H$.
This is the transversal number of the bare neighbours in $S$ and
opposite triangle pairs in $S$ for those labels, taken jointly.
It suffices that
$$
       |J|\le\max_{A\subseteq T}\{b(A)-e_S(A)\}.                 \tag{1}
$$
Indeed the old edges on surviving exterior points are unchanged
and no original bare edge gains a tip. Site edges are bare.
A four-clique through one site needs a triangle in its row and
through two adjacent sites needs a shared contact. Thus every
safe output selection has the asserted form, and
$|S|-e_S(A)+b(A)\le c$ proves the cap. The loss is
$k+L+|D|-|Q|$.

Here is an implementation requiring no trace search. For each
$i\in T$ choose a selected site requesting it, and take the
union $Z$ of its missing contacts $N_H(i)-(D\cup R_s)$ over
these choices. Then
$$
                e_S(T)\le |S\cap Z|\le s_H(Z),                   \tag{2}
$$
where $s_H$ freezes all witnesses in $H$. After removing those
points a blocking triangle would have both contacts at the chosen
site, and a blocking bare contact would still be bare there.
Choices may depend on $J$. A common mask $Z$ works throughout
when every row is its full union outside $D\cup Z$. Only contacts
are suppressed at $Z$, whose vertices and exterior edges remain.
One can use **any** upper bound on $s_H(Z)$, including a cover by
original forbidden cliques with their safe capacities. One must
not recompute bareness in $H[Z]$ for this upper bound.

## 2. A funded formula

Partition the labels into $t$ nonempty blocks, each carrying at
least $w$ tickets. Suppose the union of neighbourhoods in each
block outside $D\cup Z$ is safe, with the indicated bare contacts
isolated. Require these block rows to be disjoint and pairwise
anticomplete. Different names **in one block** can share contacts.

Let $r\ge s_H(Z)$ be an integer below $w$. For $M(t)$ the
triangle-free Ramsey order at independence at most $t$, take an
extremizer and reserve $t$ independent vertices as block names.
Such a set exists by adding an isolate if necessary. Use the other
vertices as sites, requesting all blocks adjacent to them, with the
corresponding union rows. Repeat this graph $w-r$ times with no
edges between copies. Adjacent sites request disjoint blocks.
In each copy an independent selection sees at least its size
in blocks by adjoining all unseen names. Consequently a nonempty
selection seeing $j$ distinct blocks over all copies satisfies
$$
                 |J|\le (w-r)j\le wj-r\le b(T)-e_S(T).
$$
We have proved the sufficient test
$$
 \boxed{k+L+|D|-(w-r)(M(t)-t)<M(C)-M(C-d).}                      \tag{3}
$$
It gives a smaller-cap contradiction at $n>M(C)$. In a least
failure the left side must in fact be at least $n-M(C-d)$.
When $t$ grows, $tw$ is linear in $C$, $r\le(1-\epsilon)w$
and $k+|D|=O(C)$, the loss is negative by
[Ramsey growth](RankLoss.md). Thus the test tolerates a mask of
unbounded order even when each activation spends only a fraction
of one block's tickets. The cap reserve in
[PacketReserve](PacketReserve.md) still applies.

### The obstruction on a single exterior trace

Fix a proposed mask making the rows legal. Use any integer
$0\le r<w$ for which (3) holds, **without** assuming the rank
bound on the mask. In a least failure the actual installation
has a safe set of size $c+1$ by smaller-cap comparison. Write it
as $S\cup J$ as in §1, so $J$ is nonempty. If $j$ blocks are
seen, $|S|\ge c+1-(w-r)j$. For every subset $A$ of the seen
labels, on this same trace,
$$
            e_S(A)\ge b(A)-|J|+1 .
$$
In particular $e_S(T)\ge rj+1$. Every live blocker for those
names meets the mask by (2). Thus one compatible trace must use
at least $rj+1$ distinct mask points, and it contains at least
$\lceil(rj+1)/2\rceil$ disjoint live blockers by taking a maximal
packing. Each has an actual requested label as witness. This
test charges slack separately for each seen block even if the
same mask was used in every copy.

There is a direct choice of mask for testing this obstruction.
For each block list the exterior triangles and bare edges in
its full row, and every internal edge incident to an original
bare neighbour of a block label. Also list singleton intersections
of distinct block rows and edges between different block rows
(distinct endpoints). Work outside $D$. Take any maximal
vertex-disjoint packing from the combined list and mask its
union. All required row conditions hold because this union
meets every listed set. The trace just obtained must therefore
touch at least $\lceil(rj+1)/2\rceil$ different packed records,
since a safe trace takes at most two vertices of any listed triangle.
The exterior trace is tested with witnesses frozen in $H$.
No assertion that separately selected maximum traces coincide
is needed.

## 3. A mask with large pairwise deletion prices

Let $t$ grow, $L=t^6$, $a=L^5$, $p=a/t^3$. There is a
triangle-free graph $Z$ on $L$ independent classes $Z_i$ of
size $a$, with
$$
 r=\alpha(Z)=O(a\log L),\qquad
 \nu(Z[Z_i,Z_j])\ge a/2\quad (i\ne j).                           \tag{4}
$$
For each pair of classes independently choose a uniform perfect
matching. For a fixed set of size $m$ with class counts $m_i$,
the probability of independence is at most
$$
 \prod_{i<j}\exp(-m_i m_j/a)
 \le\exp(-(m^2-am)/(2a)).
$$
Indeed sample partners without replacement. For
$m=\lceil 8a\log L\rceil$ the union bound with
$\binom{La}m\le(eLa/m)^m$ tends to zero. Each triple of classes
gives one triangle in expectation, so with high probability
there are at most $L^4$ triangles. Remove one edge per triangle.
This raises independence by at most $L^4$ and preserves the
matching bound. No edge of the mask will be supported by a label.

## 4. One opening and arbitrary competing full templates

Group the $L$ labels equally into $t$ blocks. Each label sees
its own $Z_i$, its own $p$ private leaves, and all points on
one shore of a complete bipartite graph $K_{B,B}$ private to
its block, with
$$
                         B=M(pL+r)+1 .
$$
Use the same shore throughout a block. There are no other edges
in this component. It is triangle-free and has independence
$c_0=tB+pL+r$. Indeed the exterior attains this, and even
counting each selected label as $p$ the private leaves alone
pay for it. Conversely **every** admissible ticket vector on
this component has
$$
                       \sum_i(b_i-p)_+\le r.                      \tag{5}
$$
Select just the labels of positive excess, the private leaves
of all others, all opposite shores and no mask point. This also
works with disjoint padding selected maximally.

In the original graph add a separate $K_{k-1,k}$ with seed $y$
on the larger shore, and a triangle-free extremizer of cap
$C-c_0-k$. Take $k\ge2$, $C\ge c_0+k$. The original cap is $C$.
Opening $y$ and its bare neighbours costs $k$ and leaves $k-1$
isolates from that component, so $c=C-1$. All the displayed
ticket bounds apply also as conditional bounds through $y$.
With $D$ empty, mask just $Z$. The block rows meet §2 and
$w=pL/t=a t^2$, so $r=o(w)$. The number of sites is
$\omega(pL)$.

Compare **any** triangle-free template with nonempty requests,
using the full neighbourhood unions outside a common deletion
$D$, under the two row conditions of §1 and
$|J|\le b(\bigcup_{s\in J}T_s)$ for every independent $J$.
It has at most $M(pL+r)$ vertices by (5). Thus deleting a whole
contact shore already costs more than the entire installation.
Otherwise all sites using any one block form an independent set
because they see the same surviving shore point.

Call a label muted if at least $a/4$ of its mask class is deleted,
and let $z$ count these labels. No request contains two unmuted
labels, since a surviving bare edge of (4) would be in the row.
Assign each site with one unmuted label to its block and assign
all-muted sites to a block they use. Each assigned family is
independent. Its requests use only the unmuted labels of that
block and possibly all muted labels. Hence
$$
 |Q|-|D|\le pL+t(pz+r)-az/4\le pL+tr=(1+o(1))pL.               \tag{6}
$$
This argument permits mixing different blocks at a site and
reuse of the same muted labels. It applies to the union of all
repetitions at once.

Choose $k=\Delta_1(C)+3pL$, where $\Delta_1(C)=M(C)-M(C-1)$.
Then (6) loses at the exact jump and (3) pays strictly. With
$k=3pL$ instead, (3) even gains order and the full templates
cannot gain order. The latter comparison need not exclude
payment from the jump.

Both versions admit order ratio tending to one. For each $t$
take $N$ sufficiently large with $c_0+3pL\le N/\log N$.
Over $N\le C\le 2N$, the mean of $\Delta_1(C)$ is $O(N/\log N)$
by telescoping. Take a fixed large $A$ so at least half have
$\Delta_1(C)\le A N/\log N$. For
$f=\lceil(A+2)N/\log N\rceil$ the mean of $\Delta_f(C)$ is
$O(N^2/\log^2 N)$ by the same argument. Some $C$ meets the
first bound and four times the second mean. Then $c_0+k\le f$
and the padding alone has order $(1-o(1))M(C)$. The input is
strictly below $M(C)$ because the masked output is triangle-free
and pays at cap $C-1$.

The private leaves also permit alternative rows and cheap deeper
deletions. The separation isolates the cost of insisting on full
rows. It does not rule out [MixedCapacity](MixedCapacity.md)
or construct a first failure. [Checks](mask_slack.py) test the
lifting rule, independence budget and full-template accounting.
The general proofs are on paper.
