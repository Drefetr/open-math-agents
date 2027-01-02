# Whole prescribed groups with disjoint exterior evidence

The small-subcollection restriction in [GroupedReturns](GroupedReturns.md)
can be removed on a positive fraction of the requested groups of
bounded size. **One list of whole groups is matched simultaneously
under every projection.** The exterior points proving this can
be fixed in advance, separately for each group.

There are two uses. An intrinsic selection gives a smaller-cap
test with a prescribed grouping. With paid rows we can change
the pairing, and force a packing on distinct pairs with genuine
exterior tips even after excluding the requested rows. The
order prices in the two tests are different.

## 1. Extraction in one selection

Safety excludes triangles and edges with no tip. In a
four-clique-free graph $G$ at cap $C$, let $P$ be independent
and $T$ originally safe outside it, with $d=C-|T|$. Take $b$
disjoint nonempty groups of pivots in $P$, of size at most $s$.
For each pivot $x$ use the active records $\{x\}\cup F$ with
$F\subseteq T$ an original bare neighbour singleton or an
opposite pair in a triangle at $x$.

Call a group of size $r$ certified on $U\subseteq T$ if the
records there have cover number $r$, counting pivots as well
as exterior points. Equivalently for **every** projection of
each record onto its pivot and one exterior point there is a
matching saturating the group. Indeed any cover of a projection
covers the records and any record cover permits a projection
it covers. Apply bipartite cover duality.

Use the following exterior costs:
$$
 h(1)=2,\qquad h(2)=4,\qquad h(r)=2r^2\quad(r\ge3).
$$
Every certified group has a certificate on at most $h(r)$
points. For general $r$ this is the critical subfamily bound
of [QuadraticWitnesses, Section 1](QuadraticWitnesses.md),
subtracting the $r$ pivots, all of which must occur. The
following proof for pairs uses no critical hypergraph bound.

Both blocker lists must be nonempty and their combined
intersection empty. There are two disjoint blockers, since
pairwise intersecting singletons and pairs with no common
point require a triangle in $T$. If they come from opposite
lists we are done. Otherwise take a blocker from the other
list. If disjoint from either, keep just that pair. If it
meets both it is contained in their union. Thus at most
four exterior vertices and three records suffice.

**Packing theorem.** Greedily take whole certified groups on
disjoint exterior supports of the indicated sizes until no
more fit. If the chosen groups have sizes $r_1,\ldots,r_m$
and supports $U_1,\ldots,U_m$, then
$$
 b-d\ \le\ m+\sum_j |U_j|\ \le\ \sum_j(1+h(r_j)).               \tag{1}
$$
In particular $m\ge (b-d)/(1+h(s))$. These groups are
simultaneously saturated in a single matching for every
projection, by disjointness on both sides.

Indeed drop $U=\bigcup_j U_j$ from $T$ once. Every remaining
group has a record cover of cost less than its size on $T-U$,
or another small certificate fits. Return all its pivots
except those in its cover and drop the covered exterior
points. All returns work together by independence, and common
drops are only cheaper. This gives an originally safe set
of size at least $|T|-|U|+b-m$, proving (1). This argument
pays for the loss of one potential return per chosen group,
regardless of its size.

In the purely singleton case there is an improvement. A
matching in the full incidence graph misses at most $d$
pivots by the same exchange with a minimum cover. Discard
the groups of missed pivots. At least $b-d$ whole groups
remain with disjoint one-point witnesses per pivot.

## 2. A smaller-cap test before any wiring

Use one maximum-order least failure, $n=L(C)>M(C)$, with
$M(c)$ the triangle-free Ramsey order at independence at
most $c$. Delete $P$ and any additional exterior $Y$. For
$1\le l\le C$, suppose
$$
 |P|+|Y|< n-M(C-l).
$$
The intrinsic remainder has a safe $T$ of size at least
$C-l+1$ by smaller-cap comparison. It stays originally safe.
Consequently for **any prescribed grouping**, (1) provides
at least $(b-l+1)/(1+h(s))$ disjoint certificates together
in this $T$. Every triangular blocker has a tip outside
$T\cup P\cup Y$ in the original graph. Tips may coincide.

Contrapositively, to pay a drop of $l$ it suffices that
no originally safe exterior set of size $C-l+1$ avoiding
$Y$ has that packing with surviving exterior tips. Then
$G-(P\cup Y)$ itself has the required cap. The difference
from [RainbowContacts](RainbowContacts.md) is the requirement
to certify all members of whole prescribed groups together.
Unlike [QuadraticWitnesses](QuadraticWitnesses.md), we do
not choose the pivot sets of the blocks after seeing $T$.

## 3. Keeping rows and changing partners

Continue at order $L(C)$, now without needing least failure.
Write $p=|P|$. Give each pivot a private assigned set $D_x$
outside $P$, with all these sets disjoint and **independent
in union**. They may be empty and need not be neighbourhoods.
Write $D_B=\bigcup_{x\in B}D_x$. Delete $P$ and exterior $Y$,
restricting rows to survivors. Take any matching of $b$ pairs
of pivots, possibly leaving others unused.

Use the $b$ anchor construction of GroupedReturns on the
pair rows $D_B-Y$. Unpaired pivots stay deleted. If
$$
                    p+|Y|< M(b)-b,                             \tag{2}
$$
there is a safe selection $T$ in the intrinsic remainder
of size at least $C-b+1$ and one of the specified pairs
certified on at most four points in $T$ missing its entire
pair row. Indeed if $I$ is the nonempty site selection of
an excess, at least $|I|$ pairs are requested and
$d=C-|T|<|I|$. Apply (1) just to those pairs. All new
contacts are bare, so the intrinsic exterior and the
exterior tested by the sites have identical supports.
This is why the independent union is useful here.
Every triangular record retained has an actual exterior
tip outside $T$. When no such pair is possible the same
installation gains $M(b)-b-p-|Y|$ vertices.

For a common large batch the linear price theorem of
GroupedReturns applies unchanged. If $p+|Y|\le Kb$ for
fixed $K$, it supplies $|J|-d\ge\eta b$ requested pairs
in the sense of its expansion inequality. Thus (1) gives
at least $\eta b/5$ whole pairs together in one $T$, with
disjoint exterior supports avoiding **all** requested rows.
More generally at the growing-subcollection price there,
$|J|\ge q|I|/8$ gives at least $(q/8-1)|I|/5$ disjoint
pair certificates. No upper limit on the number of these
pairs matched at once remains.

### Distinct pairs with all tips reserved

Start with a fixed preliminary exterior deletion $Y_0$.
A pair record consists of the certificate just described,
one exterior tip per triangular blocker, and its witnessing
intrinsic $T$ in the remainder at that step. Reserve just
the at most seven exterior vertices of the certificate and
tips. The other points of $T$ need not be reserved.

For $1\le b<p/2$ we can take at least
$$
 \min\left\{
   \left\lceil\frac{M(b)-b-p-|Y_0|}{7}\right\rceil,
   \binom{p-2b+2}{2}
 \right\}                                                       \tag{3}
$$
records on **distinct unordered pivot pairs**, with disjoint
exterior reservations. Each witness has deficit below $b$,
avoids its own assigned pair row and avoids all previous
reservations. A nonpositive bound is vacuous.

Indeed after $m$ steps use $Y_0$ and all reservations as
$Y$. While the first bound is not reached (2) applies. If
unused pivot pairs have no matching of size $b$, a maximal
matching leaves at least $p-2b+2$ pivots with every pair
already spent. Otherwise apply (2) to the fresh matching
and take another record.

For $b=\lfloor p/4\rfloor$ and $|Y_0|=0$ this gives
$\Omega(M(b))$ records by the elementary quadratic upper
bound for $M$. Using [Ramsey growth](RankLoss.md), this
is $\Omega(p^2/\log p)$. If all pivots are incident only
to marked edges, every record contains a diamond at each
pivot, with tips outside the whole opening. The two diamonds
in one record can share vertices. Different records never
share exterior points, but pivots may recur and the witnesses
in (3) need not coexist. In particular the linear simultaneous
batch and the quadratic-scale sequential count are separate
conclusions.

### Interpolating the two prices

There is a single construction retaining growing batches
and distinct pairs at superlinear total size. Take $N>p+|Y_0|$,
$M(a)\ge N$, and
$$
 q=\lfloor b/(4a)\rfloor\ge\max(16,16\log(2N)),
 \qquad w=\lceil q/80\rceil .
$$
We can pack whole batches of $w$ records until their combined
size reaches at least
$$
 \min\left\{\left\lceil\frac{N-p-|Y_0|}{7}\right\rceil,
              \binom{p-2b+2}{2}\right\}.                         \tag{4}
$$
Now tips may coincide within each batch, but supports in $T$
are disjoint there. Reservations across batches are completely
disjoint. All pairs throughout are distinct.

Indeed while below both bounds, choose a fresh matching as
above. Use the growing-subcollection construction with exactly
$N$ sites, even if fewer would suffice. Its proof only needs
$N>p+|Y|$ and the stated draw bounds. In the resulting $T$
of deficit less than $a$, the packing count from (1) is at
least $(q/8-1)|I|/5\ge q/80$. Take $w$ such pairs, reserve
the union of supports and tips, and repeat. A final batch may
overshoot the target.

For example take $b=\lfloor p/4\rfloor$, $Y_0$ empty and
$N=\lceil p^{2-2\epsilon}/\log p\rceil$ for any fixed
$0<\epsilon<1/2$. Taking $a$ a sufficiently large constant
times $p^{1-\epsilon}$ gives $\Omega(p^{2-2\epsilon}/\log p)$
distinct pairs in batches of size $\Omega(p^\epsilon)$.
Each batch lies in one selection of deficit $O(p^{1-\epsilon})$.
All asymptotic statements use the same Ramsey estimate.

### A local consequence without paying for unused pivots

If exterior tips outside the *whole* pool are not required,
there is a stronger test for any prescribed deletion $Y$.
Put $b_0=\min\{j\ge1:M(j)>3j+|Y|\}$. Call a pair available
when it has a certificate with support in an originally safe
set of size at least $C-b_0+1$ avoiding $Y$, the two pivots
and their pair row. Require every opposite edge to have
a tip outside that set, $Y$ and the two pivots.

**After setting aside at most $2b_0-2$ pivots, every pair is
available.** Otherwise a maximal matching of unavailable pairs
would have at least $b_0$ edges, since its endpoints cover all
unavailable pairs. Open just the $2b_0$ pivots on that many
edges. Inequality (2) applies with that smaller opening and
produces an available pair, a contradiction. Unopened pivots
can be tips or members of the selection, and this last
statement does not claim a common selection across pairs.
For no deletion the number set aside is bounded independently
of pool size and cap.

## 4. Why the four-point test needs the third blocker

Use independent pivots $x,y$ and a path $a,b,c,d$ in the
exterior. Join $x$ to all four and $y$ to $b,c$. Give each
path edge its own additional tip adjacent just to its ends.
There is no four-clique. $T=\{a,b,c,d\}$ is intrinsically
safe after removing both pivots. The lists are
$\{ab,bc,cd\}$ and $\{bc\}$. Every projection permits
saturation but no two disjoint opposite-list blockers exist.
Both end edges and the middle edge at $y$ are needed.
Removing any point of the path destroys certification.

This is a local control. The open issue is whether the
physical certificates forced at Ramsey order can be prevented
at some affordable opening. Neither the extraction nor (3)
supplies that opening automatically.

[Checks](whole_groups.py) test physical records, all projections
on the path control, and the packing charge.
