# Completing the splits on arbitrary crossing graphs

The matching in [RowPacking, §4](RowPacking.md) need not be the
whole crossing graph. There is an exact optimization over the
common deletion for **every** bipartite crossing graph. The key
is that a missing split adjacent to an available one costs at most
one more deletion. Thus a profitable partial list can always be
made complete at no loss of certified gain.

For two vertices at distance three in a maximum-order graph, let
$h$ be the deficit of the largest safe set through both. There
must be at least $2h+1$ distinct paths of length three. More
strongly, after arbitrarily suppressing a whole class of crossing
edges, including any $h$ edges, one still needs $h+1$ paths
with disjoint interiors. At the smallest possible matching number
there must be at least $(h+1)^2$ paths. The proof gives a sharp
edge bound for the deletion test at **every** matching number,
and an actual common witness at the minimum. Section 5 gives
simultaneous suppression for many requests.

## 1. The graph operation

Let $G$ be four-clique-free of order $n$ and safe rank at most
$C$, with safety excluding original bare edges and triangles.
Write $k=L(C)-n$ for slack from maximum order, as in
[DistanceRecovery](DistanceRecovery.md). This includes $k=0$ in
the maximum-order first-failure setup. No edge minimality is needed.

Fix nonadjacent $o,x$. Delete a preliminary set $K$ outside
them containing all common neighbours. Use any integer $h\ge0$
such that every originally safe selection through both avoiding
$K$ has size at most $C-h$. Put
$$
 U=N_G(o)-K,\quad V=N_G(x)-K,\qquad
                     d=h+1-k-|K|.
$$
Use the bipartite graph $F$ of edges from $U$ to $V$. In fact
one may take a projection. On $U\cup V$ list every original
bare edge, every triangle and every edge incident to an original
bare neighbour of its own pivot. From each record keep any one
crossing edge. Each record crosses since the two neighbourhoods
are safe with their own bare neighbours isolated. Any superset
of these kept crossing edges within the full crossing graph works.
Fix this choice once.

For a further deletion $D\subseteq U\cup V$, a split
$j\in\{0,\ldots,h\}$ is available if $F-D$ has a vertex cover
with at most $j$ left and $h-j$ right vertices. Denote the
number of available splits by $s_h(F-D)$. With all splits
evaluated on the same remaining graph,
$$
                     s_h(F-D)-|D|\le k+|K| .                      \tag{1}
$$
Indeed join $ox$ by a bare edge. For each available split attach
one site to the surviving two neighbourhoods minus its cover.
All sites are independent. Each row is originally safe, and
retained original bare neighbours of the pivots are isolated in
it, by the projected records. No original bare edge receives
a tip and no four-clique is introduced.

For a selection using indices with least $a$ and greatest $b$,
the first row lets us clear blockers at $o$ with at most $a$
deletions. Bare contacts retained in that row are excluded, and
every selected link edge has an end outside the row. The last
row similarly costs at most $h-b$ at $x$. Restore both in $G$,
adding at least one missing pivot. At most $b-a+1$ sites were
selected, so their number plus the removal cost is at most $h+1$.
This proves the cap bound, hence (1). All old selections are tested
against the same installed rows.

## 2. Exact common deletion price

Use the condition that all $h+1$ splits are available in a
bipartite graph $Q$. Write
$$
 T_h(F)=\min\{|D|:F-D\text{ has all splits}\}.
$$
For a test using just the left shore, let $U_+$ be its nonisolates
and put
$$
 g_Q(j)=\min_{B\subseteq U_+,\,|B|\le j}|N_Q(U_+-B)|.
$$
Then the least budget giving all splits is
$\max_{0\le j<|U_+|}(j+g_Q(j))$, with empty maximum zero.
Indeed the extreme split requires $|U_+|\le h$, and for
$j<|U_+|$ the displayed neighbourhood is exactly the compulsory
right part once $B$ is chosen. The last index already gives
a lower bound $|U_+|$. The individual minimizing left sets
need not nest.

The exact formula is
$$
 \boxed{\begin{aligned}
 \max_D(s_h(F-D)-|D|)&=\max(0,h+1-T_h(F)),\\
 T_h(F)&=\min_{Q\subseteq F:\ Q\text{ has all splits}}\nu(F-E(Q)).
 \end{aligned}}                                                    \tag{2}
$$
In the second line subtract edges, keeping all vertices, and
$\nu$ is maximum matching size.

For the first equality start with any nonempty list of available
splits. If incomplete, some available $j$ has a missing neighbour.
For $j+1$ delete one right member of the cover of $j$. If
there were no such member, $j+1$ would already work. For $j-1$
delete one left member. All old splits persist under deletion.
Iterate, losing at most one vertex per new split. An empty list
cannot give positive gain, and taking no deletion gives at least
zero. Conversely a minimizing deletion for $T_h$ realizes the
full-list term. For the second equality delete a minimum cover
of the unsuppressed edges, using bipartite matching-cover duality.
Conversely take as $Q$ the surviving edges after an optimal
deletion. All other edges are covered by that deletion.

Consequently for **every** such $Q$,
$$
                          \nu(F-E(Q))\ge d .                       \tag{3}
$$
The matching can depend on $Q$. Suppression changes only the test.
No edge of $Q$ is erased in the output.

Any $h$ or fewer edges can be suppressed together, by covering
the first $j$ edges on the left and the rest on the right for
each split. More generally put at most $h$ vertices of each
shore in separate ordered lists of $h$ slots, allowing gaps.
Suppress any edges $u_i v_j$ with $i\le j$. The first $a$ left
and last $h-a$ right slots cover these edges. This permits
quadratically many edges and includes all triangular patterns.

## 3. The minimum number of crossing edges

Assume $d\ge1$. Let $m=\nu(F)$, so $m\ge d$. Set $r=m-d+1$.
Then
$$
 \boxed{\quad
 e(F)\ge \max\left(m,\ h+1+(d-1)
                   \left\lceil\frac{h+1}{r}\right\rceil\right).
 \quad}                                                            \tag{4}
$$
In particular $e(F)\ge h+d$. At $k=|K|=0$ this gives $2h+1$
without assuming disjointness of any paths. With $m=d$ it
gives $d(h+1)$.

Take a minimum vertex cover of size $m$. Assign every crossing
edge to one incident cover vertex, arbitrarily when both qualify.
Sort the loads increasingly. The first $r$ loads sum to at least
$h+1$. Otherwise suppress their edges and cover the rest by the
last $d-1$ vertices, contradicting (3). Thus each of the last
$d-1$ loads is at least $\lceil(h+1)/r\rceil$. This proves (4).

**Sharpness for the entire test (3).** Use $m$ disjoint stars
with centres on the left. For $r\le h+1$ split $h+1$ leaves as
evenly as possible between the first $r$ stars and give each
remaining star $\lceil(h+1)/r\rceil$ leaves. For $r>h+1$ give
every star one leaf. Every $r$ stars together have at least $h+1$
different right endpoints. A suppressible graph uses at most $h$
right endpoints by the extreme split zero. It cannot exhaust
$r$ stars, leaving a matching of size at least $d$. This is a
sharpness statement about bipartite graphs, not a realization of
the stars in a Ramsey extremizer.

## 4. What an actual tight matching forces

Suppose $m=d\ge1$. Every point of every minimum cover $B$ has
at least $h+1$ neighbours **outside** $B$, by assigning all edges
inside $B$ away from that point in the proof above. Moreover every
minimum cover lies on just one shore.

Indeed put the same row $(U\cup V)-B$ on $k+|K|+1$ sites, again
adding $ox$. If $B$ meets both shores, then with one missing pivot
only that pivot's blockers need clearing, at cost at most $m-1$.
With two missing pivots the cost is at most $m$. In either case
we can pay for $h+2-m=k+|K|+1$ sites, which is impossible.
A pure cover must be exactly the nonisolates of its shore by
minimality. If both shores give minimum covers, $m\le h+1$ and
the private-neighbour bound force $m=h+1$ and a complete
bipartite graph on the two active shores.

There is a **simultaneous witness** for each pure minimum cover.
Say $B\subseteq U$. Install the same $k+|K|+1$ copies as above.
The output has order $L(C)+1$, so has a safe selection of size
$C+1$. This uses a site. If $o$ is present, restoring $x$ costs
nothing. If both are absent, restoring both costs at most $m$.
Either case is impossible by the previous count (in the first
case use $m\ge1$). Thus $x$ is present and $o$ absent. Equality
now forces all the sites to occur, and clearing $o$ costs exactly
$m$ in the old selection. Every point of $B$ is selected, and
each has a private blocker at $o$ in that same selection, either
its bare contact or a triangle with the other link vertex outside
$B$. Otherwise a proper subset of $B$ would suffice. Restoring
$o$ after dropping $B$ gives an actual set through both pivots
of size $C-h$. The old selection before the exchange has size
$C-k-|K|$. At zero slack and no preliminary deletion it is a
maximum. We have not identified witnesses for distinct covers.

### Equality for a partial list

Suppose a nonempty list of distinct splits after $K,D$ has
size $k+|K|+|D|$. Fix **any** witnessing covers and install
these sites as in section 1. The resulting graph attains $L(C)$.
Every site belongs to a safe $C$-set there. Indeed if a vertex
were absent from all such sets, adding an independent twin
would preserve the cap since every selection using both projects
to a set through that vertex with one fewer point.

Every safe $C$-set using a site has a consecutive block of indices
$[a,b]$, includes exactly one pivot and yields a safe $(C-h)$-set
through both pivots in the original graph. This is equality in
the exchange of section 1. If $o$ is present, no left deletion
is needed, so $a=0$. If $x$ is present, $b=h$. Consequently a
list reaching order equality **cannot have an isolated interior
run**: every run must reach zero or $h$, even when its covers
are chosen independently. The statement concerns the installed
list, not a simultaneous maximum containing every site.

If the original graph also attains $L(C)$ with minimum marks
and both pivot neighbourhoods are independent, equality requires
every vertex deleted in $K\cup D$ to be unmarked. In this case all
crossing edges were required by the isolation test. Every site
row is independent, all added edges are bare, and deleting any
marked vertex strictly decreases marks at unchanged order.
Thus in this case a tight suppression with a minimum residual
cover containing a marked vertex also gives descent.

## 5. Simultaneous suppression for an arbitrary seed and label pool

Here is a joint version with the hypotheses of
[DeficitRoutes, §1](DeficitRoutes.md). Fix a nonempty safe seed $Y$,
anchor $o\in Y$, independent labels $P$ outside and anticomplete
to $Y$, and preliminary deletion $K$ away from both. Let
$L=N(Y)-Y-K$ be the external seed neighbourhood. Require $L$
originally safe with bare seed neighbours and external tips of
internal seed edges isolated in it. For every $B\subseteq P$
assume all original safe selections through $Y\cup B$ avoiding $K$
have size at most
$$
                         C-a-\sum_{i\in B}h_i
$$
for nonnegative integers $a,h_i$. No independence of these tests
or of their maximizing selections is needed.

Choose active labels $I\subseteq P$ and representatives $D\subseteq I$.
Set $q_i=h_i+1_{i\in D}$ for $i\in I$ and omit zero quotas from $I$.
Pay once for the set $W$ consisting of

* points of $L$ seeing any active label,
* surviving common neighbours of any two different representatives.

All these points are outside $K\cup Y\cup P$. On the remaining
left shore $L-W$ and each right shore $V_i=N(i)-(K\cup W)$
form a projected graph $F_i$ as in section 1, now also listing
edges violating isolation of the required seed tips. All the
records still cross. The right shores may overlap except for two
representatives. For each $i$ suppress any $Q_i\subseteq F_i$
having all splits at budget $q_i-1$. On the common left shore
and union of the right shores put
$$
                 E_*=\bigcup_{i\in I}(E(F_i)-E(Q_i)).
$$
A physical edge remains if any one of its tests retains it. Then
$$
 \boxed{\qquad
          a+\sum_{i\in I}q_i\le k+|K|+|W|+\nu(E_*).
       \qquad}                                                     \tag{5}
$$

**Proof.** Pay a minimum vertex cover of $E_*$ in addition to
$K,W$. Use one site per split $j=0,\ldots,q_i-1$ for each active
label. The row is the surviving seed and label neighbourhoods
minus the two parts of its chosen cover of the surviving $Q_i$.
Join the anchor to every representative. Every site of a
representative also sees all **other** representatives. Add
$a$ sites seeing only the surviving seed neighbourhood. The sites
are independent. The anchor edges are bare. Extra representative
contacts are bare since the surviving representative neighbourhoods
are disjoint from one another and from the seed row. All other
row contacts satisfy the same safety and isolation tests as
before. In particular no new tip appears on an originally bare
edge, and there is no four-clique.

Given a safe selection using sites, let $B$ be the labels whose
sites occur. For each $i\in B$ write $l_i,r_i$ for the least and
greatest selected splits and $s_i$ for their selected count. If
$B$ is nonempty clear the seed using a least-split site, at cost
at most $\min_{i\in B}l_i$. For each label use a greatest-split
site, at cost at most $q_i-1-r_i$. In particular the total
clearance cost is at most
$$
       \sum_{i\in B}(l_i+q_i-1-r_i)\le\sum_{i\in B}(q_i-s_i).
$$
If $B$ is empty the full seed row costs zero. These clearances
work together. Singleton seed obstructions include the tips of
internal seed edges and there are no mixed cliques involving a
label and another requested vertex. Filling $Y\cup B$ adds at
least $|B\cap D|$ points: two or more active representatives
exclude one another by the site contacts, and for one the anchor
edge suffices. The joint deficit pays $\sum_{i\in B}h_i+a$.
This covers all sites and proves (5) by counting vertices.

For pairwise disjoint right shores, (5) also gives a simultaneous
path conclusion. Fix the suppressions and deletions $K,W$ for
the entire pool. Send one unit per path from a seed neighbour
to a right point along an unsuppressed edge and then to its
label, with unit capacity on each internal vertex and capacity
$q_i$ per label. The number of unfilled quotas is at most
$k+|K|+|W|-a$. Indeed for each subset of labels (5) applies
using the same preliminary deletions, absorbing $W$ into $K$.
The shortage is the maximum over subsets of their total quota
minus the matching size on the corresponding union. To see this
take a source adjacent to the left points, infinite capacity on
crossing arcs and from right points to their unique label, and
label-to-sink capacities $q_i$. For fixed sink-side labels a
cut pays all source-side quotas and a minimum vertex cover on
the sink-side union. Integral flow gives the claim. With overlapping
right shores the physical matching bill in (5) remains valid,
without inferring this labelled flow formula.

## 6. A joint gain missed by every separate suppression

Modify the final family of [DeficitRoutes](DeficitRoutes.md).
For any $h\ge1$ use a root $o$ and two labels $x,z$, each with
a private leaf. For each label $i$ use $h$ paths of length five
from $o$ to $i$ with separate fresh interiors. Also use $2h+2$
disjoint triples $g_j,u_j,v_j$ with edges
$$
                  og_j,\quad g_j u_j,\quad g_j v_j,\quad
                  u_j x,\quad v_j z .
$$
Give each triple point a private leaf. These are all edges.
The graph is triangle-free. Its rank is $C=3+4h+3(2h+2)$.
Use the pendant pairs and the bound two on each long interior.
These bounds are attained with no hubs and all leaves, and
through $o$ and any subset of labels the exact loss is $h$ per
selected label. Indeed both ends on a long path leave just its
two adjacent middle points, and with at most one end selected
two interior points are available. Triple points can always be
replaced by their leaves.

Use both labels as representatives, with quotas $h+1$.
The earlier joint path test passes by assigning disjoint halves
of the triples to the two labels. For either label the crossing
graph is a matching of size $2h+2$. Any suppressible subgraph
uses at most $h$ of its edges, so every separate test (3) passes.
But suppress the **same** first $h$ triple indices on both
sides. The remaining union has a cover of size $h+2$ consisting
of the other $g_j$. Section 5 adds $2h+2$ sites after this
deletion, gaining $h$ vertices at unchanged cap. This family
is below Ramsey order. It separates the tests and makes no
claim that other operations must stall.

## 7. Limit

These are order gains whenever the displayed necessary conditions
fail. The sharp star family shows how an expensive crossing graph
can pass *every* suppression test on a pair. It does not supply
the actual tight witnesses or the simultaneous seed conditions
of a first failure. The remaining question is whether those can
all coexist, or another request must gain. A large comparative
payment has still to be converted into suitable conditional
deficits before applying this test.

[Checks](split_completion.py) compare the two optimizations,
the sharp bound and simultaneous installations.
