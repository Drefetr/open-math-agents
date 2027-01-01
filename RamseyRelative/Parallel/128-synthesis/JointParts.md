# Full recovery across groups of common tips

The common labels and the new sites can use **one** triangle-free
graph, including contacts between the two. With $p$ private extensions
of price at least $a$, this recovers all $pa$ sites in a growing
range of parameters. Common-tip conflicts can be complete inside
each group of $a$ old labels. Only conflicts between groups matter.

There is a family where the two separate graphs of
[SharedRamsey](SharedRamsey.md) cannot gain even one point,
including after physical deletions. On the same inputs, leaving
old contacts unchanged and using arbitrary site rows on the contact
domain gains at most $a$. Joint wiring gains $pa$, with $p$
unbounded. Section 4 specifies the comparison classes.

## 1. A finite triangle-free packing lemma

Take $t\ge2$ parts of size $a$. Forbid any cross pairs provided
each vertex has at most $a/4$ forbidden partners outside its part.
If
$$
          d=\frac{\sqrt a}{16t}\ \ge\ 1024\log(ta),               \tag{1}
$$
there is a triangle-free graph on all $ta$ points, with edges only
on permitted cross pairs and independence number exactly $a$.
For smaller parts one gets independence at most $a$ by padding.
The constants here are only convenient sufficient conditions.

**Proof.** Put $n=ta$. Keep each permitted pair independently
with probability $d/a$. We show the following two events hold
together with positive probability.

* Each vertex has at most $d/32$ edges inside its neighbourhood.
* Every set of $a+1$ vertices, with $r$ points outside its largest
  part in the set, spans more than $rd/8$ edges.

For the first event the degree is at most $2td$ except with
probability at most $\exp(-td/3)$ per point by binomial domination
and the Chernoff bound. Expose just the star of one vertex.
If its degree passes this test, the conditional mean of the
internal edge count is at most
$$
               (2td)^2 d/(2a)=d/128 .
$$
The binomial tail above $d/32$ is at most $(e/4)^{d/32}$.
Union bound over vertices. No simultaneous conditioning on the
other degrees is needed.

For the second event fix the set. Its complete cross-pair count
is at least $(a+1)r/2$ by summing cross degrees. Every forbidden
pair touches an outside point, so at most $ra/4$ are forbidden.
The mean is at least $rd/4$ and the lower-tail probability at most
$\exp(-rd/32)$. For a given $r\ge1$ there are at most $t n^{2r}$
choices, by naming a largest part, its $r-1$ omitted points and
the $r$ outsiders. Thus the total failure probability is at most
$$
 n\left(e^{-td/3}+(e/4)^{d/32}\right)
       +t\sum_{r\ge1} n^{2r}e^{-rd/32}<1
$$
by (1).

Delete every edge in a triangle. Each vertex loses at most $d/16$
incident edges, twice its original neighbourhood edge count.
Every edge of the tested set has an outside endpoint, so at most
$rd/16$ edges there disappear. Each such set retains an edge.
An entire part remains independent, proving equality.

In the notation of [RowHomomorphisms §2](RowHomomorphisms.md)
this also gives $A(K_t,a)=ta$ exactly under (1). The upper bound
counts the $t$ independent fibres. The forbidden-pair allowance
will let us preserve old labels in the same construction.

## 2. Applying the lemma to an opening

Let $K$ be four-clique-free at intrinsic safe cap at most $c$.
Safety excludes triangles and bare edges. Put
$$
 f(U)=c-\max\{|T|:T\text{ safe in }K,\ T\cap U=\varnothing\}.
$$
Keep all tips in $K$ for this test. Let $X$ be independent.
Take $p$ pairwise disjoint independent sets $P_i$ outside $N_K[X]$
with $f(X\cup P_i)\ge a$ for each $i$. These sets need not be
anticomplete to one another.

Partition $X$ into $k$ groups of size at most $a$, use $t=k+p$
in (1), and choose **any** common deletion $Y$. Keep the partition
on surviving labels. For $x\in X-Y$ count other surviving labels
outside its group with a common neighbour with $x$ in $K-Y$.
If every count is at most $a/4$, then
$$
                     L(c)\ge |K|+pa-|Y|,                         \tag{2}
$$
where $L(c)$ is the maximum order at safe cap $c$. In fact all
added edges are bare.

Use the $k$ old groups and $p$ new parts of $a$ sites each. On
these $t$ parts use Section 1, forbidding the counted pairs.
Install all its edges. Each site in new part $i$ also sees
$P_i-Y$. There are no other changes to $K-Y$.

To check triangles, the graph on labels and sites is triangle-free.
An exterior point seeing two labels cannot tip an installed edge by
the forbidden pairs. A point seeing two sites sees only one part.
A point seeing a site via $P_i$ has no label neighbour. Finally
the exterior neighbours of one site are independent. Thus no new
triangle occurs, no old bare edge gains a tip and four-clique
exclusion persists.

An output safe selection using no site is safe in $K$. Otherwise
the total number of selected labels and sites is at most $a$,
since all edges of the joint graph are bare. Drop these points.
The remainder is safe in $K$ and misses $X\cup P_i$ for any
represented new part $i$. This pays for the entire dropped set.
This is where the edges **between** old and new parts save the
second independence charge.

## 3. A necessary condition at Ramsey order

At the least failure $C$ use a maximum-order graph $G$, then
minimize marks. For $K=G-D$ at cap $C$ put $h=|D|$, reduced by
one if $D$ touches a mark. For any smaller-cap remainder or join
at $c<C$, put $h=M(c)-|K|$, where $M$ is triangle-free Ramsey
order. Both are upper bounds on the net gain in (2) by the mark
tie or smaller-cap comparison.

Write $m=pa-h>0$. Under the price and scale hypotheses, after
**every** deletion of fewer than $m$ points and **every**
partition of the surviving labels into $k$ groups of size at most
$a$, some label shares tips with more than $a/4$ surviving labels
outside its group. Indeed the construction uses only the surviving
partition. It requires no assignment of deleted labels.

For each original partition this forces more than $ma/4$
distinct cross-group pairs with common tips. Successively delete
one offending label, $m$ times. The pairs counted at each step
are new because their first endpoint disappears. There are also
at least $\lceil m/3\rceil$ vertex-disjoint triples consisting of
a cross-group pair and an actual common tip. The union of any
maximal packing hits all such triples and would otherwise be an
affordable deletion. These two counts need not use the same tips.

In particular if the graph joining labels with a common tip
breaks into components of size at most $a$ after a deletion of
cost below $m$, packing whole components into $k$ bins suffices.
One may use $k=\lceil 2|X|/a\rceil+1$ if (1) holds at that value:
fill bins in order, starting a new bin when necessary. Two
consecutive bins together then have more than $a$ points.
This eliminates dispersed components even when every pair in
each component has arbitrarily many supporting tips.

## 4. A strict separation with arbitrarily many common tips

Fix $p\ge2$, $k=p+1$, and any sufficiently large $a$ satisfying
(1) for $t=2p+1$. Use the subdivided contact-table realization of
[SharedRamsey §4](SharedRamsey.md) with independent domain
$D=X\sqcup P_1\sqcup\cdots\sqcup P_p$,
$|X|=ka$, $|P_i|=M(a)+2a$. The construction there works with
these arbitrary $p,a$. Its exact loss at trace $S\subseteq D$ is
$$
       d(S)=\max\{0,a-|S\cap X|-\min_i |S\cap P_i|\}.              \tag{3}
$$
For clarity the outside completion rank, up to an additive
constant, is $|D|-|S|-d(S)$. This is decreasing under inclusion
so its integer levels admit the binary switches with private
length-three paths of that proof. No two domain points have
a common neighbour at this stage. Each surviving trace keeps
its optimum under arbitrary domain deletions.

Partition $X$ into $k$ groups of size $a$. For each group add
$L\ge a$ independent tips, each seeing its whole group and a
private leaf. No other edges are added. The graph remains
triangle-free. Every trace optimum increases by exactly $kL$,
since one can take all leaves and at most one point per pendant
edge. Write $c$ for the new cap. Even deleting arbitrary tips
while keeping the leaves preserves every surviving trace optimum.
Now (3) still holds, $f(X\cup P_i)=a$, and the common-tip graph
is exactly $k$ disjoint cliques. Section 2 gains $pa$ with no
deletion.

Here are two comparisons on this same input. Allow preliminary
deletions of any domain points and any of the added tips. All
gains are net of deletions. The new sites form a triangle-free
graph with rows on the surviving domain disjoint across site
edges. Require all new edges bare. No claims concern deletions
elsewhere or unrestricted changes of old contacts.

**Keeping the old induced graph.** The net gain is at most $a$.
The empty trace pays for at most $a$ independent sites, so the
site count is at most $M(a)$. Assume fewer than $M(a)$ deletions.
Each row must meet every surviving maximum trace. It therefore
misses fewer than $a$ survivors in at least one private part:
otherwise take $a$ missed points per part and no labels. Each
private part still has at least $2a$ survivors. Assigning such
a part to each site gives a proper $p$-colouring, and hence at
most $pa$ sites. If at least $2a-1$ labels survive, every $a$
of them form a maximum trace. The site rows must intersect
pairwise on the labels, so there are at most $a$ sites. Otherwise
at least $(p-1)a+2$ deletions have been paid. The bound is attained
by $a$ independent sites seeing $X\cup P_1$.

**Separate graphs on labels and sites.** Allow arbitrary additional
bare edges among surviving labels, but now the sites see only
private points, as in the separate installation of SharedRamsey §1.
Even optimizing the two graphs, the net gain is at most zero.
The empty trace and all-private maxima still give the same site
count and colouring bounds. Write $r$ for the independence
number of the graph on surviving labels. Taking $\min(a,r)$
independent labels as the exact domain trace, (3) leaves room
for only $a-\min(a,r)$ independent sites. Indeed the old optimizer
on this trace remains safe and can accompany any independent
site set. If there is a gain then $r<a$ and there are at most
$p(a-r)$ sites. In each old group either all $L$ tips were
deleted or no new edge there can be bare. Thus at least $a-r$
deletions were paid in each group. This costs $k(a-r)>p(a-r)$,
a contradiction.

The comparison leaves room for other simultaneous methods and
does not put these controls at extremal order. The open step is
to force the priced private extensions and an affordable grouping
in a genuine first failure, or convert the surviving cross-group
contacts into another reduction.

[Checks](joint_parts.py) test the decoding with actual contacts
and common tips, as well as the two separate capacity bounds
on a small table. The growing-range packing lemma is a paper proof.
