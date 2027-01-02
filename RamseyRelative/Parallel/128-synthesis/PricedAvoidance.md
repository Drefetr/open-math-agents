# Sharing omitted contacts across simultaneous returns

At safe cap $C$ take maximum order $L(C)>M(C)$, then minimize
the number of vertices in triangles, then the number of edges
in triangles. Call these vertices and edges marked. Use this
one four-clique-free graph $G$ throughout. Safety excludes
triangles and edges without tips. This refines the objective of
[MarkedVertexReturns](MarkedVertexReturns.md). We do not assume
the different optimizing profile of [TopComponents](TopComponents.md).

The main result is (3). An independent set of $p$ contacts
lets **every** one of $p$ sites omit $p-1$ contacts. Even
when no such set exists, each internal link edge of a chosen
$p$-set costs at most one extra incidence across the entire
installation.

## 1. Spending saved marks on the last row

Remove an independent set $P$ of $p>0$ marked labels, leaving
$W$. Keep $G[W]$ and install $p$ mutually nonadjacent sites
with originally safe rows in $W$. Write $c(S)$ for the number
of nonisolates of $G[S]$ and $g_i$ for the original marked
degree of label $i$. A selection passes $S$ when it misses
the isolates and contains no edge of $G[S]$.

There is no four-clique. New tips on exterior edges only
support originally marked edges. Hence output-safe exterior
selections are originally safe, and no exterior vertex becomes
newly marked. The number of marked vertices cannot increase,
and falls if any row is independent. The marked edge count
changes by at most
$$
                \sum_{\rm sites} c(S)-\sum_{i\in P}g_i.       \tag{1}
$$
Indeed a site contact is marked exactly at a row nonisolate.
Possible losses of exterior supports only help this bound.

Suppose the first $p-1$ rows guarantee a net return of at
least $j+1$ labels after drops whenever an originally safe
exterior selection passes $j>0$ of them, as in
[RecursiveCredits](RecursiveCredits.md). Put
$b=\sum g_i-\sum_{i=1}^{p-1}c(R_i)$. For **every** safe
last row $S$ with $c(S)<b$, or with $c(S)=0$, some original
maximum $T\subseteq W$ passes $S$ and retains all its edge
supports in the output.

Indeed the lexicographic objective forces a safe excess.
The first rows cannot participate since their return would
pay for the last site too. Hence the excess uses only that
site and $C$ exterior points. In particular, if $I$ is the
set of isolates of $S$, $B_U$ the bare neighbours of
$U\subseteq P$, and $F_U$ the union of the original label
links on $W$, then
$$
 |B_U-I|+\tau\big(F_U[W-(B_U\cup I)]-E(G[S])\big)\ge |U|.      \tag{2}
$$
Here $\tau$ denotes vertex cover number. Drop the indicated
bare neighbours and cover from $T$. All remaining blockers
are absent since $T$ passes $S$, so all of $U$ can return.
The same $T$ works for all $U$ at this fixed installation.

## 2. One designated contact per site

Suppose $R=N(P)$ is safe and all bare neighbours of labels
are isolated in $G[R]$. Write $L$ for the graph on the
nonisolates of $G[R]$, $l=|L|$, and $F=F_P[V(L)]$.
Its vertex set is the union of the marked neighbourhoods
of the labels. Indeed a marked contact has its tip in $R$,
and every bare contact is isolated. Count missing incidences
by $d=pl-\sum g_i$. We have $l\ge p$ by
[the odd-cycle bound](MarkedVertexReturns.md#2-joint-blocker-costs-and-odd-cycles).

**Theorem.** For every $p$-set $Z\subseteq V(L)$,
$$
              \boxed{d\ge p(p-1)-e(F[Z]).}                      \tag{3}
$$
Orient $F[Z]$ arbitrarily. For each $z\in Z$ use one site
with row
$$
            R_z=(R-Z)\cup\{z\}\cup N^+_{F[Z]}(z).
$$
For a selection using the sites indexed by nonempty $J$,
drop its exterior points in $Z-J$. Every bare neighbour
is excluded by every passing row. Every link edge outside
$Z$ is tested in every row. An edge from $J$ to $R-Z$ is
tested by its designated site, and an edge within $J$ by
its tail. Thus all $p$ original labels can return after
at most $p-|J|$ drops. This proves the cap bound for all
selections, including the case of no sites by exterior safety.

The rows have total cost at most $p(l-p+1)+e(F[Z])$.
Now (1) proves (3). In fact every row must be nonindependent,
and every additional isolate among the retained points of $L$
adds one to the right side of (3), for every orientation.

Since $F$ is triangle-free, $e(F[Z])\le p^2/4$ by summing
the endpoint degree bound over edges and applying Cauchy.
For $l>M(p-1)$ the full $p(p-1)$ price follows by Ramsey.
Equivalently if $0\le d<p(p-1)$, every $p$-set must span
at least $p(p-1)-d$ actual label-link edges. An exterior
edge supported only elsewhere cannot pay this charge.

## 3. Comparison with separate return guarantees

For $0\le k<p$ let $\beta_k$ be the minimum order of the
union of nonbipartite components of $L-D$ over $|D|\le k$.
One site of cost $\beta_k$ can guarantee $p-k$ net returns.
Keep the original isolates, the surviving nonbipartite
components and one shore of each bipartite component, including
isolates. Passing excludes the chosen shores and tests every
edge of the retained components. Drop $D$ and return $P$.
This is the component construction of
[MarkedRequests §3](MarkedRequests.md).

One such site per $k$ suffices since any $j$ selected sites
include one with $k\le p-j$. More generally use the oriented
construction on $r$ points for $r$ sites and component rows
for $k=r,\ldots,p-1$. If $s>0$ oriented sites participate,
at most $r-s$ drops suffice, paying for all selected sites.
Otherwise the previous argument applies. Thus for $1\le r\le p$
and $|Z|=r$,
$$
 d\ge r(r-1)-e(F[Z])+\sum_{k=r}^{p-1}(l-\beta_k).              \tag{4}
$$

**Separation.** Take odd $p\ge5$, $m=(p-1)/2$, and a
pentagon with independent classes of size $p$ completely
joined along its edges. Add $p$ independent labels, each
seeing four whole classes and a cyclic interval of $m$ points
in the remaining class, one start per label. This graph is
four-clique-free. All edges are marked, and the exterior is
safe of order $5p$. A selection with a label takes at most
$2p$ points in the four full classes by pairing consecutive
classes, so even with the remaining class and labels it has
size at most $4p$.

For any $u$ labels their row has exceptional class size
$q\ge\min(p,m+u-1)$, since enlarging a nonempty cyclic set
of starts by one forward step adds at least one point until
full. Thus $q\ge u$, and deleting $k<u$ leaves a connected
nonbipartite graph. The separate component price is
$\binom u2$, met by $u(q-m)$ missing incidences for every
subgroup. In contrast take all labels and designate the
exceptional class. Formula (3) fails by $p(m-1)$. The new
sites each see just one exceptional point and the four full
classes. All exterior edges retain tips. This saves exactly
$p(m-1)$ marked edges at unchanged order and cap.

This control tests the component bound, without claiming
optimality over all individual row designs. It is below
Ramsey order. The open step is to force a group violating
the joint price or a last row contradicting (2) in an actual
extremizer. The argument supplies neither universal existence
nor an identification of differently optimized hubs.

[Finite checks](priced_avoidance.py).
