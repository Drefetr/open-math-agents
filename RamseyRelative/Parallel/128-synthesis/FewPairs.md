# Few compatible pairs after a common deletion

For disjoint groups, the dense alternative of
[SeparateTemplates §3](SeparateTemplates.md#3-a-dense-obstruction-after-every-common-deletion)
can be sharpened considerably. If the available order budget is
linear in the number of groups, **almost every pair** must already
conflict. Triple conflicts alone cannot explain resistance.
After discarding any fixed positive fraction one can leave only
boundedly many compatible partners per remaining index. Even a
different repair for every pair is allowed.

A second application needs no prescribed paid groups. On vertices
at mutual distance at least three in a maximum-order graph, each
pair needs a length-three path with a bare edge or a crossing
triangle giving two such paths (the latter paths need have no bare
edge). Unique paths have rigid ends and disjoint interiors across
the entire family. We give versions with a deletion budget.

## 1. A site per compatible pair

Use an old four-clique-free graph $H$ with fixed safety tests (bare
edges and triangles), positive integer weights $w$, cap $C$, and
a common deletion $Y$. Write $W=w(V(H)-Y)$. Use $t$ indices with
a set $A(S)$ of available indices for each safe $S$ disjoint from
$Y$, such that
$$
                         w(S)+|A(S)|\le C.                         \tag{1}
$$
A request $D$ has a row $J\subseteq V(H)-Y$ safe in $H$.
It certifies $D$ if every such $S$ avoiding the isolates of $H[J]$
and containing no edge of $H[J]$ has $D\subseteq A(S)$.

Suppose the singleton requests all have rows and let $D_*$ be
the graph of available two-index requests with certifying rows.
For disjoint requests require disjoint rows, for example by
restricting contacts to disjoint bundles indexed by the requested
indices. Choices for intersecting requests need not agree.
In this statement a choice for each pair is fixed, and the
disjointness condition applies also to the singleton rows.

Let $F\subseteq D_*$ be any bipartite graph without a four-cycle.
Then we can attain at cap $C$ the order
$$
                           W+t+e(F).                               \tag{2}
$$
In particular with $L(C)$ the maximum possible order,
$K=L(C)-W-t$ is nonnegative and $e(F)\le K$.

Here are the details linking the [ordered operation](CyclicSites.md)
to rows that need not be independent. Start the **abstract**
triangle-free template with one isolated site per index, requesting
that singleton. In blocks by left endpoint process the edges $ij$
of $F$. Join the two singleton sites and add a site requesting
$\{i,j\}$ adjacent to their old open neighbourhoods.

The singleton sites are at distance at least four before the step.
Indeed each template adjacency allows a step along a processed
edge between the two request sets, inherited from an earlier
adjacency for a new site. A path of length at most three would
give a walk of length at most five, using processed edges also
within the intermediate pairs. Bipartiteness and no four-cycle
force a simple path of length five, say $i,a,b,c,f,j$. Both
intermediate sites must be pairs, created at $ab$ and $cf$.
The adjacency from $i$ to the first pair requires $ia$ processed
before $ab$, impossible since the block of $b$ precedes the
current block of $i$. This also proves triangle-freeness by
induction. Adjacent requests are disjoint. Indeed a prior neighbour
of $i$ cannot request $i$ by induction, or $j$ since this would
give a processed walk of length at most two from $i$ to $j$.

Every independent selection of sites requests at least its size
in distinct indices. Reverse the steps. If a new pair site occurs,
replace it by a missing singleton endpoint, which is available
because its old neighbourhood was excluded. Otherwise just undo
the step. The requested union never increases.

Now, **after** building the template, install the rows on the full
independent classes of $H-Y$ of sizes $w_v$. Adjacent sites have
disjoint rows, so template edges are bare. No site creates a
four-clique or supports an edge bare in $H$. A selected site
enforces its row test on the projected old selection. Thus (1)
pays for the independent sites by the distinct-index bound. This
argument never requires a new site's physical row to equal the
union of the two singleton rows.

### Application to simultaneous payments

For [SeparateTemplates (1)](SeparateTemplates.md) take the missed
groups as available indices. Drop tests meeting $Y$ as there.
For disjoint remaining supports use as compatible pairs all
allowed two-group blocks, with the union row. With $k$ initial
deletions from maximum order, $p$ extra copies and $h$ free units
one may also adjoin a disjoint triangle-free extremizer of cap
$h$, by applying (2) at cap $C-h$ before that addition. Thus the
budget for pair edges is
$$
                       K=k-p+w(Y)-t-M(h).                          \tag{3}
$$
Here $M$ denotes triangle-free Ramsey order. If only a sublist
has disjoint supports, the other groups can each use a separate
isolated site with their own row. Count **all** groups in $t$
in (3) and apply the pair bound to the sublist. Indeed the other
sites charge different indices, even when their contacts overlap.
For the special case $h=0$, $Y$ empty, unit weights and $k=t$,
even one compatible pair gains order.

## 2. A bound on every subgraph

Let $D$ be any subgraph of the compatible graph, of maximum
degree $\Delta\ge1$. If all bipartite four-cycle-free subgraphs
have at most $K$ edges then
$$
                         e(D)\le16K\sqrt{\Delta}.                  \tag{4}
$$

Take a cut retaining at least half the edges. Choose a power of
two $q$ with $2\sqrt{\Delta}\le q<4\sqrt{\Delta}$. Use the field
of order $q$ (the roots of $X^q-X$ in its splitting field over
the binary field are distinct and closed under field operations).
Map each left vertex independently and uniformly to a point in
the affine plane, each right vertex to a line $y=ax+b$ with
uniform independent parameters. Keep incidences only. Additionally
discard an edge if another cut neighbour of either end has the
same image as the opposite end. Conditional on the endpoint
images, the latter veto has probability at most
$2(\Delta-1)/q^2\le1/2$. Incidence has probability $1/q$.
Any surviving four-cycle would use two distinct points on two
distinct common lines. Thus $K\ge e(D)/(4q)$, proving (4).

For any integer $b\ge1$ take a maximal edge subgraph with
degrees at most $b$. At most $32K/\sqrt b$ vertices reach the
bound by (4). Every omitted edge touches one of them. Deleting
those vertices leaves maximum degree at most $b$. In particular
on $s$ indices with $K\le As$,

* there are at most $16As^{3/2}$ compatible pairs,
* discarding at most $\epsilon s$ indices leaves compatible
  degree at most $\max(1,\lceil(32A/\epsilon)^2\rceil)$,
* a linear number of indices are pairwise incompatible by greedy
  independence on the remainder.

These hold afresh after **every** common payment with that budget.
The discarded indices can depend on the payment.

For comparison, in the tree control of SeparateTemplates take the
conflict graph to be two disjoint cliques of equal size $q^2$.
Any allowed block has size at most two. Partitioning yields at
most $3q^2$ sites, using $M(2)=5$ (the pentagon and the elementary
six-vertex Ramsey bound). Across the cliques all pairs work, so
the same affine incidence graph gives $2q^2+q^3$ sites for prime
powers $q$. As before, deleting roots escapes the fixed menus.

## 3. Actual neighbourhoods, with choices local to each pair

Let $G$ have maximum order $L(C)$ at safe cap $C$, and let
$R$ be the remainder after any $k$ deletions. Use its intrinsic
conflicts. Take $t$ pivots $I$ at pairwise distance at least
three in $R$. Their neighbourhoods are disjoint. Optionally
delete another set $Y$ outside $I$. Apply §1 to the exterior
$R-I$ **with conflicts frozen in $R$**. Specifically use safe
$S$ in $R$ outside $I\cup Y$ and
$$
                  A(S)=\{i\in I:S+i\text{ is safe in }R\}.
$$
Independence of $I$ gives (1) at unit weights. The old graph
installed is $R-(I\cup Y)$. Every original bare edge in $R$
stays bare, so every projected old selection is safe in $R$,
which is all the proof needs. The budget is $K=k+|Y|$.

Here is a menu for deciding pair compatibility. At each end keep
all its bare neighbours. For every component with edges of its
link keep it whole, or if bipartite keep either one shore. These
are the [shore choices](ShoreCopies.md). Drop points of $Y$.
In the resulting union require safety in $R$ and isolation of
each surviving bare neighbour and each surviving point of a
chosen single shore. Indeed an opposite pair at a pivot either
lost a vertex to $Y$, remains a tested pair, or has a kept
endpoint forced absent by isolation. Singletons can always use
the full neighbourhood minus $Y$. The two choices for one pair
need have no relation to choices at another pair using the same
pivot. Thus (4) applies to **all** pairs admitting such a choice.

For $k+|Y|=O(t)$, all but $O(t^{3/2})$ pairs resist every
choice. Taking both links whole, each resistant pair requires
at least one of the following in $R$ outside $Y$:

* a three-edge path with at least one edge bare in $R$,
* a triangle crossing the two neighbourhoods, giving two
  three-edge paths with a common first or last contact.

In particular at $k=0$ every distance-three pair in $G$ has one
of these certificates (use just two pivots). If the three-edge
path is unique, it has a bare edge. Each end contact is either
bare at its pivot or belongs to a **nonbipartite** link component.
Otherwise choose the shore omitting that contact. No other
crossing edge exists and the pair works.

## 4. Simultaneous distinctness for fragile pairs

Still use $R,I$ before the optional deletion. For each pair under
discussion suppose deleting one specified contact suffices for a
choice in §3. Call this a repair point. In particular either
interior point of a unique three-edge path works. A pair already
compatible can instead be given the empty repair list.

For **any** bipartite four-cycle-free set $F$ of requested pairs,
the union of the chosen repair points has size at least
$e(F)-k$. Indeed take that union as $Y$. Further deletions
preserve the chosen rows by restriction, with all tests frozen
in $R$. Apply (2). The same argument works with arbitrary sets
of repair points sufficient together per pair.

**Disjoint projected contacts.** For each edge of such an $F$
choose any two shore prescriptions from §3 before deleting points.
List the crossing edges that are bare or touch a required isolate.
Also project each triangle crossing the two chosen rows onto
either of its crossing edges, independently. Pool the listed
and projected edges without multiplicity. This graph is bipartite
by the bipartition of $F$ and disjointness of the neighbourhoods.
A vertex cover repairs every chosen pair. In particular each
projected triangle loses an actual vertex, and deletion cannot
make a new test necessary since the safety constraints are frozen
in $R$. Thus by matching-cover duality it contains a matching of
size at least $e(F)-k$. These give internally disjoint paths
although they may repeat pivot pairs.

More generally draw a two-edge star whenever its two pairs
admit a common one-point repair in their respective neighbourhoods.
A maximal vertex-disjoint packing of such stars has size at most
$k$, by deleting their repair points and using their union as $F$.
After removal of at most $3k$ pivots no two remaining pairs can
share such a repair point, since disjoint pairs have disjoint
bundles. This works even when each pair admits many different
one-point repairs.

In particular, on the graph of pairs with a unique three-edge
path, remove at most $3k$ pivots. Then **all** those paths
between remaining pivots have pairwise disjoint interiors.
A shared interior point would repair both pairs.
For $k=0$ this gives simultaneous
disjointness without any removals. The conclusion concerns
unique paths only, and does not claim disjointness between
arbitrary pairs with many competing witnesses.

The proof does not force disjoint supports for the general paid
lists, or a large distance-separated pool with too few rigid
contacts. Those remain genuine restrictions on using the bound
for the comparison.

[Checks](few_pairs.py) exercise the template, clipping, projection
and path statements on finite examples. The general proof is on
paper.
