# Turning forced returns into an extra vertex

A forced point can serve as a bare contact of a new vertex even
when it is far outside the old link. We use the edge template of
[CandidateReset](CandidateReset.md) on conclusions of
[ForcedLinkReturns](ForcedLinkReturns.md). A weighted selection
in successive anticomplete regions prices the demands still
unpaid, with both new vertices competing for the same contacts.

The control in §3 has a sharp chromatic threshold for these rows.
Its minimum transversal on the candidate pool can be arbitrarily
large on **both** sides of the threshold.

## 1. One graph and two rows

Take a four-clique-free graph $G$ of safe cap $C$. Safety excludes
triangles and edges without a common neighbour. Delete just $p$.
In $H=G-p$ one may install any collection of new contacts all
bare in the final $H^+$. This preserves four-clique-freeness and
every safe set of $H^+$ is safe in $G$.

Fix any pool $U\subseteq V(H)$. Take demands $D_i\subseteq U$
such that every safe $C$-set of $H^+$ contains at least one
whole demand. For instance start at every original bare neighbour
or opposite triangle edge of $p$, close by rule (1) of
[ForcedLinkReturns](ForcedLinkReturns.md) allowing conclusions
anywhere in $H$, discard impossible seeds, then intersect each
conclusion set with $U$. Indeed every such maximum blocks $p$
in $G$, and a missing forced point could be added in $G$.
Alternatively use intersections of actual maxima at each seed.
A surviving empty demand cannot be hit.

**Order test.** Two disjoint independent sets in $H^+[U]$ each
meeting every demand give a graph of order $|G|+1$ and cap at
most $C$. Install an edge on two fresh vertices and give each
its own set as its entire exterior neighbourhood. Independence
and disjointness make every new edge bare, so old supports do
not change. A safe set takes at most one fresh vertex, and a
size-$C$ exterior selection forbids both. This proves the test.
For the inclusion-minimal traces on $U$ of the actual maxima
the criterion is exact for this bare template. With only one
row one gets equal-order strict mark descent if $p$ was marked,
by installing just one fresh vertex. The two-row contradiction
at $|G|=L(C)$ needs no mark tie.

## 2. Paying remaining demands by weight

Use pairwise anticomplete disjoint regions $U_j$ in $H^+[U]$
inducing triangle-free graphs. Regions may omit points. Form
$B_j$ on two copies of the region, keeping edges in each copy
and matching corresponding points. This graph is triangle-free.
Its independent sets give simultaneously valid contributions to
the two rows, and different regions can be combined freely.

Use simultaneous independent-set marginal lower bounds $\rho_z$
on each $B_j$. For example use $1/(1+\deg z)$ by random local
minima or the [local Shearer bound, Theorem 1.2](https://arxiv.org/pdf/2501.00567)
of Martinsson and Steiner as in [PooledJoins §5](PooledJoins.md),
giving $\kappa\log(2+\deg z)/(1+\deg z)$ for an absolute
$\kappa>0$. Degrees include the matching edge. A weighted bound
for all nonnegative weights suffices throughout.

A request $r=(i,c)$ asks row $c$ to meet $D_i$. Give it any
credit $a_{jr}$ obtained by summing $\rho_z$ on a clique of
eligible points $(x,c)$ with $x\in D_i\cap U_j$, allowing an
empty clique. A vertex or an adjacent pair works. Then at
maximum order necessarily
$$
             \boxed{\displaystyle
             \sum_r\prod_j(1-a_{jr})\ \ge\ 1.}                 \tag{1}
$$

Indeed at stage $j$ give each unpaid request weight
$w_r=\prod_{t>j}(1-a_{tr})$. Add this weight to each vertex
of its chosen clique. For an independent set this counts each
credited request at most once, even when one contact pays many
requests. Weighted selection pays at least $\sum_r w_r a_{jr}$
over the unpaid requests. Remove **all** requests hit. The sum
of remaining weights is at most the pre-stage potential with
the factor $1-a_{jr}$ included. Iterating leaves at most the
left side of (1) requests, an integer count at the last step.
A strict reverse inequality therefore gives both rows. This
also works after any partial assignment by restricting to the
remaining legal points in each copy and the unpaid requests.

For $m$ demands, if each has a representative in $s$ regions
of maximum internal degree $D$, it suffices that
$s\kappa\log(D+3)/(D+2)>\log(2m)$. No independence between
events within a region is assumed. Large numbers of forced
points confined to a single region need not give this saving.

## 3. An exact obstruction on actual maxima

Let $A$ be any triangle-free graph without isolates and with
at least one edge. Use $h\ge0$ extra layers. Start with the
switch module of [PooledJoins §4](PooledJoins.md) on link
$A$, pivot $p$ and spare tip $w$. Recall the construction to
specify the maxima being used. Put $V_0=V(A)\cup\{w\}$,
$l=|V_0|+2$, $m=|E(A)|$. Both nonadjacent tips see all of $A$.
Each of $l$ levels has one option per edge of $A$. For each
internal node of a full binary tree on those options add a
switch edge whose ends see respectively the options of the
two child subtrees. There are no tree edges. Run private
length-three paths from option $e$ to each point of $V_0-e$.
All switch and path contacts are bare.

For a fixed safe base on $V_0\cup\{p\}$ each level adds
$$
         m(|V_0|-2)+m-1+
         {\bf1}\{\text{trace on }V_0\text{ lies in some }e\}.
$$
One interior per path is available unless both ends are taken.
Choosing $t>0$ options disables exactly $t-1$ switches at the
branch nodes of their pruned tree, yielding one bonus before
path losses. Taking no option attains baseline. With the bonus
the base contributes at most two, since $p$ cannot join an
edge. Without it the loss of $l$ dominates any base saving.
Thus with $p$ absent the optimal base traces are exactly the
edges, each still safe after deleting $p$ thanks to $w$.

Now take copies $A_j$ of $A$ for $1\le j\le h$, with vertices
$x_j$ over $x\in A$, and write $x_0=x$. Make $w$ see all the
copies. Give each $x_j$, $j>0$, a private leaf $b_{xj}$.
This finishes $G$. It is four-clique-free and its cap is
$$
                 C=l[m(|V_0|-2)+m]+2+h|V(A)|.
$$
Each private pair pays at most one and taking all leaves
attains the bound over an optimal edge trace.

In $G-p$ install **all** contacts $x_0 b_{xj}$. They are
jointly bare since $x_0$ misses $x_j$. Use the pool
$U=\bigcup_{j=0}^h V(A_j)$. For each seed $e=xy$ the least
maximum trace containing $e$ is exactly
$$
              D_e=\{x_j,y_j:0\le j\le h\}.                     \tag{2}
$$
Indeed both endpoint columns are forced by the private pairs.
This is also the first implication round for the copies of
the endpoints, since every triangle blocker there uses $w$,
excluded by $e$, and the leaf is excluded by its new contact.
Take precisely those two columns and the leaves of all other
columns, together with a fitting switch completion. This is
safe because $w$ supports all layer edges and is absent.
Thus (2) is attained separately for every edge in one fixed
installation. A transversal on $U$ has minimum size exactly
$\tau_{\rm vc}(A)$ by projecting to columns and lifting a
vertex cover. Even the original link alone may have no
independent transversal, as happens for every nonbipartite $A$.

**Exact threshold.** Two disjoint independent rows on $U$
exist if and only if
$$
                         \chi(A)\le h+2.                         \tag{3}
$$
Even one row projects to a vertex cover of $A$ which is a
union of $h+1$ independent sets. Its complement is independent,
proving necessity. For sufficiency label the colour classes
$0,\ldots,h+1$, allowing empty classes. In layer $j$ take
class $j$ for the first row and $j+1$ for the second.
Each misses at most one entire class in projection, so both
hit every edge and never use the same physical vertex.
Consequently the positive side increases order by one even
at unbounded transversal cost. On the negative side even
one independent row on this pool fails on actual maxima.

The construction also allows arbitrary triangle-free graphs
on the individual extra layers in place of copies. Formula
(2) and the weighted test persist, while the colouring proof
of (3) uses identical layers. The controls have private paths
and make no claim of extremality. They isolate a limitation
of inferring compatible rows from multiplicity alone. What
remains open is to force sufficient compatible regions or
some other order gain at maximum order.

[Checks](twin_rows.py) test physical supports, trace attainment,
the row threshold and weighted selection.
