# Equality in the split test forces an order on the matching

The [split completion](SplitCompletion.md) lower bound permits
a residual matching with arbitrarily many interchangeable edges.
That equality pattern is severely restricted by choosing the
extremizer more carefully. When a full installation replaces
singletons, the residual matched pairs have an order with at most
five incomparable blocks. With even one unmarked pivot there
is a **unique perfect matching**, ordered in layers of size at
most two. For marked pivots changes between ranks must be
supported by actual matchings in both links. We give a
quantitative version for deletions that cost twin pairs as well.

The argument uses the original cap throughout. A failure of a
witness test lets us move one site, or many sites simultaneously,
at the same order. It is important that the equality output need
not minimize the edge count.

## 1. Two permitted extremal choices

Let $G$ be four-clique-free of order $L(C)$, maximum among such
graphs with safe rank at most $C$. Safety excludes bare edges and
triangles. Two vertices with identical open neighbourhoods are
twins. They are nonadjacent. Use the potential
$$
                \Phi(G)=\sum_P\binom{|P|}{2}
$$
over the twin classes. We will use **one** of these choices at
a time.

* For arbitrary pivots, maximize $\Phi$ at this order as in
  [ClassLoads](ClassLoads.md). No minimum-mark assumption.
* For two unmarked pivots, we can instead minimize marked edges
  first, then maximize $\Phi$ among these minimizers. Unmarked
  means incident to no triangle. The operation below adds only
  bare edges in this case. Any order tie deleting a marked vertex
  already contradicts the first objective.

These are legitimate alternatives at the least failing cap.
Neither assumes the original choice minimizing bare edges after
marks.

Fix nonadjacent pivots $o,x$ in distinct twin classes and a nonnegative integer $h$.
Delete a set $D$ of **exactly $h+1$** other vertices including
all common neighbours. Suppose the original safe rank through both
pivots avoiding $D$ is at most $C-h$. Let $U,V$ be their surviving
neighbourhoods. Use the **full** bipartite crossing graph $F$
between $U,V$. Assume all splits are available: for every
$j=0,\ldots,h$ there is a cover $(A_j,B_j)$ with
$$
 A_j\subseteq U,\qquad B_j\subseteq V,\qquad
                  |A_j|\le j,\qquad |B_j|\le h-j .                 \tag{1}
$$
The budget spent on lost twin pairs is
$$
            b=\Phi(G)-\sum_P\binom{|P-D|}{2}.
$$
This is zero exactly for deletions consisting of singleton classes.
The classes in the sum are always taken **before** deletion.

## 2. Preserving the old classes

Take inclusion-minimal covers in (1), independently across indices.
All surviving members of an old twin class are on the same shore
or outside both. Any inclusion-minimal cover contains all or none
of the surviving class on a shore: if it omitted one member, all
their common neighbours would be covered. Hence none of these
choices splits a class.

Let $P_o,P_x$ be the surviving classes of the two pivots, meaning
the survivors of their original classes. The distinct-class
assumption is automatic at distance three. Join $P_o$ completely to $P_x$. All these new edges are
bare by disjointness of the surviving neighbourhoods. Install
sites of types $j$ seeing precisely
$$
                       J_j=(U-A_j)\cup(V-B_j)
$$
with no edges between sites. These rows contain no member of
either pivot class. They are originally safe because the two
parts are anticomplete and each is in one original neighbourhood.
Original bare neighbours of a pivot in the row are isolated there.
Thus the operation introduces no four-clique or tip on a surviving
original bare edge. In the second extremal choice all rows are
independent and even the new contacts are bare.

Start with one site of each type. The cap proof of SplitCompletion
still holds: any safe selection using sites with least and greatest
indices $a,c$ can restore the two original pivots by removing at
most $a+h-c$ old points, adding at least one missing pivot.
When a pivot is already present its cost is zero. The number of
sites is at most $c-a+1$. We always exchange in the original
graph on one old selection. All old twin pairs counted outside
$D$ survive. Thus in **any** cap-preserving redistribution of these
$h+1$ sites among the types, the twin pairs just among the sites
must number at most $b$. Otherwise we improve the chosen objective.

For example with $m=\nu(F)$, any minimum cover can be used for
$h+1-m$ indices by bipartite matching-cover duality, so
$$
                         \binom{h+1-m}{2}\le b.                   \tag{2}
$$
In particular $b=0$ forces $m=h$, and the extreme splits force
exactly $h$ nonisolated vertices on each side. Every admissible
cover in (1) now has its two sizes exactly $j,h-j$.

### Compressing a list when the pivot itself has twins

Filling a missing pivot can fill its entire surviving class. In
fact the joined classes cannot both be represented. After restoring
the two pivots in the original graph we can freely include all
their surviving twins by projection. Thus if both surviving classes
had size at least two we could add one extra copy of any site,
since the site count for extremes $a,c$ is then at most $c-a+2$.
This would exceed maximum order, regardless of $b$.

Let $p=|P_o|$, and write $h+1=tp+s$ with $0\le s<p$. Group
the ordered indices into $t$ blocks of size $p$ and one possible
final block of size $s$. Move every site to the **last** type
in its block. For selected extremes $a,c$, the site count is now
at most $c-a+1+\min(a,p-1)$. Only the block ending at $a$ can
supply extra indices from below $a$. If $o$ is absent, filling
its class repays at least $p$ points. If present, the left
allowance $a$ goes unspent and $x$ is missing. Both cases fit.
Consequently
$$
                    t\binom p2+\binom s2\le b .                   \tag{2a}
$$
The same holds for $|P_x|$ by reversal. In particular when $h>0$
and $b=0$ both pivots were singletons in the original graph.

## 3. Moving several sites without changing the cap

Here is a witness test that works even when $b>0$. Choose disjoint
integer intervals $[j-1,r]\subseteq[0,h]$ with $1\le j\le r$.
For each interval consider original blockers at $o$ surviving in
$U$: a bare neighbour singleton or the opposite pair of a triangle.
Keep only blockers meeting **each** of
$$
                        A_j,A_{j+1},\ldots,A_r .
$$
Suppose these blockers admit a transversal of size at most $j-1$
for each interval. Then
$$
                 \#\{\text{chosen intervals}\}\le b.              \tag{3}
$$
The reversed statement holds at $x$ by interchanging shores and
reversing all indices.

**Proof.** For every chosen interval move the site at $j-1$ to
a second copy of type $j$. The duplicated types alone supply one
new twin pair per move. To check the cap, consider a selection of
sites with extremes $a,c$. Within $[a,c]$ the transfers can increase
the total available by at most one: a net inflow requires the
move from $a-1$ to $a$. If at most $c-a+1$ are selected, the
old proof works.

Otherwise exactly $c-a+2$ are selected and every available
occurrence between the extremes is used. We have $a=j\ge1$ for
a move. If both pivots are missing, the second insertion pays
the extra site. If $o$ is present the unused left allowance
$a\ge1$ pays it. If $x$ is present and $c<h$ the unused right
allowance does the same. The only case left has $x$ present
and $c=h$. The selection then includes types $j$ through $r$
since the other intervals avoid this whole block. Any blocker at
$o$ present in the old part must meet every indicated $A_i$:
a retained singleton contact is bare and a retained pair would
make a triangle with that site. The transversal now saves one
deletion at $o$. This proves (3).

## 4. The entire order in the zero-loss case

Assume $b=0$. Match the $h$ active vertices on each shore,
writing $u_i v_i$ for the matched edges. In a minimum cover
exactly one endpoint of each is chosen. Put $i\preceq j$ if
$u_i v_j$ is a crossing edge and close transitively. Left index
sets of minimum covers are precisely the downsets of this
relation: choosing $u_j$ leaves $v_j$ uncovered, forcing every
predecessor's left endpoint. Conversely these implications cover
every edge.

At this point the relation could have cycles, even though all
sizes of downsets are possible. Contract the strongly connected
blocks, giving each its number of matched indices as weight.
Thus all integer weights from zero to $h$ occur among downsets.

### Realizing both directions

For a fixed choice of one cover at every rank there is a maximum
through site $j$ avoiding site $j-1$ for every $1\le j\le h$.
Otherwise replace site $j-1$ by an independent twin of site $j$.
An excess would have to use both copies, projecting to just such
a maximum. Deleting a site may strip tips but cannot invalidate
that projection: old bare edges stay bare, and any selected
triangle would lift. This transfer increases $\Phi$ since all
sites are singleton classes in the first installation. In the
minimum-mark version the sites are unmarked, so the transfer costs
no marks. The same argument works in reverse with $j+1$ forbidden.

By equality in the cap calculation, the maximum through $j$
avoiding $j-1$ uses exactly the suffix $[j,h]$. Indeed its
indices must be consecutive, exactly one pivot is missing,
and a run with $o$ present must start at zero since otherwise
the positive left allowance is unspent. A run with $x$ present
must end at $h$. Thus this suffix has $x$ present and $o$
absent. Its old selection must require exactly $j$ removals
to restore $o$, and all its blockers meet **every** $A_i$,
$i\ge j$. In reverse we get the prefix $[0,j]$ and right
blocker cost $h-j$ whenever $j<h$. After the exchange these
are actual safe $(C-h)$-sets through both original pivots.
No common selection between the two directions is claimed.

In particular take **any** two downsets $S,T$ of different
weights, viewed as sets of matched indices, with $|S|<|T|$.
Use both in the cover list. Then in each of the two original
links there is a matching
$$
                     S-T\ \longrightarrow\ T-S                    \tag{4}
$$
saturating the first difference. On the left use the suffix
starting at $|S|$ (nothing to prove for empty difference).
Pay the common indices $S\cap T$. Every remaining blocker meets
both differences, so is an actual link edge across them, with
both ends in the same old selection. A matching smaller than
$|S-T|$ would give a cheaper deletion by bipartite cover duality.
On the right use the prefix ending at $|T|$ and the complementary
right sets. Again a nonempty first difference ensures this
prefix exists. In particular (4) involves no inferred triangle
from a projected pair.

### One unmarked pivot

If one pivot is unmarked its link is edgeless, so $S\subset T$
whenever $|S|<|T|$. Choose one downset at each rank. They form
a chain adding one matched index at a time. This rules out any
nonsingleton strongly connected block. It also proves uniqueness
of the perfect matching: a different one would give a directed
cycle on matched indices by following an alternating cycle.

Every index is incomparable with at most one other. Otherwise
take its strict predecessors and add just the index for $S$.
For $T$ instead add the first two incomparable indices in any
linear extension of their induced order. This is a downset
since all their other predecessors are strict predecessors of
the given index. The two ranks contradict nesting. Thus the
order is a sequence of singleton or two-element layers, all
earlier layers preceding all later ones. In fact a point outside
an incomparable pair must be on the same side of both by
transitivity. Each pair of consecutive layers needs all the
forward crossing edges between them since no intermediate
point can realize these relations.

### Two marked pivots

For any antichain of blocks take $P$ to be the union of their
strict predecessors, excluding the antichain. Every subset of
its blocks may be added to $P$. Three disjoint nonempty subsets
of the antichain cannot have three distinct total weights. If
they did, choose the corresponding three downsets in increasing
ranks. In the suffix witness starting at the first, every blocker
at $o$ must hit all three. Outside the common $P$ this takes
three points, impossible for a singleton or pair. Paying $P$
is too cheap.

Consequently the block order has width at most five. Six blocks
would give the three subsets of sizes one, two and three grouped
in order of nondecreasing weight. If five occur they have equal
weights. For sorted weights $a\le b\le c\le d\le e$, if $a<b$
use $a,b,c+d+e$. Otherwise use $a,b+c,d+e$ unless $b=c=d=e$.

An antichain of singleton blocks has size at most four. For any
three of its indices $i,j,k$, compare $P+i$ with $P+j+k$ in
(4). In each link $i$ must see at least one of $j,k$. Every
vertex in the antichain thus has at most one nonneighbour there.
The complement is a matching plus isolates, so five vertices
would already give a triangle in a link, forming a four-clique
with the pivot. On four indices both links must induce four-cycles.

## 5. Paying for many independent failures of the order test

Even when $b>0$, suppose $\nu(F)=h$. Use the same matching
order as above. For an antichain of $w$ singleton blocks,
$$
                            w\le 3b+4.                            \tag{5}
$$
Start with their strict predecessors $P$. While at least five
of the singletons remain, choose three $i,j,k$ among them
with $u_i$ nonadjacent to both $u_j,u_k$, possible by the
triangle-free argument. Use $P+i$ and $P+j+k$ as two consecutive
downsets, with ranks $s=|P|+1$ and $s+1$. Blockers hitting both
left sets are covered by $P$, so the move on $[s-1,s+1]$ is
valid in (3). Adjoin all three indices to $P$ and continue.
The intervals are disjoint, all other ranks can be filled
independently, and at most four indices remain. This proves (5).
With an unmarked left pivot we can run the same selection down
to two indices, giving $w\le3b+2$. Reverse shores for an
unmarked right pivot.

### Consequence for the sharp matching example

Suppose the original pivots are at distance three, their full
crossing graph consists of $2h+1$ disjoint edges plus isolates,
and $h\ge3$. Each crossing endpoint is a singleton twin class:
any other twin would be on the same shore and share its
crossing neighbour. This pattern is impossible in the
square-maximizing graph. Among all left endpoints choose one
with two nonneighbours there by triangle-freeness. Keep their
three edges among any $h$ retained matching edges and delete
one endpoint on each other edge. Now $b=0$, all splits are
available, and the retained order is an antichain. These three
indices violate (4). For the alternative minimum-mark choice
the same argument applies when both pivots are unmarked.

More generally the equality graph on the active shores in the
zero-loss case has at most five connected components, since
different components are incomparable. Its $2h$ active vertices
therefore need at least $2h-5$ edges. Even one unmarked pivot
improves this to $2h-2$. These bounds concern the graph **after**
the common deletion, wherever it occurs.

## 6. A family with several moves in one installation

In the [RowPacking control](RowPacking.md#5-separation-on-an-unbounded-family)
use $h\ge3$ ordinary middle edges and $h+1$ pentagon middle
edges, extending its parameter beyond the profitable range there.
The same pendant and module count gives cap $2+h+2(h+1)$ and
deficit $h$ through the hubs. Delete the $h+1$ left pentagon
endpoints. The deficit remains $h$, and the active crossing
graph is a matching of size $h$. All original vertices are
singletons by their neighbourhoods.

Index the remaining matching from one to $h$. Start with left
sets $\{1,\ldots,j\}$ and take complementary right sets. For
$j=1,4,7,\ldots$ with $j+2\le h$, replace index $j$ in the left
set of rank $j$ by $j+2$, adjusting its right complement.
The intersection with the next left set has size $j-1$.
Since all blockers are singletons, the transfers on $[j-1,j+1]$
give at least $\lfloor h/3\rfloor$ new twin pairs at unchanged
order and cap bound. The cap is attained by taking the two hub
leaves and maximum choices on each remaining module. This is a
test below Ramsey order, not a claimed extremizer.

## 7. Limit

This is a constraint on full installations at equality, with
arbitrary many ranks handled simultaneously. A graph may have
no affordable deletion giving all splits, or every such deletion
may lose many old twin pairs. The argument does not yet force
the existence of a tight installation, nor rule out the ordered
residual graphs. No comparison between different extremizers
is used.

[Checks](twin_splits.py) test the transfer inequalities, the
matching order and explicit graph installations.
