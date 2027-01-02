# A full rooted tree with individual colour exclusions

Choose a maximum-order graph by a different secondary objective.
At a marked vertex of smallest positive class size the one-edge
loss in [SplitHub](SplitHub.md) disappears. The conclusion
allows arbitrary overlap of the centre neighbourhoods, including
overlap with the hub. It uses the same extremizer for all tests.

## 1. The choice of graph

Safety in a four-clique-free graph forbids triangles and bare
edges (edges in no triangle). At cap $C$ take maximum order $L(C)$.
For a vertex $v$ let $P(v)$ consist of its neighbours on edges
in triangles. Group vertices with **equal nonempty** $P(v)$
into classes. Write $s(v)$ for the size of its class when marked.
First minimize the number of classes, then lexicographically
minimize their list of sizes sorted **smallest first**.
Unmarked vertices are omitted throughout. This does not assume
minimum marks. At a first failure $L(C)>M(C)$ at least one
class is present, by triangle-free Ramsey order.

Here is the useful tie rule. Delete a set containing a marked
hub $h$. Double some surviving vertices, called representatives,
with the two versions independent. Require that the triangles
of the result are exactly the lifts of surviving triangles,
with every choice of copies. Other changes to bare edges are
irrelevant to this rule. Suppose

* each marked representative $i$ has $s(i)\ge s(h)$, and
* no representative shares a surviving marked neighbour of
  the original hub, meaning $P(i)\cap P(h)$ is deleted.

Such a change **cannot** attain the original order at cap $C$.

To see this, a triangle is determined by the marked graph.
Vertices in a class are mutually nonadjacent in that graph,
and substituting one for another preserves every triangle.
Consequently the surviving lifts of a class still have identical
marked neighbourhoods. Even if a last tip disappears, it disappears
for the whole surviving class. Old unmarked points stay unmarked.
Classes can merge or disappear but cannot split.

At an order tie every class must therefore persist separately.
No representative can belong to the hub class, since that would
delete its entire marked neighbourhood. Thus that class strictly
shrinks. Every old class smaller than it can only shrink, and
none disappears. Sorting now strictly improves the list: the old
classes of size below $s(h)$ give entries at most their respective
old sizes, and the shrunken hub supplies another entry below
$s(h)$. This proves the rule.

## 2. A paid split after arbitrary deletions

Let $D+h$ be independent, $h$ marked, with the class bound of
Section 1 on marked members of $D$. Delete $Y$ outside this set.
Suppose the surviving neighbourhoods of these vertices are
pairwise disjoint. Colour the **surviving originally marked**
neighbours of $h$ properly with three colours. For each $i\in D$
suppose every surviving three-edge path $h,x,y,i$ has $x$ marked
at $h$ and of one prescribed colour $a_i$ modulo three.
Then
$$
                              |Y|\ge |D|.                         \tag{1}
$$

Indeed remove $h$ and double each $i$, retaining the surviving
neighbours at both copies. Give copy zero hub colour $a_i+1$
and all surviving originally bare neighbours of $h$, and copy
one colour $a_i+2$. These extra rows are independent and
anticomplete to the respective centre neighbourhoods. Join
opposite copies of different centres whenever their extra rows
are disjoint. For each pair of centres at least one direction
works, since both failures require the colour difference to be
both $1$ and $-1$ modulo three.

As in [SplitHub §1](SplitHub.md), cross edges and extra contacts
are bare. The copy graph is bipartite, adjacent rows are disjoint,
and no extra contact sees an edge to another point of its row.
Thus all triangles are exactly the lifts required in Section 1.
A safe selection projects its represented centres back together
with its exterior. At most one centre occurs twice. In that case
the exterior misses the bare neighbours and two colours at $h$,
so also takes $h$ back. This proves the cap with net gain
$|D|-1-|Y|$. The order tie is excluded by Section 1, proving (1).
The colouring can be chosen after seeing $Y$.

## 3. Simultaneous routing on overlapping links

Now colour $P(h)$ properly with three colours and prescribe
$a_i$ independently for each centre. Drop **all** separation
assumptions, retaining independence and the class bound.
There is a spanning tree on $D+h$ with internally vertex-disjoint
paths outside these labels as follows.

* Edges between centres use one common neighbour outside $X=N(h)$.
* Edges from $h$ can use one common neighbour, without restriction.
  Alternatively they use $h,x,y,i$ with $x\in X$, $y\notin X$
  and $hx$ originally bare or $x$ of colour different from $a_i$.

In particular at a smallest marked class the assertion holds
for **every** independent extension of the hub if its link
is three-colourable. For separated labels this is a full fan.

**Proof.** Use the subpartition formula and thinning proof of
[RootedPaths §2](RootedPaths.md). Each physical point $y$ outside
$X$ seeing a centre has list $S_y=N(y)\cap D$. For $x\in X$
allow the incidence $xy$ if it is an edge and at least one
member of $S_y$ accepts that first step. Record exactly which
members accept it. For each two-step route $h,x,i$ use a formal
resource with singleton lists $\{i\}$ and $\{x\}$.

For a subpartition into $b$ nonroot blocks and $Z\subseteq X$,
a resource pays if its centre list touches a block and either
extends outside that block or has a permitted first step outside
$Z$. Write $q$ for the number paying. Delete $Z$, each paying
physical point and the first step of each paying formal resource.
The union costs at most $|Z|+q$. Choose one representative per
block. Their residual neighbourhoods are disjoint from the hub's
by the formal payments, and from each other by the physical
payments. Any remaining allowed three-step route to a representative
would also trigger payment. Hence (1) gives
$$
                              b\le |Z|+q.
$$

One detail of the routing formula matters here. A permitted
incidence need not serve every centre of its list. Thin incidences
minimally preserving the displayed inequalities. The tight-union
argument of RootedPaths applies unchanged, as the inequalities
use only the union of accepted first steps at a resource.
Hence no first step remains on two lists. In the final graph
of that proof a physical resource gives a clique on $S_y$,
but draw root edges **only to accepting members** for its
retained steps. For any partition, a list crossing blocks
already contributes a crossing clique edge. A list confined to
one nonroot block with a retained step has at least one accepting
endpoint in that block. Thus at $Z=\varnothing$ the number of
crossing resources still reaches the number of parts minus one.
The distinct-colour spanning tree argument applies. Each chosen
root edge now has a legal first step and thinning ensures that
these steps are distinct. This proves the claim.


## 4. The first possible failure and an uncoloured price

Without the size restriction a deficient test must have
$b=|Z|+q+1$ by the order gain alone. **Some entire block**
then consists of marked vertices in strictly smaller classes
than the hub. Otherwise select one qualifying representative
in each block and apply (1). In fact the common deletion above
must spend exactly $b-1$ distinct points. It cannot exhaust
any marked class, by the no-splitting part of Section 1 even
without the size condition.

For arbitrary hub chromatic number one may first delete
$J\subseteq P(h)$ to make the surviving link three-colourable.
Then with the same size restriction there is a routed forest
short of a tree by at most $|J|$, avoiding $J$. Use the surviving
lists and include $J$ in every payment in Section 3. The cut
bound becomes $b\le |Z|+q+|J|$, and the same thinning with
$|J|$ dummy colours gives the forest.

For example, take centres at distance at least three from $h$
with no shared neighbour outside its link. For any surviving
colour class $A$, prescribe it as forbidden at every centre.
All routes are now three-step root paths, giving
$$
                 |D|\le |J|+|N(h)-J|-|A|=\deg(h)-|A|.
$$
One may take $A$ to be any independent subset of $P(h)$ by
deleting its complement there. This particular numerical bound
can also be seen directly by paying for all other first steps.
The forest result retains the actual disjoint interiors and
individual exclusions.

The [checks](marked_classes.py) test the class objective under
triangle lifts and compare the endpoint-restricted routing
formula against direct forest optimization. They do not certify
the paper proofs. Dense two-step connections may absorb most
of the tree, and the choice of extremizer does not guarantee
a three-colourable smallest class. No universal comparison follows.
