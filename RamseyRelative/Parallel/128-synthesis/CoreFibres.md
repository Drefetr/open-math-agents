# Excluding a whole fibre at arbitrary link chromatic number

There is a maximum-order choice in which a marked hub can
forbid **any one marked first step**, and sometimes a whole
class of steps, in a full rooted tree. No deletion to make
its link three-colourable is needed. The cost is a restriction
on the centres. Their link components must be strictly lower
in a fixed ordering described below. In particular they can
have arbitrary links of smaller chromatic number.

The new point is that the two replacement rows can retain
triangles. Each exterior link maps to its old link even though
there need not be a single projection of the whole new graph
to the old one.

## 1. One extremizer and its link types

A safe set in a four-clique-free graph contains neither a
triangle nor an edge in no triangle. Fix safe cap $C$ and
maximum order $n=L(C)$. A link means the graph induced by
the open neighbourhood, including isolates. It is triangle-free.

On connected graphs of order at most $n$ identify two graphs
if each admits a graph homomorphism to the other. Order the
resulting types by existence of a homomorphism, with the
source lower. This is a partial order by composition. Fix any
linear extension, sorting first by increasing chromatic
number, possible since homomorphisms cannot raise chromatic
number at the source above that of the target. Give a vertex
the highest type of a component of its link, using a bottom
symbol for the empty link. A homomorphism of links cannot
increase type from target to source since a connected image
lies inside a component.

At maximum order minimize the list of vertex types, sorted
**highest first**, lexicographically. Use this one graph $G$
throughout. This changes the tie rule from
[MarkedClasses](MarkedClasses.md). We assume neither minimum
marks nor minimum class count.

For each connected link component $D$, take a smallest induced
subgraph $F$ to which $D$ maps. It is connected, by minimality
and connectedness of the image. Every endomorphism of $F$ is
onto, since otherwise composition gives a smaller target.
Call $F$ a core. These elementary facts are all that we need.

## 2. A forbidden set and a common split

Fix any marked vertex $h$. Write $X=N_G(h)$ and $L=G[X]$.
Its top type $\lambda$ is at least the type of an edge.
In **each** nontrivial component $D$ choose any map
$\phi_D:D\to F_D$ onto a core as above. Pick a nonempty
independent set $A_D$ in that core whose open neighbourhood
is independent. A singleton always works by triangle-freeness.
Set
$$
 H=\bigcup_D\phi_D^{-1}(A_D),\quad
 U=N_L(H)\cup\{\text{isolates of }L\},\quad V=X-(H\cup U).
$$
Both $H$ and $U$ are independent, by pulling back the two
independent sets in each core. Every link edge touches $U$
or lies inside $V$. In particular **any specified marked
neighbour** can be included in $H$ by choosing its image.
These choices are common to the centres in a given test.

Every component of $L[V]$ has type strictly below $\lambda$.
Indeed within $D$ it maps into $F_D-A_D$. A reverse map from
$D$ into that component would, by restriction to $F_D$ and
composition, give a nonsurjective endomorphism of $F_D$.
The strict drop works even if chromatic number stays unchanged.

## 3. Paying every cut including equality

Let $\{h\}\cup P$ be independent with every centre $i\in P$
of type strictly below $\lambda$. Delete $Y$ outside these
labels. Suppose in the remainder their neighbourhoods are
pairwise disjoint and every three-edge path $h,x,y,i$ to a
centre has $x\in H$. Then
$$
                              |Y|\ge |P|.                         \tag{1}
$$

Remove $h$ and double each centre. Each copy sees the full
surviving old centre neighbourhood $R_i$. Copy zero also sees
$U-Y$, copy one also sees $V-Y$. Join opposite copies of
different centres. Keep the surviving exterior induced graph.

As in [SplitHub](SplitHub.md), the copy graph is bipartite
with disjoint rows on adjacent copies. Its edges are bare.
The two parts of each row are anticomplete by the path
hypothesis. Each part is triangle-free and its internal edges
had an original tip. Thus the output is four-clique-free and
no originally bare exterior edge gains support.

The exterior of a safe selection can take back all represented
centres. Each old bare centre contact stays bare at the copy,
and a selected link edge would complete a triangle. At most
one centre occurs twice. When it does, the exterior misses $U$
by bare contacts and contains no edge inside $V$ by triangles
with copy one. It therefore also takes $h$ back. This preserves
the cap and gives net order $|P|-1-|Y|$ above the old order.

**Why the tie is impossible.** Consider a surviving exterior
vertex $w$. In its new link keep old exterior neighbours fixed.
Send each neighbouring copy to its centre if $w\in R_i$,
and to $h$ if $w$ belongs to its extra row. This is a map
into the original link of $w$. There is no link edge between
copies because adjacent copies have disjoint rows. On any
link edge from a copy to an exterior point the two old points
of the triangle lie in the same part of that copy's row by
anticompleteness. The designated image is therefore adjacent
to that exterior point in the old link. This proves the
homomorphism separately at each $w$.

Each copy's own link consists of the two anticomplete row
parts and isolated opposite copies. Every component has type
strictly below $\lambda$ by the centre hypothesis and Section 2.
Thus no surviving exterior type increases, the hub disappears
and every replacement is strictly below its type. At equal
order the sorted list improves, contradicting Section 1.
This proves (1).


## 4. A full tree and a size bound

Under the same type and independence hypotheses, without
any separation or deletion, there is a spanning tree on
$\{h\}\cup P$ realized by paths with disjoint interiors outside
the labels.

* Between centres use two steps via a common neighbour outside $X$.
* From $h$ use two steps, or three steps $h,x,y,i$ with
  $x\notin H$ and $y\notin X$.

Use [RootedPaths §2](RootedPaths.md). Each point $y$ outside
$X$ seeing centres has centre list $N(y)\cap P$ and first-step
list $N(y)\cap(X-H)$. For each common neighbour $x$ of $h,i$
give a formal resource with lists $\{i\},\{x\}$. In a cut
with $b$ nonroot blocks and first-step deletion $Z$, pay each
resource meeting a block whose centre list extends outside it
or whose first-step list escapes $Z$. If $q$ resources pay,
delete $Z$, paying physical points and first steps of paying
formal resources. Choose one centre per block. Their surviving
neighbourhoods and the hub's are disjoint, and every surviving
three-step route to them starts in $H$. By (1),
$b\le |Z|+q$. The exact forest formula gives the tree.

For centres at mutual distance at least three and also that
far from $h$, the tree is a fan. In particular
$$
 |P|\le \deg(h)-\sum_D\max_{a\in F_D}|\phi_D^{-1}(a)|.
$$
The sum ranges over nontrivial components. With $q=\chi(L)$,
any centres of link chromatic number below $q$ pass the type
test. Thus a marked hub of maximum link chromatic number
controls all lower levels at once, even in a graph with no
three-colourable marked link.

## 5. Equal types and essential neighbours

There is a way to include centres of the **same** type in
the very same graph. For $w\in H\cup U$ call $h$ essential
at $w$ if the link of $w$ in $G-h$ has strictly lower type
than its old link. For instance this holds if the link is
itself a connected core, by the endomorphism argument.
Let $E$ be the set of such $w$ of type $\lambda$.

Allow the centres to have types at most $\lambda$, with
$e$ of them equal. The full tree still follows if $|E|\ge e$
(and $e=0$ gives the original statement).

Indeed, at a tight split on a subfamily with $e'$ equal-type
representatives, at most $2e'$ copies have type $\lambda$.
Each surviving $w\in E$ loses type. It sees no centre by
disjointness of their surviving neighbourhoods from the hub's.
It either sees no copy or sees copies only by the independent
veto $U$, giving isolated points in its link. Thus its new link
is a subgraph of its old link minus $h$, with possible extra
isolates, strictly below $\lambda$ since this type is at least
that of an edge. Points of $E$ deleted in the payment count
as losses too. The set $E$ misses all centres, which are
nonadjacent to $h$. Hence at least $1+e'+|E|>2e'$ vertices
of type $\lambda$ disappear or drop, including the hub and
the old representatives. Higher types cannot increase, so the
list strictly improves. This applies to each cut in Section 4.

In particular, suppose **all** vertices have the same type
$\lambda$ at least that of an edge. For arbitrary pool size,
even **one** member of $E$ suffices to prevent a tight split
unless it is deleted. In that case inspect the exact bill:
at equality the $r-1$ deleted vertices for $r$ representatives
already offset the extra $r-1$ copies beyond the representatives
and hub. Thus any surviving member of $E$ suffices, and a
deficient cut must spend every point of $E$. In particular
for a single centre no deletion is available. When every
link is a connected core, two vertices at distance three must
therefore have paths beginning at two distinct hub neighbours,
since one prescribed neighbour can be forbidden.

In fact when all vertices have this same type and every link
is a connected core, the full tree holds for **all** pool sizes.
At equality every output vertex must retain the common type.
No surviving exterior vertex can have a neighbour in $Y$:
its local map of Section 3 misses that neighbour, impossible
for a core to map back to the new link. Nor can a representative
have such a neighbour. Its surviving centre row would then be
contained in a proper induced subgraph of its old core, and
every extra component is already of lower type.

If $Y$ is nonempty, this would separate it from the rest of
$G-h$. But $G-h$ is connected. Indeed maximum order gives
connectivity by [DistanceRecovery](DistanceRecovery.md), and
the link of $h$ is connected so paths through $h$ can be
rerouted inside that link. At equality there is at least one
representative outside $Y$. This rules out nonempty $Y$, and
for empty $Y$ every forbidden point is a surviving essential
neighbour. Thus no deficient cut exists.

## 6. What the choice of core buys

Take the graph $F$ with cycle vertices $v_i$ modulo five,
independent vertices $u_i$ adjacent to $v_{i-1},v_{i+1}$ and
a vertex $w$ adjacent to every $u_i$. It is triangle-free and
four-chromatic. Colour the cycle with three colours, copy its
colours to the corresponding $u_i$ and use a fourth on $w$.
In a three-colouring, replacing the colour of each cycle point
of colour $w$ by its corresponding $u_i$ colour would give
a two-coloured pentagon. The [checks](core_fibres.py) verify
three-colourability after each single deletion, hence $F$ is
a core.

Blow up every point of $F$ into $l$ independent twins. The
projection is a core map. Forbid all $l$ points above $w$,
veto all $u_i$ fibres and keep the pentagon blow-up as a
marked row. This gives $l$ excluded steps in a four-chromatic
link. Three-colouring the link by physical deletion would
cost at least $l$ points since otherwise a copy of $F$ remains.
This comparison concerns the colouring hypothesis alone.
The example is a link, not an extremal counterexample.

Equal-type centres can still resist when essential neighbours
are absent or all spent in the cut. Nor
does the tree exclude concentrated two-step routes. The
[checks](core_fibres.py) also verify the separate local maps
in a physical split. The general proof remains on paper.
