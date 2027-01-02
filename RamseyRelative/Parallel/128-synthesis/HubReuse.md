# Expensive rows at the chosen hub

There is a deterministic replacement for the maximum overlap
probability in [OverlapPlacement](OverlapPlacement.md). It
allows a paid common deletion and leaves **one fixed list**
of rows that catches every expensive row, including rows chosen
after the list. At the hub of [TopComponents](TopComponents.md)
these captured contacts require simultaneous paths. Each contact
has a distinct physical witness outside **all** rows owning it.

## 1. Which graphs are compared

Use one four-clique-free $G$ of maximum order $L(C)>M(C)$ at
the least failing cap, with the profile choices and marked hub
$h$ of [TopComponents §§1–2](TopComponents.md). Here $M(c)$
is maximum triangle-free order at independence bound $c$.
Safety excludes triangles and edges without tips.

Let $H$ be a finished four-clique-free graph at cap $c<C$ with
slack $k=M(c)-|H|$. For the connection to $G$, take a domain
$D$ of retained vertices outside $N_G[h]$ such that
$G[D]\subseteq H[D]$. This holds on the surviving non-neighbours
for an induced deletion or a join adding edges. No assumption
on preservation of tips is required. A canonical choice is
$$
 H=G-N_G[h],\qquad c=C-1,\qquad D=V(H).
$$
Indeed any selection safe in this remainder can return $h$.
One can also keep an independent subset of marked neighbours of
$h$ in $H$ while retaining the same $D$ and cap, since no blocker
of $h$ survives. This can reduce the slack, but the prices below
must then be recomputed.

For an independent row $I\subseteq D$ in $H$ put
$$
 f(I)=c-\max\{|T|:T\text{ safe in }H,\ T\cap I=\varnothing\}.
$$
Keep all tips of $H$, including those in $I$. Call $I$ expensive
at depth $a$ if $f(I)\ge a$. One may use the least $a$ with
$M(a)\ge k+1$ or **any larger depth**. Assume the expensive
family is nonempty. If $f(\varnothing)\ge a$, adjoining a disjoint
extremizer of order $M(a)$ is already impossible by smaller-cap
comparison. Thus all these rows are nonempty.

## 2. From fractional dispersion to a fixed physical list

Let $\nu$ be the maximum number of pairwise disjoint expensive
rows. The minimum over probability distributions on the family of
the largest closed intersection mass on their support is exactly
$1/\nu$. The uniform distribution on a disjoint packing attains
this. Conversely a maximal disjoint packing in the support has
at most $\nu$ members and its closed neighbourhoods cover the
support. Thus the strict $1/a$ test alone asks for $\nu>a$.

Fix any triangle-free $J$ of independence at most $a$, order
$m>k$, and a proper colouring with $t$ nonempty colours. Write
$b=m-k$. One may take $m=M(a)$, and then $t\le a+1$ by greedy
colouring since neighbourhoods are independent. Using all $m$
positions instead of only $k+1$ funds up to $b-1$ deletions.

**Optional reserve.** In all the bounds below one may replace
$b$ by $m-k+f(I_*)-a$ for any one expensive row $I_*$.
Add $f(I_*)-a$ mutually nonadjacent sites on the surviving
part of $I_*$ with no edges to the template. If any such
site occurs, its own price pays for them and up to $a$
template positions [together](ReservedSites.md). These
contacts are bare even when they overlap every template row.

Choose any $Z\subseteq V(H)$ with $|Z|<b$. For **every** list
of $t$ expensive rows, repetitions allowed, let $R$ consist of
the points outside $Z$ used at least twice. Then
$$
                         |R|\ge b-|Z|.                         \tag{1}
$$
Otherwise delete $Z\cup R$, install $J$, and give every position
of colour $i$ the surviving part of row $i$. Rows are disjoint
across edges and independent, so all new edges are bare. Any
safe selection using a position misses its entire original row
on the old side, deleted points included. Its old part is safe
in $H$ and costs at least $a$ in rank, enough for all selected
positions together. Without positions safety in $H$ suffices.
This gives order greater than $M(c)$ at cap $c$, impossible.
A one-colour template is therefore impossible under the nonempty
family hypothesis.

**Common list theorem.** For $t\ge2$ there are $t-1$ expensive
rows with union $U$ such that every expensive $I$ satisfies
$$
 |(I\cap U)-Z|\ \ge\ f(I)-a+
              \left\lceil 2(b-|Z|)/t\right\rceil .             \tag{2}
$$
In particular a price above the threshold increases the required
overlap by the whole surplus.

Minimize $\sum_{x\notin Z}(m_x-1)_+$ over lists of length $t$,
where $m_x$ is multiplicity. Removing entry $i$ saves one at each
of its points outside $Z$ shared with another entry. Summing the
savings gives at least $2|R|$. Remove an entry with greatest
saving. Adding any expensive row to what remains costs exactly
its overlap with $U$ outside $Z$, so optimality and (1) give the
ceiling term. Now remove up to $f(I)-a$ shared points from $I$.
This leaves an expensive row since any avoiding selection can
drop those points to avoid the original row. Applying the bound
to the trimmed row proves (2). This last step uses the full
family, or any menu closed under such trimming.

## 3. The hub test on precisely those contacts

Fix the list of (2). On the original graph use the split
$X=N_G(h)=A\sqcup B\sqcup V$ of TopComponents, with $A$ the
excluded core fibres (called $H$ in that paper). This split
may be selected **after** the list. In particular one specified
marked first step may be excluded from three-step routes.

For any test row $I$ put $P=(I\cap U)-Z$. Each $x\in P$ has
at least one owner among the fixed rows. Apply the full tree
to $h+P$, legal because $P$ is independent in $G$ and avoids
$X$. Orient towards $h$. For every child $x$, the next vertex
$y_x$ is distinct across children, outside $I$ and outside
every list row containing $x$. Indeed it is adjacent to $x$ in
$G$, and all these rows are independent in $G$. Moreover it is

* a common neighbour outside $X$ with the parent in $P$, or
* in $X$ on a two-step path to the hub, or
* outside $X$ on a three-step path via $z_x\in X-A$ to the hub.

All interiors are disjoint, including the $z_x$. In particular
when $P$ is in the common intersection of the list, all first
interiors lie outside the entire list. The witnesses need not
belong to $H$. Charging them as surviving points there without
checking this would be invalid.

Here is a cut test giving **either a cheaper placement or a
violation of the chosen hub theorem**. It is useful when an
expensive row can be selected in response to the list. Choose
$S\subseteq X$ and $W\subseteq V(G)-N_G[h]$. Mark a point
$x\in P$ as escaping if one of the following remains:

* it sees a point in $X-S$,
* it has a neighbour $y$ outside $N_G[h]\cup W$ which sees
  another member of $P$ or sees a point in $X-(A\cup S)$.

Writing $E$ for the escaping points, necessarily
$$
 |S|+|W|+|E|\ \ge\ f(I)-a+
                       \left\lceil 2(b-|Z|)/t\right\rceil .     \tag{3}
$$
Every nonescaping child spends a distinct interior in $S\cup W$.
Thus $|P|\le |S|+|W|+|E|$, proving (3). One can use the
[ordered split](OrderedSplits.md) version instead by changing
the routing domains and applying its bare exemptions consistently.

For a placement interpretation, run the minimization in Section 2
on the actual rows before assuming (1). If (3) fails, trim the
test row as above. Its overlap is below the ceiling. By optimality
every removal saving in the minimizing list is below the ceiling.
Twice its repeat count is at most their sum, strictly below
$2(b-|Z|)$. Thus its repeated points and $Z$ are an explicit
affordable deletion. The resources $S,W$ themselves are never
deleted from $H$ in this inference.

### Simultaneous test on a proposed list

There is also a version without minimization. Take $t$ proposed
expensive rows and their repeat set $R$ outside $Z$. For each
row route its intersection with $R$ by a tree as above. Give
row $i$ a nonnegative weight $w_i$ so that every repeated
point has total owner weight at least one. Use any cuts for
the individual trees, with costs $d_i=|S_i|+|W_i|+|E_i|$.
Then
$$
                b-|Z|\le |R|\le\sum_i w_i d_i.                 \tag{4}
$$
Thus a cheap fractional cover supplies one physical deletion.
The trees can use different splits, but the hub is the same.
Interiors may repeat **between** trees, so no global disjointness
is claimed. Uniform weights $1/s$ work if each repeat has at
least $s$ owners.

## 4. What still has to be forced

The common list uses at most $a$ rows with a greedy colouring
of the full Ramsey template. It may depend on $Z$ and the depth,
but works against every subsequent test row and every allowed
hub split. In particular it can be tested with a different
individual marked-step exclusion for each row.

### A control at the exact inverse depth

The full tree alone cannot force dispersion. Take $c$ any positive
multiple of five. Make $X$ a disjoint union of pentagons and
join $h$ to all of $X$. Take an independent set of $c$ points
outside $N[h]$, indexed in parallel with $X$. Inside each block
use indices modulo five and give point $i$ the two neighbours
$x_i,x_{i+2}$. There are no other edges.

The only triangles are at $h$, and the pairs $i,x_i$ form a
bare perfect matching off $h$. Hence the cap is $C=c+1$,
attained by $h$ with the outside points. Only $h$ has a
three-chromatic link component. Each pentagon is its own core
(a proper induced subgraph is bipartite), and the excluded
set $A$ in that component must be a singleton since two
nonadjacent vertices have adjacent points in their combined
neighbourhood.

Even the [ordered tree](OrderedSplits.md) works for every
independent extension and all these exclusions. In a full block
route the exceptional $i$ with $x_i$ excluded to $i-2$ via
$x_i$, an allowed centre edge. Route every other $j$ to $h$
via $x_j$. In a partial block start at the exceptional index
and step by two until the first unchosen index. For every
chosen $j$ on this run use $x_{j+2}$ to reach $h$, and for
every other chosen $j$ use $x_j$. Stepping by two cycles
through the block, so the shift always ends at a free point.
No interior repeats. There are no bare hub steps to exempt.

Here $H=G-N[h]$ is edgeless of order $c$, so $k=M(c)-c$,
$f(I)=|I|$ and at the **least** depth $a$ with $M(a)>k$ the
expensive family consists of every subset of size at least
$a$. As $M(c)\ge M(a)+2(c-a)$ by adjoining edges, $a>c/2$.
Every two expensive rows intersect, giving minimum closed
intersection mass one. Indeed any recovery by a triangle-free
template with independent rows disjoint across edges still
gives a triangle-free graph, so it cannot gain $k+1$ vertices
at cap $c$. This is a simultaneous obstruction even with
arbitrary further old-vertex deletions under those rules.

**Where the control fails.** It has order $2c+1<M(c+1)$.
More quantitatively, at the canonical opening of an actual
first failure put $e=L(C)-M(C)$. Since $X$ is safe,
$$
 k=1+|X|-\Delta_1(C)-e\le C-\Delta_1(C),
 \qquad
 |I|\ge M(c)-M(c-f(I))-k .
$$
Here $\Delta_1(C)=M(C)-M(C-1)$. The second inequality follows by deleting $I$ from $H$ and
applying smaller-cap comparison, including the empty rank
case. The control has $k=M(c)-c>c$ by disjoint pentagons.
Thus the tree and the row prices coexist there only outside
the actual slack range. The unresolved step is to exploit
that range to force an expensive row and a cheap overlap cut,
or another gain. No separate extremizer is substituted for
the finished remainder.

The [checks](hub_reuse.py) exercise the common-list
optimization, the physical deletion construction, and both
kinds of tree arcs on the control.
