# Forcing prescribed vertices into a common safe selection

**Result.** A single added vertex can force an entire prescribed set into one maximum of a smaller extremizer. Several such vertices can share the rank deficit using a triangle-free Ramsey graph. The same construction works after arbitrary deletions from a first failure, with an explicit cost in marked edges. It gives a rank test on the graph left after a [tight separation](TipConnectivity.md) without requiring the surviving triangle supports to be sparse.

Write $s(H)$ for intrinsic safe rank, $m(H)$ for the number of edges in triangles, and $M(c)=R(3,c+1)-1$. Use one minimum-marked first failure $G$ of order $M(C)+1$ and [smaller-cap comparison](StructuralGuide.md). The local constructions work in any four-clique-free graph $H$. In applications recompute all supports in $H$.

## 1. Combining requests at one new vertex

Let $A$ be independent in $H$ and $J=N_H(A)$ its open neighbourhood. Use the following conditions.

* $H[J]$ is triangle-free and all its edges are marked in $H$.
* Every vertex joined by a bare edge to a member of $A$ is isolated in $H[J]$.

Add a point adjacent precisely to $J$. The old marks are unchanged, and the new mark cost $c(J)$ is the number of nonisolated vertices of $H[J]$. The graph is four-clique-free.

For any old safe set $T$ that can take the new point, **$T\cup A$ is safe in $H$**. Indeed no bare neighbour of a requested vertex occurs in $T$, and the other two points of a triangle at a requested vertex would form a selected edge of $H[J]$. No conflict uses two requested vertices. Consequently if $s(H)=k<C$ and $|H|=M(k)$, some intrinsic maximum contains all of $A$. Smaller-cap comparison gives a safe set of size $k+1$ after the addition, necessarily using the new point. Its $k$ old vertices already contain $A$.

This includes any set at pairwise distance at least four. In that case the neighbourhoods are disjoint and anticomplete to each other. It also permits common neighbours, for example any number of leaves of a star. In particular **every vertex of every such extremizer occurs in a maximum**, by taking a single request. A further independent set disjoint from $J\cup A$ with no edges to $J$ may be included in the new neighbourhood to force its simultaneous avoidance.

There is a useful exact case. Suppose that every edge of $H[J]$ has a tip in $A$, and every isolated point of $H[J]$ has a bare neighbour in $A$. Then every old safe set containing $A$ can take the new vertex. These extra conditions hold automatically for a single request and for sets at pairwise distance at least four.

## 2. The simultaneous rank formula

Choose any number of requests $A_i$ as above, with independent union in $H$, and write $J_i=N_H(A_i)$. Use one site per request. Put a triangle-free graph $Q$ on the sites, requiring $J_i\cap J_j=\varnothing$ on each edge $ij$ of $Q$. Attach the sites to the specified neighbourhoods. All site edges are bare, and no triangle uses two sites. The total mark count is exactly
$$
                       m(H)+\sum_i c(J_i).
$$
For a target rank $k\ge s(H)$ define the simultaneous deficit
$$
 f(I)= k-\max\{|T|: T\text{ safe in }H,\ \bigcup_{i\in I} A_i\subseteq T\}.
$$
Then the output rank is at most
$$
                k+\max_{I\ {\rm independent\ in}\ Q} (|I|-f(I)).       \tag{1}
$$
Indeed any selection on the left has independent site set $I$. Its old part can be enlarged by all requested vertices for those sites at once, by section 1 and independence of the union. In the exact case of section 1 at every site, equality holds by taking a largest old selection through the indicated union and adding $I$. One may also use (1) when only unions indexed by independent site sets are independent.

In particular when all sites are copies of one request with no edges between them, $t$ sites can be installed at cap $k$ if $f(\{1\})\ge t$. At the other extreme, for disjoint neighbourhoods the sites can use any triangle-free graph. Only the deficits of requests occurring **together** matter in (1).

### Allowing contacts to overlap across an edge

There is a stronger version of (1). Let $Q$ be four-clique-free. Require $J_i\cap J_j$ independent for each edge $ij$, and empty triple intersection on every triangle of $Q$. Together with section 1 these rules exclude every four-clique. Require also that every point bare-adjacent in $H$ to a member of $A_i$ lies in no $J_j$ with $ij$ an edge. Its contact to site $i$ must remain bare.

A site set $I$ is admissible if it contains no triangle and each of its edges has either a tip in $Q$ or a nonempty pair intersection. Define
$$
 A(I)=\bigcup_{i\in I}A_i,\qquad
 D(I)=\bigcup_{ij\in E(Q[I])}(J_i\cap J_j).
$$
Require for each admissible $I$ that $A(I)$ be safe in $H$ and miss $D(I)$. For every marked edge in $H[A(I)]$ require all its tips in $H$ to lie in $D(I)$. These conditions allow adjacent requested vertices.

In (1) maximise over admissible sets, and replace $f(I)$ by the deficit for containing $A(I)$ **and avoiding $D(I)$**. The output mark count is
$$
 m(H)+\sum_i \left|\{v\in J_i:\deg_{H[J_i]}v>0\}\ \cup
                     \bigcup_{j\sim_Q i}(J_i\cap J_j)\right|
       +\#\{ij\in E(Q): ij\text{ has a tip in }Q\text{ or }J_i\cap J_j\ne\varnothing\}.
$$
Indeed two selected sites joined by an edge exclude their common neighbours. This accounts for triangles involving two requested vertices when enlarging the old selection. Conflicts with one requested vertex are excluded as before. Conversely in the exact case of section 1 any old set counted by this modified deficit works with all of $I$. Every contact bare in the output was already bare with just that site. The only extra mixed triangles are precisely those excluded by $D(I)$. Both order tests below therefore apply with the corresponding mark count and admissibility condition.

For example take singletons and join sites exactly when their distinct originals are adjacent. This is the usual independent-class blow-up. All conditions hold since each original conflict projects to the same conflict on the occupied classes. With $t_v$ extra copies at $v$ the exact rank is also
$$
                       \max_{T\ {\rm safe\ in}\ H}\sum_{v\in T}(1+t_v).
$$
The intersection rule is important even for two sites. On two copies of adjacent vertices of a triangle the common third vertex cannot be selected together with both copies.


### Exact correction for arbitrary groups

For admissible $I$ abbreviate $A=A(I)$ and put $E=\bigcup_{i\in I}E(H[J_i])$. Define $b(I)$ to be the largest size of an old safe set containing $A$, avoiding $D(I)$ and containing no edge of $E$ outside $A$ (both ends outside). Then the **exact** output rank is
$$
                   \max_{I\ {\rm admissible}} (|I|+b(I)).          \tag{2}
$$
To see why the outside test suffices, first observe that adjacent vertices in $A_i,A_j$ force $ij$ to be an edge. Otherwise the pair of sites is admissible with empty exclusion set, contrary to the safety and tip conditions for that pair. Thus if $a\in A_j\cap J_i$ for selected sites, $ij$ is an edge. Any neighbour of $a$ in $J_i$ lies in $J_j$ as well, so belongs to $D(I)$. No candidate set for $b(I)$ can contain an edge of $E$ meeting $A$.

The old part of a selection with sites $I$ avoids all of $E$. Enlarging it by $A$ preserves the outside test. Conversely every bare site contact is avoided by a set counted by $b(I)$, since an isolated neighbour in $H[J_i]$ is bare-adjacent to a member of $A_i$ (a supporting tip would be in $J_i$). This leaves exactly the edge prohibitions of $E$ and the exclusions $D(I)$, both satisfied. In the simple independent-union setting the same formula uses independent site sets and empty exclusions.

For example take triangles on $\{0,2,3\},\{1,4,5\},\{2,4,6\}$ and pendant edges at $3,5,6$ to distinct leaves. Request $\{0,1\}$. Taking both requested points, $2,4$ and the leaves gives seven. Any selection with the site cannot take both $2,4$. Each of $3,5,6$ can contribute at most one together with its own leaf, so only six old points can accompany the site. Formula (1) overestimates the output by one here.


## 3. The two order tests

Take $H$ induced on the remainder after deleting $D$ from $G$, or another four-clique-free graph with the indicated order and rank.

* For $k<C$, if $|Q|>M(k)-|H|$, some nonempty independent $I$ has $f(I)<|I|$.
* For $k=C$, if $|Q|=M(C)+1-|H|$ and $\sum c(J_i)<m(G)-m(H)$, the same conclusion holds.

Otherwise (1) contradicts smaller-cap comparison or minimum markedness, respectively. For an induced remainder the mark saving includes edges that lost their last tip. In either case there is a **single** safe set through the requested union of size at least $k-|I|+1$.

For example take $H=G-v$ at a marked vertex $v$. Every request satisfying section 1 with $c(J)<m(G)-m(H)$ occurs in an intrinsic $C$-set of $H$. For a singleton $w$ the cost is its marked degree in $H$. In particular deleting a vertex of maximum marked degree forces a maximum through each former marked neighbour separately. If the deletion also strips a surviving edge of its last tip, the saving strictly exceeds the maximum marked degree and every remaining vertex occurs in a maximum. For a group of unmarked vertices with independent neighbourhood union the cost is zero and the conclusion holds jointly.

**Ramsey scale.** Let $d\ge1$. For either test suppose the needed number of sites is $t$ with $1\le t\le M(d)$. Given $t$ requests with pairwise disjoint neighbourhoods, take an induced $t$-vertex subgraph of an ordinary triangle-free extremizer of cap $d$. Subject to the mark condition when $k=C$, some $i$ satisfies $f(\{i\})<d$. More precisely some $1\le j\le d$ compatible sites have a common selection through their requests of size at least $k-j+1$. This follows from $f(I)\ge f(\{i\})$ for $i\in I$. No assumption on individual Ramsey jumps is used.

Consequently in a graph $H$ of rank $k<C$ and order $M(k)-e$, any family of independent-union requests of individual deficit at least $d$ with pairwise disjoint neighbourhoods has size at most $e$ whenever $e<M(d)$. This restricts the number of simultaneous failures of extension, even if the rank of $H$ is already known.

## 4. Consequences for the tight separator

Use $R,Z,x,y$ from [the restoration theorem](ForcedSupports.md#3-restoring-a-separator-simultaneously). In $G[R]$ every request of section 1 lies in a common $(C-1)$-set. Each such maximum can take either $x$ or $y$ separately in $G$ by the intrinsic split. Thus the same requested vertices occur with both alternative ends, on the same old selection.

Now take $H=G-\{x,y\}$. It has order $M(C)-1>M(C-1)$ and intrinsic rank $C$. Write $L=m(G)-m(H)$. For two requests with disjoint neighbourhoods and cost sum below $L$, take the two sites joined by an edge. At least one request occurs in an intrinsic $C$-set of $H$. The two requests need not have independent union here. Alternatively, for a single request of cost less than $L/2$ use two nonadjacent copies. It occurs in an intrinsic set of size at least $C-1$.

Every $C$-set of $H$ needs two disjoint blocking edges, one at each end. Each has a tip in $Z$ **outside** that set and none in $R$. One can exclude a particular request from a maximum whenever no two disjoint target edges with supports outside the request can be selected safely together with it. The two-site conclusion then forces the other request into a maximum under the disjointness and cost hypotheses above. In particular among the vertices of marked degree below $L/2$ absent from all maxima of $H$, every two have a common neighbour in $H$. The test does not assume that a prescribed $Z$ is independent or cheap.

## 5. Why the Ramsey scale is sharp for these sites

Take $t$ independent roots, each with a private group of $d+1$ leaves. Add $d(t-1)$ independent points adjacent to every leaf and no root. The graph is bipartite. Its rank is $k=t(d+1)$ by taking all leaves. With any extra point from the common group one can take at most all roots and that group, of size $k-d$. Without the common group, using $j$ roots costs exactly $jd$ at optimum if exactly those roots are chosen. Hence every nonempty prescribed root set has the **same** deficit $d$.

The singleton requests have disjoint neighbourhoods, and (1) is exact. The output rank is $k+\max(0,\alpha(Q)-d)$. Thus $M(d)$ sites can share the deficit, and $M(d)+1$ cannot for any triangle-free $Q$ on that many sites. Treating the individual deficits as additive would give an incorrect answer for arbitrarily large $t$. These graphs are below first-failure order and illustrate only the sharpness of the attachment calculation.

[Checks](common_requests.py) compare (1) and the mark count with direct safe selections. The missing step is to force an affordable family of requests with $f(I)\ge|I|$ for every independent site set in an actual first failure.
