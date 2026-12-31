# Forcing simultaneous requests along trees

**Result.** In a smaller Ramsey extremizer, an independent family of unmarked vertices occurs in one maximum whenever it can be ordered so that consecutive neighbourhoods have independent union. This also holds after deleting any marked vertex of a minimum-marked first failure. Distant positions in the order may have arbitrarily many incompatible contacts. More generally the requests can label tree edges, and at the leaves an exchange can replace one old point per request. A forest gives a simultaneous recovery formula at arbitrary slack.

The construction changes the graph on the requested vertices themselves. It uses the [common request](CommonRequests.md) and [marked request](MarkedRequests.md) tests locally. The [boundary maximum argument](MaximumRequests.md) suggested using equality of the whole selection to propagate the requests.

## 1. Construction and exact mark cost

Let $H$ be four-clique-free. Safety excludes bare edges and triangles, computed in $H$ unless another graph is specified. Choose an independent set $U$ and put $P=V(H)-U$. Label the edges of a forest of $t$ trees bijectively by $U$. Designate a root node in each tree. The nodes are new sites, so replacing $U$ by the sites gains $t$ vertices. For $u\in U$ write $N_u=N_H(u)\subseteq P$.

Give each site $i$ a row $J_i\subseteq P$. Retain $H[P]$ and join $i$ to precisely $J_i$. Impose the following rules.

* Each row induces a triangle-free graph and every edge inside it is marked in $H$.
* A full copy of $u$ at $i$ requires $N_u\subseteq J_i$ and every original bare neighbour of $u$ isolated in $H[J_i]$.
* Give each edge a full copy at both endpoints, with one possible exception. On an edge to a childless node keep the full copy there, but the parent may use the exchange test below instead.

We may also add a triangle-free graph $Q$ on the $t$ designated roots, with disjoint rows across each edge. The default is no such edges. The output $F$ is four-clique-free. Root edges are bare. Every old edge on $P$ has exactly its original bare or marked status since each lost tip has a full copy, and no bare edge receives a tip. Thus **safe sets on $P$ are the same in the two graphs**, even if they differ in the induced subgraph $H[P]$.

Writing $m$ for the number of marks, $c(J)$ for the number of nonisolates of $H[J]$, the exact bill is
$$
                m(F)-m(H)=\sum_i c(J_i)-\sum_{u\in U}c(N_u).       \tag{1}
$$
Independence of $U$ counts each old incident mark once. The row bill counts each new incident mark once even if several requests share it.

### Exchange test

For $T\subseteq P$ safe in $H$, let $b_u(T)$ be the minimum number of deletions from $T$ allowing $u$ to join it in $H$. This is the number of selected bare neighbours plus the vertex cover number of $H[T\cap N_u]$, since bare neighbours are isolated there. If the parent site $i$ is selected with $T$ in $F$, require $b_u(T)\le1$. Only points in $N_u$ need be used for the deletion.

A sufficient local test includes all bare neighbours as isolates in the parent row, and requires
$$
  \max_{S\subseteq N_u\cap J_i\ \mathrm{independent}}
        \tau\big(H[(N_u-J_i)\cup S]\big)\le1.
$$
Indeed selected neighbours inside the row form an independent set by the site triangles. Omitting a single neighbour from a full copy also suffices if every other bare neighbour stays isolated. These tests permit a different exchanged point for each actual selection.

## 2. The forest formula

For a set $D$ of trees let $U_D$ be their edge labels. Write $s_H(B)$ for maximum safe size in $H$ subject to containing $B$. Then
$$
       s(F)\le \max_{D\ \mathrm{independent\ in}\ Q}
                     \big(s_H(U_D)+|D|\big).                        \tag{2}
$$
The empty set contributes $s(H)$. There is a refinement for extra contacts. In the term for $D$ one may require the old part in $P$ to avoid **all rows of the selected trees' nonleaf sites and roots that are independent rows**. More generally one may demand avoidance of all isolates in those rows, and independence on each row. Here nonleaf means a node with at least one child.

**Proof.** Fix one safe output selection with old part $T$. An edge label is blocked if $b_u(T)>0$. Otherwise call it available. All available labels can join $T$ simultaneously by independence. Every endpoint carrying a full copy of a blocked label is absent from the selection.

In a tree with $e$ edges and $b$ blocked labels, at least $b$ sites are absent, one distinct child per blocked edge. The selected sites therefore exceed the $e-b$ available labels by at most one. Let $D$ be exactly the trees gaining one. Each has its root selected, so $D$ is independent in $Q$.

In a gaining tree the absent sites are **exactly** the children of blocked edges. If a blocked edge had a full parent copy, its parent would also be absent, hence would be the child of another blocked edge. Continue upwards. Every edge encountered above the first has a child with children, hence has a full parent copy. This would exclude the root. Thus every blocked edge in this tree is an exchange leaf, and its parent is selected. In particular all sites with children and the root are selected.

Start with $T$ and all available labels. In the gaining trees insert every blocked label, deleting at most one old point for each. The exchanges coexist since all deletions are from $T$, safety is hereditary in the fixed graph, and no two labels can occur in a forbidden clique together. The resulting safe selection contains $U_D$ and has size at least the output size minus $|D|$. Its old part is a subset of $T$, which proves the row refinement. This proves (2).

## 3. Two order consequences

Use the [first-failure hypotheses](StructuralGuide.md) at cap $C$ and write $M(k)=R(3,k+1)-1$.

* If $s(H)\le k<C$ and $|H|=M(k)-\ell$, then $t>\ell$ forces some nonempty independent $D$ with $s_H(U_D)\ge k+1-|D|$. The output has more than $M(k)$ vertices. There is no mark budget in this case.
* If $H=G-X$ with $|X|=t$ and (1) is strictly below $m(G)-m(H)$, the same conclusion holds with $k=C$. The output has original order and fewer marks, so its rank must exceed $C$.

Both assertions retain the row refinement. In particular for one tree at full smaller order, or one tree after a marked deletion within budget, a **single original maximum of $H$ contains all requests**. A forest with several gaining trees only guarantees the stated joint size.

For unmarked requests take the union of the incident neighbourhoods at each site. Full copies work exactly when every such union is independent. In particular a path requires only that consecutive requests have no length-three path between them in $H$. All added contacts are bare. One may enlarge any row independently while keeping it independent. For a path with full copies, gain forces every site selected (a blocked full edge would contradict gain), so the maximum can avoid every enlarged row. The same holds for a full-copy tree.

**Concentration of incompatible requests.** In either one-tree setting let $U$ consist of $p\ge2$ independent unmarked requests. For each $u$ let $b(u)$ count the *distinct other labels* joined to it by at least one length-three path. If no maximum contains $U$, some incompatible pair satisfies
$$
                           b(u)+b(v)\ge p.
$$
Indeed the graph of compatible pairs has no spanning path. Complete it to an edge-maximal graph with that property. Take a missing edge $uv$ and adjoin a universal vertex to the completed graph. This graph has no spanning cycle, and adding $uv$ gives one. Removing $uv$ from that cycle gives a spanning path $u=x_1,\ldots,x_{p+1}=v$. Among indices $1\le i\le p$ the events $ux_{i+1}$ and $vx_i$ cannot both be edges, since reversing the intervening segment closes a spanning cycle. Thus the endpoint degrees there sum to at most $p$. Subtract the two universal adjacencies and take complements on the original labels to obtain the claim. A single pair with many parallel length-three paths cannot account for this obstruction when $p>2$.

**A marked endpoint.** After deleting a vertex $x$ of maximum positive marked degree, an unmarked path may end with one additional marked request $v$ independent of the others. Put the root at the opposite end. At the last joint node use $N_v$ with one marked neighbour omitted, together with the preceding neighbourhood. Require the row rules above, in particular isolation of the preceding bare neighbours. At the final leaf use $N_v$. The net mark charge is at most $c(N_v)-1$ by (1), strictly below the loss at $x$. Thus the whole path occurs in one maximum even at a tie in the original marked degrees. This extends the [single-point conclusion](MarkedRequests.md#4-consequences-at-first-failure-order).

### A domination obstruction at every marked deletion

Take $H=G-x$ for any marked vertex $x$. Choose independent requests unmarked in $H$ and nonadjacent to $x$ in $G$. Suppose a full-copy tree of independent rows exists, with optional independent enlargements. Write $B$ for the union of these rows. Then either

* an originally bare neighbour of $x$ lies outside $B$, or
* an edge of the original link of $x$ outside $B$ has a supporting tip in $H$.

Indeed the forced maximum avoids $B$ on $P$ and its requests are nonneighbours of $x$. It must block $x$ since it is already of size $C$. Any selected link edge still has a tip by intrinsic safety in $H$. In fact one of these blockers occurs **in that same maximum**. Failure of both tests gives a same-order mark descent. This simultaneous domination test also applies to many mutually incompatible nonconsecutive rows.

## 4. Why a single row can miss the reduction

Use $p\ge2$ disjoint copies of the [five-cycle control](RequestExchanges.md#4-sharpness-of-the-exchange-price), with consecutive independent classes of sizes $1,d+1,d+1,1,1$ for $d\ge1$, and complete joins between consecutive classes. In each copy request the first and fourth singleton. Rank per copy is $d+2$, and containing both requests permits only those two points in that copy. Every independent row misses a maximum, since its support is inside a nonconsecutive pair of classes and a disjoint nonconsecutive pair containing a large class exists. This holds on the union as well.

Use one path with the first requests in copy order, followed by the fourth requests in the same order. Every consecutive pair belongs to different copies. Within a copy the two requests have $(d+1)^2$ length-three paths and their common maximum fails. Thus the single-row avoidance property alone cannot imply the theorem. The order hypothesis does real work.

More strongly take $p=2t$ and use a separate four-request path for every two copies. For any $D$, requiring the corresponding requests costs exactly $2d|D|$ from the original rank. Hence (2) gains $t$ vertices at no increase in cap. This is a linear separation from single independent-row addition. The controls lie below the required Ramsey order.

[Checks](request_trees.py) compare the output conflicts, mark count, exchange reconstruction and the family. The open step is to force a suitable family of requests and rows in a first failure. The proof does not assume unmarked vertices must exist.
