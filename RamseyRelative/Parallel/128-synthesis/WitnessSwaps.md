# Simultaneous witness swaps and the residual Tutte cut

Work in one minimum-marked first failure of order $M(C)+1$, with $M(c)=R(3,c+1)-1$. Safety always excludes bare edges and triangles in the original four-clique-free $G$ unless an erasure is specified. Start with an actual $(C+1)$-witness $W$ safe in $G-uv$, $T=W-u$, and any safe $Y$ outside $W$. In odd order reserve $D=\{u\}$ as singleton. In even order prescribe $uy_0$ with $y_0$ outside $W$ and reserve $D=\{u,y_0\}$. The anchor may deliver a request.

**Results.** There is a unique largest batch of Hall-tight requests absorbable as representatives with this anchor and a safe residual top. It can be read from any one Hall matching. After optimization, every isolated request in a failed Tutte test must lead to an actual bare contact at $u$ or to spare capacity in the same separator. Independently, two safe requests always arrive on the *original* witness in odd order, and in even order if one is anchored. Allowing one comparison pair at a vertex without bare neighbours forces every exchanged top at a residual obstruction to dominate its exterior by bare edges. The general arrival and safe decoding problems remain open.

## 1. Two different requirements on a swap

Allow $T$ to vary over safe $C$-sets disjoint from $D$ with no bare edge to $u$. The initial top qualifies. By [the matching theorem](RegionExchanges.md#2-order-input-for-the-exchange-proof), $J_T-D$ has a perfect matching, where $J_T=G-E(G[T])$. Restore the reserved pair in even order. In the triangle-free comparison graph consisting of the matching and all original bare edges, $T+u$ is independent. Indeed any triangle in that graph would use a bare edge. The selected region consists of these representatives and their mates. Thus **triangles through $u$ are allowed for this purpose**. We do not assert that a changed selection still witnesses erasure of $uv$.

Put $R=Y-(T\cup D)$. For every $P\subseteq R$,
$$
                 |N_T(P)-Y|\ge |P|,\qquad N_T(P)=N_G(P)\cap T.       \tag{1}
$$
Delete only these nonrequest neighbours from $T$ and insert $P$. Any new forbidden clique would lie in $Y$, proving safety and hence (1). In particular if $|N_T(P)|=|P|$, the entire neighbourhood is disposable. Call such a batch tight. Replacing $N_T(P)$ by $P$ preserves all earlier requests in $T$. The resulting top qualifies exactly when no member of $P$ has a bare edge to $u$.

For a **literal erasure witness** starting at $W$, the tight swap works exactly when $P+u$ is originally safe. Necessity follows since none of the forbidden cliques there uses $uv$. For sufficiency, $v$ cannot lie in $N_T(P)$, since then the new top plus $u$ would be originally safe, contradicting the cap. Indeed all original conflicts in $W$ use $uv$, and $P$ misses the retained top. Now every new edge from $u$ to $P$ keeps its support after erasure because no member of $P$ sees $v$. Edges within $P$ also keep their support. The old part was already safe in $G-uv$, proving the assertion.

## 2. One matching for all tight swaps

Fix any injection $f:R\to T$ along edges. Draw $p\to q$ when $p$ sees $f(q)$. Mark as terminals all requests seeing $T-f(R)$, and as blocked all requests bare-adjacent to $u$. Then
$$
 |N_T(P)|=|P|\quad\Longleftrightarrow\quad
 P\text{ is forward closed and contains no terminal}.
$$
Indeed $f(P)\subseteq N_T(P)$ and the conditions say there is nothing else. Consequently the requests with **no directed path to a terminal or blocked request**, counting paths of length zero, form the largest tight batch for the comparison selection. This set is independent of the injection. For literal swaps one must additionally avoid taking both ends of any pair forming a triangle with $u$. Equivalently take unions of forward closures subject to this joint pair test. Individual feasibility alone would not justify their union.

There is an exact extension beyond tight neighbourhoods. For $P$ without blocked requests, intersect every original forbidden clique in $T\cup P$ with $T-Y$. These projections are nonempty by safety of $Y$ and $T$. Their transversal number is at least $|P|$ by the cap. Equality is equivalent to a size-preserving insertion of $P$ retaining all earlier requests and the anchor, by deleting a minimum transversal. This can succeed even if the neighbourhood test has slack.

Choose a qualifying $T$ maximizing $|T\cap Y|$. Equivalently for the conclusions below, keep making any such improving insertions until none exists. Every nonempty unblocked $P$ now has transversal number at least $|P|+1$, hence also $|N_T(P)-Y|\ge |P|+1$. This optimization uses a single top for every remaining test.

## 3. Where a failed cut must lead

Apply [the anchored Tutte test](SimultaneousArrivals.md#2-one-cut-for-a-minimal-failure) to the pending requests. Its proof uses only safety of $T$, Hall and the perfect matching before suppression, so it applies to the changed selection. Let $L$ be a minimal failure, $S$ a maximal violating set, $P$ the isolated requests, $h=|P|$, $s=|S|$. Then $f(P)\subseteq N_T(P)\subseteq S$. From **each** member of $P$, following arcs only within $P$, one must reach

* a request bare-adjacent to $u$, or
* a request seeing a point of $(S\cap T)-f(P)$.

Otherwise its reachable set would be a nonempty unblocked tight batch. There are at most $s-h$ spare points. In particular if $h=s>0$, every sink strongly connected component on these isolated requests contains a blocked request. A triangle through $u$ alone cannot stop the comparison swap. If $h<s$, any nonempty forward-closed unblocked subset within $P$ must pay the strict transversal bound of section 2 using only disposable neighbours in $S$. This does not give a distinct spare point for each starting request. The argument permits shared destinations and also permits $h=0$.

### Changing the reserved representative

For a stronger test maximize $|Y\cap(T\cup D)|$ over **all** qualifying tops and reservations, including changes of $u$. Break ties by maximizing $|Y\cap T|$. The starting witness shows the domain is nonempty. The fixed-anchor conclusions still hold. Put $b=|Y\cap D|$. The new reservation can include requests, so we keep this term even in odd order.

Take any nonempty pending batch $P$ and any safe top $T'$ obtained by inserting $P$ and deleting $|P|$ points of $T-Y$. This includes *every* tight batch, even those blocked at the old anchor. Write $E=V(G)-T'$ and let $F$ consist of vertices in $E$ with no bare contact to $T'$. Then
$$
\begin{array}{ll}
 |P|+{\bf1}_{z\in Y}< b & (n\text{ odd},\ z\in F),\\
 |P|+{\bf1}_{z\in Y}+{\bf1}_{w\in Y}< b
   & (n\text{ even},\ z\in F,\ zw\in G[E]).
\end{array}
$$
Indeed reserve $z$ or $zw$ with $z$ the new representative. The matching theorem applies directly to $J_{T'}$ after this reservation. The delivered count must strictly decrease because the number in the top strictly increases.

Every such batch must have a bare edge to the old $u$, since otherwise the old reservation still works. Thus $u\notin Y$ by safety of $Y$, and $b\le1$. Since $|P|\ge b$, in odd order **every exterior vertex has a bare contact to the new top**. In even order this holds for every nonisolated vertex of $G[E]$. In either case an exterior vertex with a bare contact is either already bare-adjacent to a retained top point or must see the inserted batch by a bare edge. In particular every displaced point subject to this condition has a bare edge to $P$, since the old top was safe. Also the old $u$ is subject to it in even order because its old mate stays outside. In even order any displaced point escaping this bare-edge test has all its old $J_T$ neighbours in $P$, so it already needs at least $\Delta_1(C)$ distinct neighbours there. This tests the whole exchanged top without assuming that an old mate is still delivered.

**Removing the even exception for the comparison graph.** If adjacency of every class is dispensable, allow just the reserved pair to be a nonedge whenever its representative has no bare neighbour anywhere in $G$. This creates no triangle in the comparison graph. A triangle using that pair would require a bare edge at its representative, and all other matching edges are original. The matching on the remainder and the anchored Tutte proof are unchanged. Optimize again over this enlarged domain. Now if $z\in F$ is isolated in $G[E]$, it has no bare neighbour anywhere and can be paired with any other exterior vertex. The same strict inequality applies, so $F$ is empty in **both** parities.

Consequently at this optimum every size-preserving insertion of pending requests retaining the earlier top requests produces a maximal independent set of the original bare graph. Every displaced vertex and the old representative $u$ must have a bare edge into that very batch. For example, in a saturated cut with $h=s>0$, the $h$ displaced vertices and $u$ together require at least $h+1$ bare incidences into the $h$ isolated requests. The conclusion concerns the comparison selection only. Results using adjacency of every class need their hypotheses checked separately.

## 4. A short separator exclusion at Ramsey order

Here we keep the original witness. Use the notation of [the order bound](SimultaneousArrivals.md#3-ramsey-order-bounds-the-same-cut). Write $p=|D|$, $m=|L|$, $k=s+2-h\ge2$ and $Z=D\cup S\cup L$. The $k$ nonempty remnants after deleting $L$ from the odd components have total ambient rank at most $C$, with no $J_T$ edges between remnants. We have $2k\le m+h+p$ and $|Z|\ge1+3(k-1)$.

Every vertex has degree at least $\Delta_1(C)$ even in $J_T$. Deleting its closed neighbourhood there permits its return since every forbidden clique through it uses a surviving matching-graph edge at it. Smaller-cap comparison gives the bound. We use the [ordinary merge](../111-synthesis/Bridge.md) and $C\ge13$, so $\Delta_i(C)=M(C)-M(C-i)\ge4i$ for $1\le i\le3$ by successive four-point steps.

**A four-point $Z$ cannot contain a bare edge.** Here $k=2$. For the smaller rank $a$ and its remnant $X$, the merge gain is at most three since the remaining order is $M(C)-3$. Thus $a\le2$ by the gain of at least $a+1$ when the larger rank is at least three (two smaller ranks cannot supply the order). At rank one $X$ is a singleton by the cited remnant lemma. It sees all four points, impossible for a bare edge. At rank two
$$
                5\ge |X|\ge \Delta_2(C)-3\ge5.
$$
Such a remnant is a bare pentagon. Indeed internal degrees are at most two since neighbourhoods are safe, and independence is at most two. A triangle would give a safe pair together with a vertex outside the triangle, so the graph is triangle-free and necessarily a pentagon (each vertex has at most two nonneighbours, which must be adjacent if there are two). A supported cycle edge together with its common nonneighbour would be safe. Each vertex therefore needs at least two neighbours in $Z$, and consecutive vertices have disjoint such sets. Complementary two-sets cannot alternate on an odd cycle.

**Even order with one requested anchor.** Failure of the remaining request gives $m=1,p=2$, forcing $k=2,h=s=1$. Its unique top contact is bare since otherwise it could join $T$. This gives the excluded four-point cut, regardless of the edge to $u$.

**Odd order with two requests.** Here $p=1,m\le2$ forces $m=k=2$ and $s=h\in\{1,2\}$. The preceding four-point exclusion handles $h=1$. Otherwise $Z$ has five points and both requests are isolated with neighbourhood union $S\subseteq T$.

There are two disjoint bare edges from the requests to $S$. To see this, a request without a bare contact must see both ends of an edge in $S$ to prevent joining $T$. If the other request sees only one end, delete that end and add both requests, contradicting the cap. If it sees both, all four crossing edges are supported and the requests cannot be adjacent by four-clique-freeness. Again deleting one end suffices. Thus both have bare contacts. If their only bare contacts coincide, deleting that common point and inserting both works unless they form a triangle with the other point. In that event both see both points, and the common bare contact precludes adjacency of the requests. This proves the claim.

The smaller remnant now has rank $a\le3$ by merge, odd order since both requests were singleton components, and size at least $\Delta_a(C)-4$. Rank three would require exactly eight vertices since $M(3)=8$. A singleton cannot see four of the five points across two disjoint bare edges. Rank two leaves a bare pentagon as above. No vertex of it belongs to $T$, since in $J_T$ such a vertex could see only $u$ in $Z$ (the requests see only $S$ in $T$). Every pentagon vertex must see $T$ by maximality, hence must see $S$ since no edge to the other remnant could be suppressed here. Each point of $S$ sees at most two pentagon vertices by bareness. This cannot cover five.

## 5. Regression and scope

In the [connected control](SimultaneousArrivals.md#4-hall-and-every-individual-outward-edge-can-coexist-with-failure), request local 3 and 6 in every attached block. Their combined neighbourhood in the top is exactly local 2 and 5 per block. All requests together with base 0 are safe. The literal swap gives local top $\{0,3,6\}$ in every block. Use local pairs $07,34,65,12$ and any outward base pairing. This delivers arbitrarily many jointly requested vertices even though the old witness fails already on one block. [Checks](witness_swaps.py) exercise the swap and the closure calculation.

These are paper proofs. In even order the pair argument needs an available requested anchor at an erased endpoint. For general requests the unresolved case is a failed cut after all improving insertions, with the destinations in section 3 or no isolated requests. Even delivery of every request would still require a separate safe decoding argument.
