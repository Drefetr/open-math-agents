# Completing the bank and packing both shores

[ExchangePrices](ExchangePrices.md) gave a set of bank points with bipartite exterior links meeting every blocker. We can reach **all but a power-saving exception in the bank**. The part missed by the cover has extra structure. Its links on a common exterior admit a disjoint packing of large matchings and complete bipartite subgraphs. Both sides of each matching have a prescribed adjacency pattern to the same list of exchange partners.

## 1. Setting and result

In a four-clique-free graph $G$ of safe rank $C$, safety excludes original bare edges and triangles. Use $d_F=C-|F|$ and let $c_F(Y)$ be the minimum omissions from a safe $F$ to admit a disjoint safe $Y$. As in ExchangePrices, suppose
$$
        c_E(Y)\le |Y|+d_V+d_E+H
        \quad(V,E\text{ disjoint safe},\ Y\subseteq V).             \tag{1}
$$
Here $n>M(C)$ at the least failing cap, $M(j)=R(3,j+1)-1$, $H=\lfloor C^{1-\epsilon}\rfloor$ for fixed $0<\epsilon<1/2$. Put $\rho=\epsilon/400$, $m=\lfloor C^\rho\rfloor$, $h=\lfloor C^{1-\rho}\rfloor$. Take any original maximum $S$.

There is a common exterior $U$ missing $O(C^{2-20\rho})$ vertices of $G$, with no bare edges to $S$. Let $G_S$ consist of the points of $S$ with bipartite links on $U$. Every blocker of every $x\in U$ on $S$ meets $G_S$. This is precisely the starting conclusion of [ExchangePrices, Section 5](ExchangePrices.md#5-simultaneous-scope-at-ramsey-order), using its displayed exclusion costs with $\delta=20\rho$. Include the final exceptions there in the loss.

Set $D=S-G_S$. More generally use **any one** $D\subseteq S$ such that no edge in $D$ has a tip in $U$. There is a further common $U_2\subseteq U$ missing $O(C^{2-\rho/3})$ vertices of $G$. Except for $O(C^{1-\rho/8})$ points $s$ of $D$, the following hold.

* The link of $s$ on $U_2$ is bipartite. Ignoring isolates, its two shores have **constant complementary** adjacency vectors to $m$ distinct neighbours $t_1(s),\ldots,t_m(s)$ in $U-U_2$. Each coordinate comes from a different bank, the same banks for all $s$.
* One can reserve $h$ disjoint edges in this link per such $s$. The reservations and all the listed neighbours are vertex-disjoint across $s$. At least $\lceil m/2\rceil$ of the listed neighbours see every reserved point on one shore and none on the other. Thus the link in $U$ contains a complete bipartite subgraph with parts of sizes $\lceil m/2\rceil,h$, together with a matching from the large part to another $h$ points.

In particular, with $D=S-G_S$, all but $O(C^{1-\rho/8})$ points of the **whole** maximum have bipartite links on $U_2$. The packing assertion only concerns $D$. The choice of $U_2$ can depend on $D$.

## 2. Free substitutions on the uncovered part

Take a safe bank $W\subseteq U$ and a disjoint safe comparison bank $R$ outside $S\cup W$. Put $b=d_S+d_W+d_R+H$. Clean $W$ against owners in $D$ as in [ExchangePrices, Section 1](ExchangePrices.md#1-finite-statement), deleting at most $4b$ points to leave $W^*$. The bound applies with the full $S$ in (1), even for owners restricted to $D$. Each owner with a blocker left has a common centre of its blockers. Choose one such centre arbitrarily, including either end for a single pair.

Delete the set of all chosen centres from $W^*$ and add **all** of $D$. This is safe. There is no mixed triangle with two owners by the defining property of $D$, and all one-owner blockers were hit. Hence the number of distinct centres is at least $|D|-d_{W^*}$. Keeping one owner per centre loses at most $d_{W^*}$ owners. Write $t(s)$ for this injection. For every subset $J$ of the retained owners,
$$
                       F_J=(W^*-t(J))\cup J
$$
is safe of the same size as $W^*$. In particular no second tip is required.

For $A\ge1$ one can now discard $O(Ab)$ further owners and $O(C^2/A+ACb)$ exterior points, in addition to $S,W,R$, so that
$$
                   c_{F_J}(X)=c_{W^*}(X)                            \tag{2}
$$
for every remaining list $J$ and every safe singleton or pair $X$ of remaining exterior points. Here are the details to account for the simultaneous quantifiers. Comparing through $R$ by (1) bounds the absolute difference by $10b$ for any safe exterior $X$, as in [ExchangePrices, Section 3](ExchangePrices.md#3-from-a-bounded-error-to-exact-equality). Discard exterior points with more than $A$ contacts on $S\cup W^*$ using the degree bound $C$. Greedily take violations for singletons or pairs. Retain only swaps touching their contacts, at most $2A$. Forbid the contacts and both ends of those swaps for future swaps, and exclude exterior neighbours of these forbidden points and the closed neighbourhoods of the candidates. Thus later groups are anticomplete to earlier ones, with disjoint contacts unaffected by the other swaps. On combining all violations of one sign, prices add on both sides. There are at most $10b$ violations per sign. Each forbids $O(A)$ owners by injectivity and costs $O(AC)$ exterior points. This proves (2).

For every edge $xy$ of the link of a remaining $s$ on this exterior,
$$
                    |N(t(s))\cap\{x,y\}|=1.                         \tag{3}
$$
Indeed $xy$ is a safe pair. It forces the omission of $s$ after the swap. If neither end saw $t(s)$, undoing the swap would save one omission, violating (2). Both ends cannot see it by four-clique-freeness.

There is also an actual payment inside the old bank. If $x$ sees $t(s)$, then for **every** minimum omission set on $W^*-\{t(s)\}$ admitting $x,y$, some retained $z$ sees both $t(s)$ and $x$. Otherwise restoring $t(s)$ is free, whereas restoring $s$ costs one. The contact $t(s)x$ is marked by $s$, and $y$ misses $t(s)$, so a triangle with $z$ is the only possible obstruction. Necessarily $z$ misses $s$.

## 3. Parallel choices and one later choice

For an induced remainder after $k$ deletions, its intrinsic maximum is originally safe and its positive deficit $d$ satisfies $M(d)<k$ by smaller-cap comparison and disjoint union. Thus $d=O(\sqrt{k\log(k+2)})$ by [Ramsey growth](RankLoss.md). The neighbourhood bound used above holds because every neighbourhood is safe.

Choose $m$ successive disjoint intrinsic maxima $W_i$ in $U$, and one more for $R$. They all have deficits $O(C^{1-9\rho})$ since the initial loss plus $(m+1)C$ is $O(C^{2-20\rho})$. Apply Section 2 separately to each $W_i$ with $A=\lceil C^{3\rho}\rceil$. **Choose all these banks before shrinking the exterior.** Intersect their good owner sets and good exteriors, excluding all banks. The owner loss is $O(C^{1-5\rho})$ and the resulting $U_1\subseteq U$ misses $O(C^{2-2\rho})$ vertices of $G$. By (3) each edge of the link on $U_1$ joins complementary binary vectors of adjacency to the $m$ centres for its owner. Different components could still use different complementary pairs.

Now take one more intrinsic maximum $W'$ in $U_1$, with deficit $O(C^{1-3\rho/4})$. Apply Section 2 with the same $D,R$ and $A=\lceil C^{\rho/3}\rceil$. Intersect again. This adds $O(C^{1-5\rho/12})$ owner exceptions and leaves $U_2$ with the claimed loss. For each surviving owner the new centre $t'(s)$ lies in $U_1$. Every link edge in $U_2$ has one endpoint adjacent to $t'(s)$ by (3). **That adjacency is itself a link edge in $U_1$.** Hence this endpoint has the complement of the vector of $t'(s)$, and the other has the vector of $t'(s)$. This synchronizes all components, regardless of their number or size.

## 4. Paying for whole matchings at Ramsey order

For any $P\subseteq D$ and any $Z\subseteq U_2$ hitting all link edges on $U_2$ of all owners in $P$,
$$
                   M(|P|)< n-|U_2|+|Z| \qquad(P\ne\varnothing).     \tag{4}
$$
Indeed every intrinsically safe selection on $U_2-Z$ can take all of $P$. There are no bare contacts, no two-owner mixed triangles and no surviving one-owner mixed triangles. Apply comparison at $C-|P|$ and disjoint union. This prices a common cover for **all selections**, independently of (2).

Process the surviving owners in any order. For each greedily take up to $h$ disjoint link edges avoiding every endpoint used previously. Retain even the endpoints of unfinished lists in the used set $Z$. At termination $|Z|\le2Ch$. For every unfinished owner its residual link is empty, so (4) applies with $P$ the entire set of unfinished owners. Thus $M(|P|)=O(C^{2-\rho/3})$ and $|P|=O(C^{1-\rho/8})$. The completed lists have the required disjointness because all the earlier centres lie outside $U_2$ and were injective within their banks. The common complementary vectors give the asserted complete bipartite subgraphs. In fact the induced joins are complete bipartite because each side has a common neighbour in the other and the link is triangle-free.

## 5. Scope

This does not put every point of $S$ into the packing. The missed part $D$ could even be empty. More generally (4) depends on the absence of triangles with two owners. For arbitrary owners those triangles can prevent the simultaneous return even after all individual links are covered. Bipartiteness on $U_2$ also says nothing about odd cycles passing through the discarded vertices. The comparison payment in the alternative to (1) remains distinct from an order gain.

[Checks](bank_completion.py) test the substitution, the need for the two-owner condition, and synchronization across previously unrelated components.
