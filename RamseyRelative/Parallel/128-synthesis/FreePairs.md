# Simultaneous arrivals from Ramsey order alone

Fix a minimum-marked first failure $G$ of order $n=M(C)+1$, with $M(c)=R(3,c+1)-1$. Write $B$ for the graph of bare edges and $\beta$ for its maximum degree. Take an actual erasure witness $W$ at $uv$, $T=W-u$, and any originally safe requests outside $W$. As in [Simultaneous arrivals](SimultaneousArrivals.md), reserve $D=\{u\}$ in odd order or prescribe an original pair $uy_0$ with $y_0$ outside $W$ and reserve $D=\{u,y_0\}$ in even order. Let $d$ count requests still pending after this reservation. Put $c=-1$ in odd order and $c=1$ in even order.

**Theorem.** All the requests can be delivered on this same $W$, keeping **every selected pair adjacent in $G$**, whenever either
$$
 n\ge (3d+c+1)C
 \qquad\text{or}\qquad
 n>C+(2d+c)+(3d+c)\beta.                                      \tag{1}
$$
Empty requests always work. There is no connectivity assumption. The comparison is triangle-free, contains every original bare edge and has a full pairing except for the prescribed odd singleton. Only pairs **outside** the selected region may use nonedges of $G$. In particular the first test gives all pending sizes through $\lfloor(M(C)+1)/(3C)\rfloor$ in odd order, and through $\lfloor((M(C)+1)/C-2)/3\rfloor$ in even order. Section 5 also gives the uniform condition $n>3C+c+\beta^2$ for all request sizes.

## 1. Exact freedom off the selected region

Let $R=V(G)-(T\cup D)$. Inside $R$ allow a pair $xy$ exactly when
$$
                         N_B(x)\cap N_B(y)=\varnothing.
$$
Every original edge qualifies. This is the full freedom for a matching whose union with $B$ is triangle-free. Any new triangle would use exactly one matching edge outside $B$ and two bare edges. Keep only original edges between $T$ and $R$, and none inside $T$. For a pending subset $L$, disallow every pair inside $R$ incident to $L$. Call the resulting graph on $T\cup R$ $K_L$.

A perfect matching delivers $L$ by original edges into $T$. Restore the reservation. The representatives $W$ are independent in the comparison graph since $W$ has no original bare edge. The classes they select have exactly the original adjacency property, so all restrictions on those classes in the [conditional decoder](AdjacentClasses.md#4-an-exact-test-for-decoding-a-selected-set) still apply. Nothing about decoding a different selection that uses artificial pairs is assumed.

## 2. Two components must have free exterior vertices

Suppose completion fails and minimize $L$ by inclusion. Let $m=|L|$. With no requests there is an original outward matching by [the top matching theorem](RegionExchanges.md#2-order-input-for-the-exchange-proof). Also $K_L$ has a partial matching covering **all** of $T\cup L$. Indeed the original outward matching saturates $T$ into $R$. The safe set $L$ injects into $T$ by Hall since $(T-N_G(P))\cup P$ is safe for each $P\subseteq L$. Compare the two bipartite matchings. From each missed request the alternating path must end at a nonrequest in $R$, since every top vertex is already matched. Flip these disjoint paths.

Take an inclusion-maximal violating Tutte set $S$, $s=|S|$. As in [the minimal failure proof](SimultaneousArrivals.md#2-one-cut-for-a-minimal-failure), $K_L-S$ has exactly $s+2$ odd factor-critical components, with $L$ disjoint from $S$. Indeed undoing one request restores edges only at that point, so a perfect matching after undoing it can serve at most two odd components beyond those served by $S$. Maximality excludes even components and non-factor-critical odd components by enlarging the cut using Tutte's criterion.

A component containing no free exterior vertex (a point of $R-L$) consists entirely of mandatory vertices. The partial matching above must use an edge from that component to $S$ by oddness. At most $s$ components can do so. Hence **at least two different components contain free exterior vertices**. This step allows the extra pairing freedom to be confined entirely to unselected pairs.

## 3. A cover by actual bare neighbourhoods

Set $Z=D\cup S\cup L$, $z=|Z|$, $e=|Z-T|$. Group the nonempty remnants $X_i$ of the components after deleting $L$ by their former component. Write $U_i=X_i-T$ and $U=\bigcup_i U_i$. For any $x\in U_i$, $y\in U_j$, $i\ne j$, their comparison pair was unavailable. Therefore some vertex $w$ sees both by original bare edges. It lies in $Z$, since otherwise those two edges connect the components in $K_L-S$. In particular
$$
 U_i\times U_j\subseteq
 \bigcup_{w\in Z}(N_B(w)\cap U_i)\times(N_B(w)\cap U_j),
 \qquad U\subseteq\bigcup_{w\in Z}N_B(w).                        \tag{2}
$$
The second statement uses the two free components. All centres and all bare edges are in the original graph. Since $|U|=n-C-e$, we obtain
$$
 n-C-e\le\sum_{w\in Z}|N_B(w)\cap U|
 \le\min\{z\beta,\ zC-\sum_{w\in Z-T}|N_G(w)\cap T|\}.             \tag{3}
$$
Indeed every original neighbourhood is safe by four-clique-freeness and support at its centre. Every vertex outside the top sees it, and $u$ sees at least two top points because the erasure witness contains a triangle through $uv$. Thus the last sum is at least $e+1$.

## 4. The order calculation

Write $p=|D|$ and $h$ for the number of singleton request components. They have all their top neighbours in $S$, so $h\le |S\cap T|$. The number of nonempty remnants is $k=s+2-h\ge2$. The [Ramsey remnant bound](SimultaneousArrivals.md#3-ramsey-order-bounds-the-same-cut) still gives $2k\le m+h+p$. Here are the hypotheses behind its reuse.

* All original edges except those inside $T$ remain between surviving vertices after removing $Z$. Original forbidden cliques are therefore connected in the matching graph, so the ambient safe ranks $a_i$ of the remnants sum to at most $C$.
* A rank-one remnant still has size one. A two-point remnant would be a bare edge with at most one top endpoint. Its old odd component would need a request, having degree at most one there since requests can only see top points. This contradicts factor-criticality.
* Thus exactly the same ordinary merge and smaller-cap comparison give $n-z\le M(C)-3(k-1)$. Substituting $s=k+h-2$ yields the claim.

Since $h\le m\le d$,
$$
 z=p+m+k+h-2\le3d+c,\qquad e\le p+m+k-2\le2d+c.
$$
Equation (3) forces both $n\le C+(3d+c)C-1$ and $n\le C+2d+c+(3d+c)\beta$. This proves (1).

## 5. What a larger obstruction requires

The same cover imposes a simultaneous product bound. For disjoint groups of remnants $I,J$, write $U_I=\bigcup_{i\in I}U_i$ and $a_I=\sum_{i\in I}a_i$. Each centre contributes at most $a_I$ neighbours in $U_I$ by safety, so
$$
 |U_I||U_J|\le\sum_{w\in Z}|N_B(w)\cap U_I|\,|N_B(w)\cap U_J|
                  \le z a_I a_J.                               \tag{4}
$$
For example if $|U|>C\sqrt z$, some remnant has $|U_i|/a_i>\sqrt z$, and the entire complement then has density below $\sqrt z$ by (4). Also each $x\in U_i$ must cover $U-U_i$ through its own bare neighbours in $Z$. Hence $|U-U_i|\le\beta(\beta-1)$ whenever $U_i$ is nonempty.

### A uniform criterion for every request size

In fact $|U|\le\beta^2$, and this uses both sides at once. Split the remnants into two groups with nonempty free sets of sizes $a,b$. Put $r_w,s_w$ equal to the numbers of bare neighbours of $w\in Z$ in these two free sets. Then
$$
 ab\le\sum_w r_ws_w
 \le \beta\sum_w\frac{r_ws_w}{r_w+s_w}
 \le \beta\,\frac{(\sum_w r_w)(\sum_w s_w)}{\sum_w(r_w+s_w)}
 \le \frac{\beta^2 ab}{a+b}.                                    \tag{5}
$$
Omit zero denominators. The middle inequality is Cauchy applied to $\sum r_w^2/(r_w+s_w)$ after subtracting from $\sum r_w$. The last step uses monotonicity in both totals and the degree bounds $a\beta,b\beta$. Thus the third delivery test is
$$
                         n>C+2d+c+\beta^2.
$$
In particular **$n>3C+c+\beta^2$ suffices simultaneously for the entire range of safe request sizes**, since $d\le C$. Each request set may use its own pairing.

Equality $|U|=\beta^2$ is restrictive. Every free point sends all $\beta$ bare contacts to $Z$. Every centre meeting $U$ sends all $\beta$ bare contacts to $U$, hence exactly $\beta^2$ centres meet it by counting incidences. Their contacts on the two sides have ratio $a:b$ by equality in Cauchy. Every cross pair has exactly one common centre. These conclusions apply to every nontrivial grouping of the same cut.

[Checks](free_pairs.py) test the cover, the matching criterion and the connected control. In the [previous family](SimultaneousArrivals.md#4-hall-and-every-individual-outward-edge-can-coexist-with-failure) request 3 and 6 in every attached block. With at least two blocks keep the original witness, pair local $2$ to $3$, $5$ to $6$ and $0$ to $1$. Pair local $4$ to the next block's $7$ cyclically. These last pairs have no common bare neighbour since neither endpoint has a link to the base. This handles the full family from two blocks onward without a witness swap. One block alone leaves both free vertices inside it and the old failure persists because the block has diameter two with all edges bare and every base exterior point is needed by the base top.

These are symbolic paper arguments. The product and cover conditions have not ruled out all larger requests. Delivery gives a region in which to seek safe representatives. It does not establish their existence.
