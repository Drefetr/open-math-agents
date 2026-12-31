# Disjoint disagreements from common choices

The [forest](DiscordantReturns.md) may be a star. We can nevertheless pack disagreements disjoint at **both** base endpoints by going back to the entire family of proposals. The cost grows exponentially in the permitted group size. A binary tree construction shows that exponential dependence is necessary for the underlying excess inequality even at exact local cap.

## 1. Excess versus a transversal of the disagreements

Use the [same notation](DiscordantReturns.md#1-a-forest-for-the-excess). Each proposal $(Y_i,B_i)$ covers the links of its owners with $|Y_i|=|B_i|\le r\le h$. Let $W,B$ be their respective unions. We use
$$
 \tau(R)\ge (1-\lambda)|R|\quad(R\subseteq W),\qquad
 \tau(R)\ge |R|\quad(|R|\le r),\qquad \lambda=1/(2h+2).
$$
Suppose every disagreement $yab$ has $y\in Q$ or $\{a,b\}\cap F\ne\varnothing$, with $Q$ owners and $F$ base points. Then
$$
 \boxed{\quad |B|-|W|\le
   (K_r-1)(|Q|+|F|+\lambda |W|),\qquad
   K_r=\sum_{j=1}^r 2^j 2^{j-1}=\frac{2(4^r-1)}3 .\quad}       \tag{1}
$$
No compatibility between the covers is assumed.

**Counting unmatched owners.** For each $y\in W$ put $H_y=\bigcap_{i:y\in Y_i} B_i$. For $y\notin Q$, $H_y\cup F$ covers $J_y$. Indeed an edge missed by the intersection has opposite endpoints omitted in two different proposals, hence is a disagreement. Take a maximum matching from owners to points of $B$ along $H_y$. Call its $u$ unmatched owners roots.

From each root follow all owner-to-point incidences in $H$, and from points follow only their matched edges back. No unmatched point is reached by maximal cardinality. If $R$ is the set of reached owners, the reached points are exactly $H(R)$, with $|H(R)|=|R|-u$. They and $F$ cover the links of $R-Q$. Hence
$$
 (1-\lambda)|R-Q|\le |R|-u+|F|,\qquad
 u\le |F|+|Q|+\lambda |W|.
$$
This alternating search may leave the starting proposal. Only the next search is local.

**Counting unmatched points.** Fix an order of the edges of each link and an order of the endpoints of each edge. Run the following branching process from each root, with an initially empty set $P$ of points. At the current owner $y$ find the first edge of $J_y$ missed by $P$. If none exists, stop. Otherwise add either endpoint to $P$, recording it as an output. Continue either at $y$ or at the matched owner of this endpoint if there is one. Stop after $r$ additions. There are at most $K_r$ outputs per root, counting repetitions, since the last addition needs no continuation bit.

Every unmatched point of $B$ occurs among the outputs. To prove this, fix one proposal and start from all its roots. Restrict additions to $B_i$, always possible for a missed edge. Restrict moves to matched owners to those in $Y_i$. Let $D$ be all points output in these restricted runs and $R_i$ all owners visited, including owners entered just after the final addition. Then $D$ covers the links of $R_i$. From any visit, simply stay at that owner until its link is covered. If the length limit is reached, $P$ already contains all $r$ points of a size-$r$ image, so that link is covered anyway.

Write $t$ for the number of roots in $Y_i$. There are exactly $t$ points of $B_i$ not matched to $Y_i$, since each matched member has its mate inside $B_i$. Every point of $D$ matched to $Y_i$ brings its mate into $R_i$. Thus
$$
 |D|\ge \tau(R_i)\ge |R_i|\ge t+
                 |\{a\in D:a\text{ is matched to }Y_i\}|.
$$
All $t$ exceptional points must occur in $D$. This includes every globally unmatched point there. The restricted runs are branches of the same global process, which never needs to guess the proposal. Hence $|B|-|W|+u\le K_r u$, proving (1). If full Hall holds on every subset, the term $\lambda |W|$ can be dropped.

## 2. Packing on a single safe selection

Take lists covering the candidate links on one originally safe $Z$ as in [DiscordantReturns, Section 2](DiscordantReturns.md#2-paying-jointly-for-actual-conflicts). Use $\mu=1/2$. Pack the following records disjointly on all three sets of vertices.

* An exterior record uses every vertex of a bare pair or triangle meeting both $W$ and $Z$ within their union.
* A disagreement uses its owner, **both** endpoints of the edge and the one or two candidates supplying its proposals.

For a maximal such packing of size $m$,
$$
 \boxed{\qquad |Z|/2\le (4K_r-1)m+K_r\lambda C .\qquad}           \tag{2}
$$
Indeed discard the at most $2m$ used candidates and their lists. In the remaining unions $W',B'$ all exterior records meet the used owners $Q$, and every disagreement meets $Q$ or the used base points $F$. Each set has size at most $2m$. The surviving candidates can join $W'-Q$. Using the [simultaneous inequality](UniformExchanges.md#1-the-simultaneous-inequality) with cover $B'$ gives
$$
 |Z|/2\le m+|Q|+\lambda C+|B'|-|W'|
       \le 3m+\lambda C+(K_r-1)(4m+\lambda C).
$$
This proves (2). The two candidates supplying a disagreement can coincide. The owner of an exterior record may have been supplied by a different list.

**Using the original cap.** Put $a=C-|A|$. For any originally safe exterior $U$, the cleared cut gives $\tau(U)\ge |U|-a$ by inserting $U$ into $A$ after deleting a cover. Thus in the root count one can replace $\lambda |W|$ by $a$, and the final insertion charges the full candidate weight. The same proof gives
$
                 |Z|\le 4K_r m+K_r a .                            \tag{3}
$
Indeed losing candidates now costs at most $2m$ and losing owners costs at most $2m$. The small exact Hall bound in the branching argument still comes from the weighted optimum.

Let $E$ be all eligible candidates as in [Section 3 of the forest paper](DiscordantReturns.md#3-a-ramsey-order-consequence). If $|E|>M(b-1)$ for $1\le b\le C$, smaller-cap comparison supplies a single originally safe $Z$ of size $b$ in $E$. Thus in the stalled regime with $|E|=\Omega(C^2/\log C)$ and $4^r\min\{1/h,a/C\}=o(1)$ we obtain
$$
                         m=\Omega(C/4^r).
$$
In particular either a linear number of disjoint exterior conflicts or a linear number of disjoint actual owner triangles occur for bounded $r$ and $h\to\infty$. In the latter case the base edges form a matching with distinct owners. They provide one edge each, so this alone does not give several edges per owner. The alternative of too few eligible candidates remains open.

## 3. Exponential loss in (1) at exact local cap

Use a full binary tree of depth $d\ge1$. Put a base point $p_w$ at every nonroot node and an extra base leaf $t_w$ adjacent to $p_w$ at every nonroot internal node. At each level $i=0,\ldots,d-1$ put two adjacent base points $f_{i,0},f_{i,1}$. Join $f_{i,j}$ to $p_{wj}$ for every node $w$ at level $i$, where $wj$ denotes its child of bit $j$. These are all base edges.

Use independent owners. For each internal node $w$ at level $i$, its owner sees both level points, both child points, and, unless at the root, $p_w,t_w$. One additional owner per level sees just the two level points. The base is triangle-free, every edge is supported and the graph is four-clique-free. The node link consists exactly of the level edge, the two corresponding child edges and the private leaf edge when present.

Every subset of owners needs at least its order in cover points. Charge each selected nonroot node its private leaf edge and each selected level owner its level edge. These edges are disjoint. If the root is selected and there is no extra payment, at most one level point per level is used. Starting at the root, follow a bit whose level point is absent. Its child point is compulsory and can have been paid for only by selecting that child as a nonroot internal node. Continue to a leaf, which cannot be paid for. This contradiction proves full Hall. Consequently the base is maximum safe, since the only forbidden sets are owner triangles.

For each root-to-leaf path take its $d$ internal owners and all $d$ level owners. Cover them by the $d$ successive child points on the path and at each level the point of the **opposite** bit. These are proposals of size $r=2d$. Their union contains all owners and all base points except the private leaves. Hence
$$
 |B|-|W|=(2^{d+1}-2+2d)-(2^d-1+d)=2^d-1+d.
$$
Every disagreement touches one of the $2d$ level points, because the private leaf edges are always covered at the node point. Thus a bound linear in transversal size in (1) needs coefficient at least $(2^d-1+d)/(2d)$ even with full Hall.

## 4. Forcing the path with an actual candidate

At each tree leaf $w$ append a fresh base neighbour $q_w$ of $p_w$. For each pair of siblings at depth $d$ add one exterior candidate seeing exactly the four endpoints of their two new edges. Keep the whole exterior independent. The base remains triangle-free and maximum safe. With any candidates selected, charge both disjoint leaf edges per candidate in addition to the node and level charges. The extra unit per candidate pays for the root if needed. With no candidates use Section 3. A single new edge per candidate would fail this argument, since the forced path could end at an already paid leaf.

No tight owner proposal uses $q_w$, which is isolated in all owner links. A tight proposal containing $p_w$ must include the root, since the point is outside all the disjoint node and level charges. It spends exactly one extra point, namely $p_w$. Following absent bits from the root must therefore terminate at this very leaf. All internal nodes of that path are selected. At each level the opposite bit's level point must be present to cover the other child edge, since otherwise following that bit would force a different leaf. Each such level point needs its level owner to pay for it. This accounts for all $2d$ allowed owners and forces exactly the displayed path proposal.

Thus with $r=2d$ every inclusion-minimal list covering a candidate consists of its two sibling paths. All $2^{d-1}$ candidates qualify simultaneously, with no exterior records and at most $2d$ fully disjoint disagreements across these lists. This proves exponential loss even for optimally chosen **irredundant** lists in the local model. Padding lists with unrelated proposals could create other records. The control is below Ramsey order and does not exclude a stronger packing there.

[Checks](disjoint_disagreements.py) test actual links, local searches and the family. The proofs are on paper.
