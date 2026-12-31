# Three selections before assigning any shared tip

The two-pivot clauses of [SafePivotBlocks](SafePivotBlocks.md) allow a choice of owner. Ramsey order gives an obstruction with the opposite quantifiers. Fix **three actual exterior selections first**. Even if an adversary now assigns every crossing triangle to either of its pivots, almost all pivots can receive records with disjoint selected exterior parts. For a neighbourhood, the assignment can depend on which link edges acquired second tips in these very selections.

## 1. Uniform matching theorem

Take a four-clique-free graph $G$ of safe rank at most $C$, with bare edges and triangles forbidden. Let $P$ be any safe set of size $p$. Fix disjoint safe sets $S_1,S_2,S_3$ outside $P$, of sizes $C-h_j$. No safety assumption on their union is made. Set $h=\lfloor(h_1+h_2+h_3)/3\rfloor$.

On each $S_j$ take all original forbidden cliques in $P\cup S_j$. Each crosses. Assign each to **one** of its pivots, freely if it has two. A record is the entire exterior part, a singleton or a pair, labelled by that owner.

**Theorem.** For every assignment there is a matching of records with distinct owners of size at least $p-h$. All exterior parts in the matching are disjoint. The other pivot in a two-pivot triangle is not reserved. If each $S_j$ is intrinsically safe in an induced graph outside $P$, each selected exterior pair has a supporting tip there outside $S_j$. Supporting tips need not be distinct.

**Proof.** For $A\subseteq P$ take the records owned in $A$ on board $j$. Any transversal $Z\subseteq S_j$ of these records makes
$$
                        A\cup(S_j-Z)
$$
safe in $G$. A forbidden clique there would have **all** its pivots in $A$, hence its assigned owner in $A$ regardless of the choice. Thus the record cover number is at least $|A|-h_j$. This step works even though many records owned in $A$ may also use a pivot outside $A$.

Pad each singleton by a private leaf. This preserves both covers and matchings. By the [labelled matching lemma, Section 2](SelectionLayers.md#2-a-matching-lemma-for-several-lists), the matching size is at least
$$
 \min_{A\subseteq P}\left(p-|A|+
               \sum_{j=1}^3\left\lceil\tau_j(A)/3\right\rceil\right)
 \ \ge\ p-\left\lfloor\frac{\sum_j h_j}{3}\right\rfloor .
$$
Here $\tau_j(A)$ is the indicated cover number. Only the general cover term of that lemma is used. The previous application assumed independent pivots. This version uses an arbitrary safe shore and permits the ownership choice after the boards are fixed.

## 2. Where the fixed selections come from

Work at [maximum order](DistanceRecovery.md) $n=L(C)>M(C)$ at the least failing cap. Write $B(d)=n-M(C-d)$ for $1\le d\le C$. Delete $P$ and any exterior veto $Y$. Pick the three selections successively, physically removing earlier selections. Depths $0\le h_j<C$ are available whenever
$$
        p+|Y|+\sum_{i<j}(C-h_i)<B(h_j+1) \qquad (1\le j\le3).       \tag{1}
$$
Indeed the remaining order exceeds $M(C-h_j-1)$. Trim an intrinsic selection to $C-h_j$. The supporting tip of each selected pair is outside $P,Y$ and every selection up through its own, though it might occur later. All three selections are safe in the original graph.

This is a common test for **all** assignments and orders. At equal depth it costs $p+|Y|+2(C-h)$, independently of the number of potential owners. For $|Y|=O(C)$ one can take $h=o(C)$ by $B(d)>M(d)$ and $M(d)/d\to\infty$ ([elementary construction](ReturnSlots.md#2-a-recovery-theorem)). For instance take the first $d$ with $M(d)\ge 3C+|Y|$, and $h=d-1$, for large $C$. Thus linear-sized safe pools lose only a vanishing fraction. For smaller pools use (1) directly. A failed attempt to obtain a selection under (1) is itself a smaller-cap contradiction.

## 3. An ordered forest and a joint deletion test

On the same three selections let $L$ on $P$ consist of edges with a tip in at least one $S_j$. It is triangle-free. Order $P$ arbitrarily and assign each two-pivot triangle to its later pivot. In the resulting matching draw an arrow from the earlier to the later pivot of each selected two-pivot triangle. These arrows give a forest since indegree is at most one and a last vertex on a cycle would have two incoming arrows. Each arrow has its own selected tip. Each root except at most $h$ has a one-pivot record. Its selected points are disjoint from every arrow tip and every other root record.

One can prescribe **any independent set of $L$** to be roots by placing it first. This set may contain many adjacent vertices of $G[P]$. A proper colouring of $L$ ordered by colours bounds the length of every directed path by the number of colours minus one.

Here is a version allowing a further veto $Z$ inside the three selections, chosen after seeing them. Form $L_Z$ using only tips outside $Z$. For any $A\subseteq P$ choose a maximum independent set $I$ of $L_Z[A]$. Order $I$ first and discard matching records touching $Z$. At least
$$
                  \alpha(L_Z[A])-h-|Z|                              \tag{2}
$$
different pivots of $A$ have disjoint one-pivot records avoiding $Z$. Indeed no surviving arrow can end in $I$. The rest of the surviving matching still serves at least $p-h-|Z|$ pivots in total. Veto here concerns selected points only.

For the stronger **cover** test, let $Z_j\subseteq S_j$ hit every one-pivot record of $A$ there and put $Z=\bigcup Z_j$. For every $A'\subseteq A$ let $D(A')$ be the set of remaining selected tips on edges inside $A'$. Then
$$
             |Z|+|D(A')|\ \ge\ 3|A'|-\sum_j h_j.                   \tag{3}
$$
On each board delete $Z_j$ and those tips. All of $A'$ returns. This counts a shared tip only once. In fact if $I$ is independent in $L_Z[A]$, each board separately gives $|I|\le h_j+|Z_j|$. Thus
$$
              |A|\le M\left(\min_j(h_j+|Z_j|)\right).              \tag{4}
$$
Both alternatives are actionable on the same selections. Scarcity of one-pivot contacts forces many actual tips by (3) and a graph of small independence by (4). These are separate requirements since many tips can support one edge.

## 4. Neighbourhoods in the original graph

Set $P=N_G(x)$ and include $x$ itself in $Y$. This is safe by four-clique exclusion and the tip $x$ on every internal edge. Now every arrow $i\to j$ with tip $v$ gives a diamond on $x,i,j,v$ since $xv$ is absent. Each one-pivot pair $vw$ at $i$ gives a diamond on $i,v,w,z$ with its surviving support $z$ outside the closed neighbourhood. The tips $i,z$ cannot be adjacent. The remaining records are paths $x,i,v$ with $iv$ originally bare.

Consequently on the very same selections, **any subset of neighbours spanning no edge with a selected second tip** can demand one-pivot records at all but $h$ of its vertices. In particular this holds for subsets spanning only edges uniquely supported by $x$, even if their induced graph has small independence. At a vertex of degree $\Omega(C)$ the whole forest has $\deg(x)-o(C)$ served vertices. A minimum degree $\Omega(C)$ region from [TwoScales](TwoScales.md) therefore gives this conclusion at each of its vertices using the original graph. The selections can depend on $x$, and no residual edge is treated as intrinsically bare.

## 5. What can be forced on one selection

Take just one $S$ of deficit $d$ and any ownership assignment. Let $m$ be the maximum matching size using **only singleton records**. If $r=p-d-m>0$, take a minimum bipartite cover of that matching problem, consisting of $D$ pivots and $Z$ selected points, $|D|+|Z|=m$. Put $A=P-D$.

There is no two-pivot triangle between $A$ and $S-Z$, since its owner and its tip would be uncovered. There is no bare edge between them either. Therefore the one-pivot pairs in $S-Z$ belonging to any $J\subseteq A$ have cover number at least $|J|-d-|Z|$. The three-copy argument of [SelectionLayers](SelectionLayers.md#3-one-selection) supplies at least
$$
                  |A|-d-|Z|=r
$$
distinct pivot labels with pairs in three matchings, hence $\lceil r/3\rceil$ with mutually disjoint pairs. If $S$ is intrinsic off the closed neighbourhood these give that many diamonds of the second type with distinct pivots. Even if supports coincide, no support can be any of the selected endpoints.

The **worst** singleton shortfall over all choices of owner has an exact description. For $A\subseteq P$ let $W_S(A)$ consist of selected bare neighbours of $A$ and selected tips on edges internal to $A$. Then
$$
            \max_{\rm owners}(p-m)=
                      \max_{A\subseteq P} (|A|-|W_S(A)|).
$$
Indeed the left side is the largest Hall deficiency. For fixed $A$, route every triangle with just one of its two pivots in $A$ to the other pivot. This realizes exactly $W_S(A)$ as the singleton neighbourhood. Thus the forced pair alternative can be applied without guessing an ownership.

## 6. Repeated diamonds at a large neighbourhood

Keep $P=N(x)$, $p=|P|$. Let $Y$ consist of $x$, all exterior bare neighbours of $P$, and every exterior tip on an edge of $G[P]$. Put $m=p-h>0$ for an integer $0\le h<C$. If
$$
        p+|Y|+2(C-h)+3m(q-1)<B(h+1),\qquad q\ge1,                  \tag{5}
$$
then there are $q$ rounds of $m$ diamonds of the second type. In each round all pivots are distinct and the $2m$ endpoints are distinct, drawn in pairs from three intrinsic selections of size $C-h$. **Across rounds** all exterior resources, including the chosen supports, are disjoint. Within a round a support can repeat and can be a selected point on a later board.

Indeed start each round by vetoing $Y$ and the exterior resources reserved in earlier rounds. Only one-pivot pairs are left. Use the theorem at equal depths, trim to $m$ records, choose one actual surviving support per pair and reserve the resulting at most $3m$ points. Restore all other points before the next round. This explains why the two full selections in (5) are charged just once in the budget. In particular at most $2h$ pivots occur in fewer than half the rounds, since the total number of absences is $qh$.

There is a uniform asymptotic consequence. Suppose $p\ge\eta C$ for fixed $\eta>0$ and $|Y|=o(C^2/\log C)$. For any fixed $0<\epsilon<1$ put $h=\lfloor\epsilon p\rfloor$. Then $B(h+1)>M(h+1)=\Omega_{\eta,\epsilon}(C^2/\log C)$ by the [Ramsey estimate used in RankLoss](RankLoss.md#1-the-price-through-a-vertex). Thus $q=\Omega_{\eta,\epsilon}(C/\log C)$ is possible. This gives $\Omega_{\eta,\epsilon}(C^2/\log C)$ disjoint exterior pairs in one graph, with all but $2\epsilon p$ pivots receiving $\Omega_{\eta,\epsilon}(C/\log C)$ distinct supports each.

A local sufficient condition is that the bare exits of $P$ meet $o(C^2/\log C)$ exterior vertices and every edge incident to $P$ has at most $D=o(\sqrt{C/\log C})$ tips. Indeed each pivot has degree at most $D$ inside $P$ by counting tips of its edge to $x$. At most $pD^2/2$ exterior tips arise from internal edges. The bound on tips is needed only for the edges at $x$ and inside $P$. In applying this test one must count tips in $G$, even if the centre was found in a residual graph.

## 7. Controls and limits

In a four-cycle with a private tip on each edge and no other edges, the four cycle vertices form a safe pool. The tips are an intrinsic exterior maximum. With cyclic ownership the singleton matching has size four. Assigning to one bipartition class gives size two. The total cap is six since the chosen cycle vertices contribute their number minus the number of induced edges over the four tips, at most two. This attains the one-board bound $p-d=2$ in the adverse orientation. Disjoint copies make the ownership gap unbounded.

For the pair alternative take disjoint triangles with one pivot per triangle and give each opposite edge a second tip with a private leaf. The opposite edges together with the leaves form one intrinsic exterior maximum at the full cap of three per module. There are no singleton records and each label needs a supported exterior pair.

The argument leaves open a full matching on one selection, disjoint supporting tips, and the existence of a centre violating the resulting prices. The controls lie below Ramsey order. [Checks](pivot_forests.py) test adverse ownership, the cover bound, and disjoint records on three fixed selections.
