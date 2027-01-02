# Paying for new sites with forced omissions

A contact dropped from a row can itself exclude several pivots. One deletion from the selected set restores all those pivots. Keeping the contact in the graph also constrains **which** vertex covers the selection can realise. We obtain an order gain even where a cover can match all its members to distinct untested contacts and every full-neighbourhood request construction on the same pivots loses or ties.

## 1. The price

Work in one four-clique-free $G$ of safe rank at most $C$. Safety excludes bare edges and triangles. Put $k=L(C)-|G|$ with $L(C)$ the maximum possible order. At a smaller cap below the least failure one uses $L(C)=M(C)$, the triangle-free Ramsey order. For a maximum-order first failure $k=0$.

Take independent pivots $A$, a preliminary physical deletion $Y$ outside $A$, and $W=V(G)-(A\cup Y)$. Use a triangle-free graph $F$ on $A$, requiring that for every edge its ends have no common neighbour in $W$. Choose an originally safe row $R\subseteq W$. Its tests are its induced isolates as singletons and its induced edges as pairs.

For each pivot, list all original bare neighbour singletons in $W$ and pairs in $W$ completing an original triangle with that pivot. Choose $X\subseteq W$ meeting every listed blocker that contains no row test. In particular $X$ need not be independent. **Leave $X$ in the graph.** For $S\subseteq X$ let
$$
 B(S)=\{i\in A:\text{some listed blocker at }i\text{ is contained in }S\}.
$$
Thus even a pair inside $S$ can force a pivot out. It is safe to use just the bare incidences as a lower bound on $B$. Write $\tau$ for vertex cover number and put
$$
 d=C-\max\{|U|:A\subseteq U,\ U\text{ originally safe}\}.
$$
Take the minimum below over all originally safe $S\subseteq X$ containing no row test, including the empty set. Define
$$
 \boxed{\displaystyle
 p=\min_S\left(|B(S)|+\tau(F[A-B(S)])-|S|\right).}                 \tag{1}
$$
A nonnegative number of sites up to $d+p$ may be installed. In particular
$$
                         d+p\le k+|Y|.                              \tag{2}
$$
No assumption on additivity of conditional deficits is used.

**Proof.** Keep $G-Y$, add $F$, and attach the independent sites each just to $R$. The new pivot edges are bare by the common-neighbour test, independence of $A$, and triangle-freeness of $F$. No site sees a triangle or supports an original bare edge. Thus the graph is four-clique-free and the old part $T$ of any safe output selection is originally safe.

If a site is used then $T$ passes the row. Put $S=T\cap X$ and $U=A-T$. Now $U$ is a vertex cover of $F$ containing $B(S)$. Its minimum possible size subject to these two conditions is $|B(S)|+\tau(F[A-B(S)])$. Removing $S$ from $T$ and inserting $U$ gives an originally safe set through $A$. Every active blocker met $S$ and independence rules out conflicts using two pivots. Hence
$$
               |T|+|U|-|S|\le C-d,\qquad |T|\le C-d-p.
$$
This proves the claim, since the branch without sites already has the old cap. The operation gains $d+p-|Y|$ vertices when $d+p\ge0$. Only $Y$ is physically deleted. All returns are inside one original graph.

The formula is exact for the two restrictions on the cover, which need not describe all actual selections. It reduces to the common full request of [CoverRequests](CoverRequests.md) at $X=\varnothing$, with the additional conditional credit. The matching bound of [SharedBlockers](SharedBlockers.md) prices lost returns. Here even one charged contact can make the *minimum cover that must be returned* larger.

## 2. Expansion or a common obstruction

If $|B(S)|\ge \rho |S|$ for all admissible $S$, with $\rho\ge1$, then
$$
               p\ge \left\lceil (1-1/\rho)\tau(F)\right\rceil .     \tag{3}
$$
Indeed the cover before subtracting $|S|$ costs at least both $\tau(F)$ and $\rho|S|$. In particular strict expansion $|B(S)|>|S|$ on nonempty admissible sets makes even one edge profitable at zero slack.

A convenient certificate is two distinct bare owners per point of $X$, with no owner reused across points. This gives $\rho=2$. More generally any fractional allocation from bare owners of unit capacity supplying $\rho$ per point works by summation. No restriction on the remaining owner incidences is needed.

Consequently in a maximum-order extremizer, if $Y=\varnothing$ and the row admits such strict expansion, **every two pivots have a common neighbour**. Otherwise use that pair as the only edge of $F$. Conversely whenever $d+\tau(F)>k+|Y|$, some nonempty admissible $S$ satisfies both
$$
 |S|\ge d+\tau(F)-k-|Y|,\qquad
 |B(S)|+\tau(F[A-B(S)])\le |S|+k+|Y|-d.                            \tag{4}
$$
At zero slack with no preliminary payment this forces a genuine shortage if $d>0$, and at equality $|B(S)|=|S|$ the forced owners already cover $F$. One must retain the same $S$ for both tests.

For [PacketLaw §5](PacketLaw.md), if each omitted point has at least two bare owners and each pivot loses at most one contact, the exchanges thus give an order gain whenever there is a disjoint-neighbourhood pair. **Other shared neighbours may stay in the row.** A simple symbolic application chooses a nonempty independent set of pivots, drops contacts until their joint row is safe with the retained bare neighbours isolated, and checks the bare-owner allocation on the dropped points. Checking only the matching of a free choice of cover to the dropped points can miss the gain.

### Simultaneous matching in the forced cover

There is a local improvement to (1) when a large number of irrelevant contacts depress its minimum. For each admissible $S$, use covers $U$ of $F$ containing $B(S)$. For each pivot in $U$, consider the listed blockers without a row test whose intersection with $X$ is contained in $S$. Project each of these blockers to any one point of that intersection, which is nonempty. Draw its incidence with the pivot, giving a bipartite graph $J$ on $U,S$.

For this choice of $S,U$ one can replace the price $d+|U|-|S|$ by
$$
       \max\left\{d+|U|-|S|,\ |U|-\min_{\rm projections}\nu(J)\right\}.
$$
Minimise the result over the specified $S,U$. Indeed on the actual selection every active blocker has an incidence. For any projection take a minimum vertex cover of $J$. Drop its right points from $T$ and insert all the pivots of $U$ outside its left points. The resulting original safe set has size $|T|+|U|-\nu(J)$ by bipartite matching-cover duality. Thus both bounds hold together. This version never pays less than (1) with its conditional credit.

In fact set $h_0=k+|Y|$ and install $h_0+1$ sites. By maximum order there must be a safe excess using a site. Its old part $T$ has size at least $C-h_0$. Consequently (4) holds on the **actual** $S=T\cap X$ when its hypothesis holds. Simultaneously $U=A-T$ contains $B(S)$, covers $F$, and every projection of even just the **active** blockers matches at least $|U|-h_0$ members of this same cover into $S$. In the zero-slack, no-payment case every missing pivot must therefore have its own distinct contact on one original maximum, including the extra pivots excluded by the contacts themselves.

## 3. A sharp separation with every vertex in a maximum

Fix $r\ge1$. Make $r$ blocks. A block has two main pivots $a,b$ and $r$ pairs of further pivots $c_i,d_i$. Use $ab$ as the designated pair, initially nonadjacent. Give each main pivot its own pendant alternative. For each $i$ give $c_i,d_i$ two common neighbours $x_i,z_i$ forming a four-cycle. Add $ax_i$. Add a point $p_i$ seeing $b,x_i$ and give it its own pendant leaf.

Let $h=r(2+2r)$ count all pivots. For each unordered pair of distinct pivots other than the $r$ designated pairs, add $K=M(h)+1$ points each seeing the pair, each with its own pendant leaf. One may take $K=h(h+3)/2+1$ instead by the elementary bound $M(h)\le h(h+3)/2$ (delete a vertex and its at most $h$ neighbours and induct). There are no further edges.

The graph is connected and triangle-free. With $L$ leaves at the $p_i$ and the added common neighbours, excluding the main alternatives, we have
$$
                           C=h+L,\qquad d=0 .
$$
Each four-cycle contributes at most two, each main pair of a pivot and its alternative contributes at most one, and each auxiliary pendant pair contributes at most one. All pivots with all $L$ leaves attain the bound. All vertices occur in maxima. With both main alternatives selected every four-cycle can take either shore. To take one auxiliary pendant parent choose alternatives and shores missing both its neighbours, then replace its leaf by that parent. For $p_i$ take the pivot shore of its four-cycle. For a common neighbour take every nonpivot shore.

Take $F$ to be the $r$ designated edges, whose ends have no common neighbour. Take $X$ to consist of the $x_i$ in all blocks and $R=N_G(A)-X$. This row is independent. All untested blockers are covered by $X$. For a block with $s>0$ points chosen from $X$, the forced owners there are $a$ and $2s$ further pivots. After subtracting $s$, the contribution is $1+s$. A block with no point chosen contributes one from the residual cover. Thus (1) pays **exactly $r$**. The graph with $r$ new sites has cap exactly $C$. Take all sites, all $L$ leaves and all pivots except the $a$ points. One more identical site would break the cap.

The cover consisting of all $a$ points can be matched to distinct $x_1$ points in the respective blocks. Even these selected contacts can coexist with a site, but then the $c_1,d_1$ points are compulsory extra omissions. Paying just $\tau(F)-|X|$ or minimising the cover size minus the matching rank on its labels gives no positive certificate.

### All full requests on the same pivots

Allow arbitrary preliminary deletions outside $A$, an arbitrary legal graph of added pivot edges, arbitrary full requests and an arbitrary triangle-free site template as in [CoverRequests §§1–2](CoverRequests.md), using its matching decoder. There is no positive net gain.

The site graph has independence number at most $h$ by the decoder, hence order below $K$. Paying $K$ deletions cannot help. Below that bill only designated pairs can receive an edge, since all others retain a common neighbour. No two sites have disjoint rows. Every site must request both ends of some installed edge, or the complement of its request would be a vertex cover avoiding it. Requests sharing a pivot retain a common contact by the $K$ copies on a nondesignated pair through it. Disjoint requests contain a nondesignated pair across them with a surviving common neighbour. Thus the sites are mutually nonadjacent and there are at most $r$ by the matching decoder on a cover taking one end per installed edge.

Even a single site requests both $a,b$ in some block. The full row therefore requires deleting at least one of $x_i,p_i$ for **each** $i$ of that block since these are edges inside the two full neighbourhoods. This costs at least $r$, proving the claim.

The family is below Ramsey order. The separation concerns this specified decoder on the same pivots. It does not assert resistance to other openings. [Checks](cover_gain.py) verify the price on general small inputs and test the construction. The unresolved step is to force sufficient owner expansion and legal added edges together at first-failure order.
