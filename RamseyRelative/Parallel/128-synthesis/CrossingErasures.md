# Crossing erasures and simultaneous pivot obstruction

**Result.** Freeze one witness for each erased mark in a minimum-marked first failure. Every common selection resisting a pool has to pass exchange tests against this entire fixed family. At zero deficit each missed mark forces an alternating path through the selection. At positive deficit a disconnected exchange forces gains on both sides. The gains, shared omissions and available pivot returns all compete for the same deficit. A cut test converts failure of the paths into a one-label tie or a strict repair.

The partition gap also constrains the ambient orders. A gap of one for a partition crossed by a mark requires exactly two pieces. If both ranks are below the cap, both pieces have full order at their ranks and the smaller side is regular. There are additional restrictions for partitions obtained from a surviving near-maximum.

This continues [Pooled returns](PooledReturns.md), [Depth refinement](DepthRefinement.md) and [Simultaneous ownership](SimultaneousOwnership.md). The proofs do not assume that any triangle is sharp.

## 1. Fix the erasures before choosing any pools

Let $G$ be a finite simple $K_4$-free minimum-marked first failure of order $M(C)+1$, where $M(c)=R(3,c+1)-1$. A mark is an edge in a triangle. A safe set contains no bare edge and no triangle. Write $s(W)$ for the rank in $W$ with all witnesses frozen in $G$. A set safe after vertex deletion is safe in $G$. When claiming that a set survives a deletion we check the reverse direction separately.

For every mark $e=xy$ choose **once** a set $S_e$ of size $C+1$ safe in $G-e$. Otherwise erasing $e$ would decrease marks at the old cap. No old bare edge can occur in $S_e$. Its original triangles are nonempty and all contain $e$, so $x,y\in S_e$. Every other internal edge has an actual supporting tip **outside** $S_e$ in $G-e$, since $S_e$ is triangle-free there. Fix one such tip per edge. This remains true when several original triangles share the erased edge.

Thus $S_e-x$ and $S_e-y$ are original tops, also intrinsically safe in $G-x$ and $G-y$ respectively. For any $X\subseteq S_e$ containing at least one endpoint, $S_e-X$ survives in $G-X$.

For a partition into nonempty pieces $W_i$ put $a_i=s(W_i)$ and $\gamma=\sum_i a_i-C$. Whenever $e$ crosses,
$$
        S_e\cap W_i\text{ is safe in }G,\qquad
        \sum_i(a_i-|S_e\cap W_i|)=\gamma-1.                       \tag{1}
$$
In particular $\gamma\ge1$. The same $S_e$ supplies (1) for every partition separating its endpoints.

## 2. A tight exchange in every independent pool containing an endpoint

Let $X$ be independent of size $r$, $x\in X$, $e=xy$ marked. Necessarily $y\notin X$. In this section take the **ambient** outside trace $T=S_e-X$; it need not survive intrinsically if $X$ also deletes support points outside $S_e$. For an outside selection $U$ safe in $G$, write
$$
 A_X(U)=\{v\in X:U+v\text{ safe in }G\},\qquad B_X(U)=X-A_X(U).
$$
Every member of $A_X(U)$ can return simultaneously. Hence $|U|+|A_X(U)|\le C$.

There is an exact unit exchange at the same two traces for every such $X$:
$$
 \begin{aligned}
 A_X(T)&=(S_e\cap X)-\{x\},\\
 A_X(T-y)&=S_e\cap X.                                             \tag{2}
 \end{aligned}
$$
Indeed the indicated inclusions follow from the two tops, and both exhaust the rank bound. The point $y$ switches precisely $x$ from available to blocked. Every member of $X-S_e$ is already blocked without $y$. If $X\subseteq S_e$ then $T$ is intrinsic with exactly one blocked pivot, and $T-y$ with none. These are prescribed traces, not necessarily the near-maxima resisting a proposed row.

Put $a_0=s(V(G)-X)$. The cut gap $r+a_0-C$ equals the minimum of
$$
                     |B_X(U)|+a_0-|U|
$$
over ambient-safe outside selections $U$, by maximizing their simultaneous returns. Both traces in (2) attain it. In particular each marked neighbour of each pivot has a private unit change in this **same** minimum table. If several pivots share a neighbour $y$, their ordered pairs of traces in (2) are distinct since their changes are distinct. No assertion that their minimizing selections coincide is needed.

## 3. Compare every erasure to one surviving selection

Take any safe $T$ of size $C-d$ in $G$, for instance a common selection surviving the deletion of a pool and missing specified contacts. For each mark $e=xy$ with both endpoints outside $T$ put
$$
        P_e=S_e-T,\qquad Q_e=T-S_e,\qquad |P_e|-|Q_e|=d+1.
$$
Build a bipartite graph on $P_e,Q_e$. Join two opposite points when they lie together in a bare edge or a triangle contained in $S_e\cup T$. Keep isolates. This uses actual original forbidden sets. The graph can be smaller than the graph of all crossing adjacencies.

For any component $K$ put $g_K=|P_e\cap K|-|Q_e\cap K|$. Switching a collection of components means replacing their $Q_e$ points in $T$ by their $P_e$ points. Every mixed forbidden set would require points on opposite sides of one component. A forbidden set entirely in $S_e$ contains both $x,y$. Thus **every switch omitting at least one endpoint is safe**. The converse need not hold.

**Component theorem.** Every $g_K$ is nonnegative. If $x,y$ are in distinct components, each of those components has gain at least one. All gains sum to $d+1$.

For a component containing neither endpoint, start at the top $S_e-x$ and reverse that component. The result is safe by the same mixed-conflict argument, since $x$ stays absent. Its size is $C-g_K$. For a component containing an endpoint, switch all *other* components from $T$. The result is safe and has size $C+1-g_K$. This proves the assertions, including gain at least one for the common endpoint component when there is one.

**Path at zero deficit.** If $d=0$, both endpoints must belong to one component, so there is a path from $x$ to $y$ alternating between $S_e-T$ and $T-S_e$. In fact it can be taken alternating between two matchings. The two tops $S_e-x,T$ have a perfect matching of their differences using mixed conflicts: a deficient subset on one side could replace its neighbours in the other top and enlarge it. Use the same argument for $S_e-y,T$. Superposing the two matchings gives the desired path. This is independent of how many tips of $e$ lie in $S_e$. If $T$ misses all common neighbours of $x,y$ the path has length at least four.

At $d=1$, if the endpoints separate, both their components have gain exactly one and every other component has gain zero. Switching either endpoint component alone gives a top. Thus a lost path is not a free exception to the zero-deficit rule.

## 4. Shared omissions across different erased edges

From any of the graphs in §3 take a switch that omits at least one endpoint. Write it as a pair $(P,Q)$ of additions outside $T$ and omissions in $T$, with gain $g=|P|-|Q|$. One may include a single available pivot as $(\{v\},\varnothing)$. Use **the same** $T$ throughout.

For any collection of these switches put $P^*=\bigcup P$, $Q^*=\bigcup Q$. In $(T-Q^*)\cup P^*$ list all original forbidden sets and let $\tau$ be their minimum vertex cover size (hitting every set). Then
$$
 \boxed{|P^*|-|Q^*|-\tau\le d.}                                  \tag{3}
$$
Deleting a cover makes that union safe. Every listed conflict includes additions that do not all belong to any one switch, since the retained part of $T$ is contained in every switched selection. All tests retain the actual bare edges and triangles.

When additions are pairwise disjoint this becomes
$$
       \sum g+\sum_{v\in T}(m_v-1)_+\le d+\tau,                    \tag{4}
$$
where $m_v$ counts switches omitting $v$. In particular even two zero-gain switches at a top cannot save a common omission without a new conflict. For pairwise disjoint positive additions with no new conflicts, at most $d$ unit gains can be used. If an available pivot is already among the additions, use (3) to avoid counting it twice.

A direct test for a candidate escaping $D$ missing colours is to combine these switches with the available pivots. Any union with a displayed cover costing at most $|P^*|-|Q^*|-|D|$ rules out that escape, since the escape requires $d<|D|$. This may charge points outside the pool as well as returns from it. It is a sufficient pruning rule, not an assumption that different erasures have independently compatible maxima.

## 5. Static cut rows and transfers between openings

For a fixed mark $e=xy$ split $S_e$ into $L,R$ with $x\in L,y\in R$. Define the frontier
$$
      J_e(L)=\{v\notin S_e:N_G(v)\cap L\ne\varnothing,                                  N_G(v)\cap R\ne\varnothing\}.
$$
Every original top omitting $x,y$ hits this frontier. Indeed the path of §3 must step between its two shores through a point of $T-S_e$. One may shrink the frontier by requiring the two steps to be possible mixed conflicts of that path. The unpruned definition suffices here.

* If the frontier is independent it gives a one-label tie on opening $x,y$. If two such frontiers are disjoint and independently valid as rows (each is independent), install two adjacent sites. A selected site costs a unit and both cannot be selected. This gives strict mark descent. If a single independent frontier also avoids $N_G(y)$, adjoining $y$ to the row repairs the single opening $x$.
* More generally open any two vertices touching a mark and prescribe an independent row $J$ on the remainder. For **every** mark with both ends in the opened pair or $J$ (that is, in their union), the same escaping maximum would have to meet every corresponding frontier. If some frontier lies inside that union there is a tie. Even when no frontier is covered, any obstruction to hitting all of them with one intrinsic safe selection suffices.
* In the global [zero-label case](DepthRefinement.md#5-what-a-zero-label-maximum-would-force), no such tie can exist. Every frontier contains an edge. Moreover for each $e$ take the independent row of all common neighbours of $x,y$ in $G$ (independent by $K_4$ exclusion). There must be one surviving maximum avoiding them all. Thus every frontier has a point outside the common neighbourhood and the same maximum supplies a path of length at least four for this mark.

These are simultaneous tests. The top used for one opening need not survive for another, but the sets $S_e$ and their frontiers are fixed across openings. A row certified by a frontier also enters the [third-pivot test](DepthRefinement.md#what-the-first-tie-buys-even-without-maximality) if the largest label index is positive.

### Paying for the frontier

Write $\Delta_1=M(C)-M(C-1)$. Deleting $x,y$ and the frontier destroys every original top. Intrinsic safety in the remainder implies original safety, so smaller-cap comparison gives
$$
                           |J_e(L)|\ge\Delta_1-1.
$$
More generally the alternating paths in the static bipartite graph $G[S_e,V-S_e]$ (only edges across the cut) have a packing of at least $\Delta_1-1$ paths from $x$ to $y$ disjoint on the **outside** vertices. Indeed any separator made of outside vertices hits every top omitting $x,y$ and has that price. Split each outside vertex into an input and output with unit capacity between them. Give both directions of the original adjacencies, routed through these vertices, capacity greater than the graph order. Integral max-flow min-cut gives the assertion. The packed paths need not all be realized by a single top.

At $L=\{x\}$ this forces
$$
             \deg_G(x)\ge\Delta_1-1+|N_G(x)\cap S_e|
                         \ge\Delta_1+|N_G(x)\cap N_G(y)\cap S_e|.
$$
The same bound holds at $y$. Multiple tips in the **same** witness increase this price. In the zero-label case each frontier must also contain an edge. The cardinality bound alone would not imply that.

### Missing several frontiers at once

Take $T$ of deficit $d$ missing both endpoints of $e$. If $T$ misses $J_e(L)$ set
$$
       P_L=L-T,\qquad Q_L=(T-S_e)\cap N_G(P_L)
$$
and define $P_R,Q_R$ similarly, with $N_G$ denoting the union of open neighbourhoods. Each replacement $(P_L,Q_L)$ or $(P_R,Q_R)$ is safe. For example the first has no conflict wholly within $S_e$ since $y$ is absent, and all old outside neighbours of the additions are removed. The omissions on opposite sides are disjoint since $T$ misses the frontier. Hence their gains sum to at least $d+1$. Neither gain exceeds $d$, so **each is at least one**. This statement uses the unpruned frontier.

Now use any number of oriented cuts from possibly different erasures whose endpoints $T$ misses. If the chosen shores $L$ are pairwise disjoint and mutually anticomplete, $T$ can miss at most $d$ of their frontiers. Indeed all the corresponding positive replacements combine: a new conflict involving additions from two different shores would require an edge between them. Shared omissions only help. More generally (4) permits conflicts at the price of a cover.

**Joint deletion price.** For $1\le h\le C$ such oriented cuts with disjoint mutually anticomplete chosen shores, let $Z$ be the union of all their endpoint pairs and frontiers. Every safe selection outside $Z$ has deficit at least $h$. The smaller-cap bound therefore forces
$$
                 |Z|\ge 1+M(C)-M(C-h).
$$
This counts shared frontier points only once. It is a necessary condition on the static cuts, regardless of which pool ultimately tries to cover them.

## 6. Rigidity at partition gap one

Use the inherited [comparison through twelve and ordinary Ramsey merge](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs). Thus $C\ge13$ and for $1\le p\le q$ with $q\ge3$,
$$
              M(p+q)\ge M(p)+M(q)+p+1.
$$
Also $M(t)-M(t-1)\le t+1$ by deleting a vertex and its independent neighbourhood from a triangle-free extremizer. For $s(W)<C$ smaller-cap comparison gives $|W|\le M(s(W))$ by restricting to the intrinsic graph. We use only orders in these comparisons.

**Gap-one lemma.** If the ranks of a nontrivial partition sum to $C+1$, it has exactly two pieces. If their ranks are $2\le a\le b$, both orders are full, $M(a)-M(a-1)=a+1$, and the piece of rank $a$ is internally $a$-regular. If the ranks agree this holds on both sides. Cuts of ranks $1,C$ are exempt from the fullness assertion.

First consider two pieces of ranks at least two. With $a+b=C+1$, the merge gives
$$
 M(C)\ge M(a-1)+M(b)+a\ge M(a)+M(b)-1.
$$
As the total order is $M(C)+1$, both inequalities and both piece bounds are equalities. At any vertex of the smaller piece, its internal neighbours are safe in $G$ by $K_4$ exclusion and the common tip at that vertex. There are at most $a$ of them. Removing the vertex and those neighbours leaves ambient rank at most $a-1$, since the vertex can return. Full order and the jump equality force at least $a$ neighbours. This proves regularity.

For at least three pieces, every rank is below $C$. If the largest rank is at most two, the total order is at most $5(C+1)/2$ by $M(1)=2$, $M(2)=5$, too small by the inherited four-point step above rank three. Otherwise start from a largest piece and reduce a smallest rank $a$ by one in the merge calculation. For $a\ge2$ merging that reduced rank pays $a$ extra, at worst one short of the lost jump. Merging even one remaining positive piece adds at least two more. For $a=1$ omit it outright and the next merge already replaces its two points. Thus $M(C)$ is at least the whole order, impossible.

## 7. One component structure for each escaping selection

For a safe $T$ of size $C-d$, form the spanning bipartite graph $K_T$ of **all** edges of $G$ between $T$ and its complement. This graph is different from the smaller exchanges in §3. Each forbidden set meeting both $T$ and its complement lies within a single component, since even a mixed triangle is connected by its two crossing edges.

For any union $W$ of components write $t_W=|T\cap W|$. Then
$$
                    t_W\le s(W)\le t_W+d.                         \tag{5}
$$
Indeed any safe choice inside $W$ can be combined with $T-W$. A mixed conflict would be confined to one component. For a cut $W,\overline W$ with a crossing mark, (1) and (5) imply that both sides gain at least one over their portions of $T$. More precisely every such $S_e$ has
$$
         1\le |S_e\cap W|-t_W\le d,\qquad
         (|S_e\cap W|-t_W)+(|S_e\cap\overline W|-t_{\overline W})=d+1.   \tag{6}
$$
This assertion holds simultaneously for all component cuts, without optimizing a different $S_e$ per cut.

**At $d=0$, $K_T$ is connected.** Every point outside a top has a neighbour in it. A separation into two nonempty unions therefore has selected points on both sides. By (5) both ranks are below $C$ and sum to $C$, contrary to smaller-cap comparison and superadditivity.

**At $d=1$, at most three components meet $T$.** For any cut into unions with selected points on both sides the two rank bounds in (5) are below $C$. Their sum must exceed $C$ by the same order argument, so both attain their upper bounds, regardless of the presence of a crossing mark. By §6 both orders are full and the side with fewer selected points is regular of degree its selected count plus one. There are no components disjoint from $T$ in this case: such a component is a single vertex and moving it from one side to the other preserves both rank bounds but changes the full orders.

Suppose two components $U,V$ meeting $T$ together have at most half of $T$. Both $U$ and $U\cup V$ must be regular on the smaller side, of respective degrees $t_U+1$ and $t_U+t_V+1$. Yet no vertex of $T\cap U$ has any neighbour outside $U$. Indeed an edge from it to another selected vertex has a triangle witness outside $T$, which connects both ends in $K_T$. An edge to an unselected vertex is in $K_T$ already. The two degree requirements contradict $t_V>0$. With four or more components the two smallest would give this contradiction. With three, every pair must have sum strictly larger than the remaining count. These are the strict triangle inequalities.

If just one component meets $T$, there are at most two other points. Each has no neighbour in $T$, and any two must form a bare edge, or both could be added. Three pairwise bare edges on three points are impossible.

For arbitrary $d$, consider the components $W_i$ incident to a crossing mark, and for each choose any such $e_i$. The gain $h_i=|S_{e_i}\cap W_i|-t_{W_i}$ is positive by (6). Replace the portion of $T$ in any subcollection by these local choices. The only possible new conflicts between components lie wholly outside $T$. Put a hyperedge on the component indices used by each such conflict in the combined replacements. Every independent index set has total gain at most $d$. Indeed using just those replacements leaves an original safe selection, since reverting components to $T$ introduces no mixed conflict across components. In particular at $d=1$ every two such components must have a conflict between their unselected additions for **every** choice of the two incident erasures.

## 8. A joint certificate for different pools

Precompute the oriented cuts of §5 using the same $S_e$ throughout. In the zero-label case fix $j<C$, an independent pool $X$, further deletion $Y$ and $j$ disjoint rows with independent union in $G-(X\cup Y)$. Assume the opening touches a mark. For each nonempty set $D$ of missing colours put
$$
                      Z_D=X\cup Y\cup\bigcup_{i\in D}U_i .
$$
Call a cut usable at $D$ if both endpoints and its unpruned frontier lie in $Z_D$. The cut is determined by its erased edge and oriented shore. The same cut is usable for every larger exclusion set.

**Certificate.** Suppose that for every nonempty $D$ one can take $|D|$ usable cuts with pairwise disjoint mutually anticomplete chosen shores. Then the refinement works. Indeed any actual escape has $d<|D|$ and misses $Z_D$. Section 5 would supply at least $|D|$ simultaneous gains. Thus $|X|+|Y|\le M(j)-j$ gives strict descent and one more point gives at least a positive-label tie by [pooled recovery](PooledReturns.md#2-pricing-the-exterior-deletion-and-the-surviving-obstruction).

In particular a global zero-label state requires **some** nonempty $D$ and one intrinsic $T$ missing $Z_D$ of deficit below $|D|$ with the following simultaneous properties.

* At least $|X|-d$ pivots are blocked by that selection. These are actual blockers with witnesses outside the whole opening.
* Every disjoint mutually anticomplete family of oriented shores with endpoints in $Z_D$ has at most $d$ frontiers missed by $T$, including every usable one. All replacements must also pass (3) together with the available pivots.
* The same $T$ gives the component rank tests of §7. In particular at a singleton missing set it must have the alternating paths of §3 for every missed mark, and for two missing colours it must either be a top or obey the one-deficit restrictions.

This assertion concerns openings within the tie budget. Different pools can force different selections. The erasure witnesses, cut frontiers, and frozen ranks of all original pieces are common data. For example a collection of shores working for one exclusion set can be reused for another containing their endpoints and frontiers, even when its designated pivots are entirely different.

The zero-gap module cuts from [Pooled returns §6](PooledReturns.md#6-resistance-can-also-persist-throughout-a-designated-pool) with crossing marks are excluded by (1) without any sharpness hypothesis. Cuts carrying only bare edges are not covered by (1). The main remaining problem is to force enough simultaneous gains or a paid deletion somewhere. The existence of the witness table does not itself force a successful opening.

**Finite checks.** Run [crossing_erasures.py](crossing_erasures.py) with assertions enabled alongside [boundary_gain.py](boundary_gain.py) and [forced_shores.py](forced_shores.py). The script checks the local implications at every eligible edge on five vertices and a fixed edge on six vertices up to relabelling, then uses an icosahedral edge and a family with multiple tips. Across 18 eligible witness choices (six with multiple tips), it tests 360 independent-pool projections, 6,110 component comparisons including 284 tops, and 28,792 missed cuts. These local checks do not presuppose a first failure. The ambient order and price arguments remain paper proofs.
