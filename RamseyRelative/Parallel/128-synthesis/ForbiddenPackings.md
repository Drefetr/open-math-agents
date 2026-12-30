# Splitting forbidden-set packings and paying for the region

**Main results.** Two fixed packings give a supermodular lower bound on row losses. For partial exchanges between them, individual certificates on disjoint row groups suffice simultaneously. However a single component can have unbounded gain available for slots and still split into a vanishing fraction of that many slots, even with both rank bounds exact. This holds for the actual safe ranks, over all possible colourings.

There is also a limitation on this proof strategy in a first failure. Whenever the two-packing bound funds the multi-slot Ramsey construction of §3 at sufficient order, deleting the packing region already pays. This applies with local packings, triangles and slack. Section 4 gives the precise scope.

This continues [Deficit colouring](DeficitColouring.md) and [Return slots](ReturnSlots.md). The general proofs are on paper. The [script](forbidden_packings.py) checks finite cases.

## 1. Two packings and the component lemma

Let $G$ be a finite simple $K_4$-free graph of safe cap $C$. Open $P$ of size $p$ touching a mark and put $H=G-P$. Freeze the forbidden sets of $H$ once, namely its bare edges and triangles. Write $s(U)$ for the maximum size of a subset of $U$ avoiding these sets, with witnesses still taken in $H$. Write
$$
 a=s(V(H)),\quad h=C-a,\quad a_0=s(V(H)-I),\quad u=a-a_0,\quad L(J)=a-s(V(H)-J)
$$
for an independent row $I$ of size $r$ and $J\subseteq I$.

Allow a local region $W\supseteq I$. Set $R=V(H)-W$, $O=W-I$ and $w=|W|$. Take maximum-cardinality disjoint forbidden-set packings $F$ inside $W$ and $B$ inside $O$, of sizes $m,m_0$. Set
$$
 e=w-m+s(R)-a,\quad e_0=|O|-m_0+s(R)-a_0,\quad
 g=r-m+m_0=u+e-e_0.
$$
The errors are nonnegative because each packed set requires a distinct omission. The full exterior case takes $R=\varnothing$.

Use the bipartite overlap graph on copies of $F,B$ with adjacency for nonempty intersection. Identical sets on both sides give an isolated pair. Put each point of $W$ covered by neither packing in its own extra component. Thus the supports $W_i$ partition $W$. Write $I_i=I\cap W_i$, $r_i=|I_i|$, $m_i=|F_i|$, $m_{0i}=|B_i|$, $d_i=m_i-m_{0i}$ and $g_i=r_i-d_i$.

Switching a component to $B_i$ cannot increase the full packing. Switching it to the members of $F_i$ avoiding the row cannot increase the outside packing. Each forbidden set meets $I$ at most once. Thus $0\le d_i\le r_i$ and $\sum_i g_i=g$. For any collection $D$ switching just those components leaves a packing of size $m-\sum_{i\in D}d_i$ off the forbidden row points, giving
$$
                L\left(\bigcup_{i\in D}I_i\right)\ge\sum_{i\in D}g_i-e.       \tag{1}
$$
Unused row points matter even though they have no overlap edges.

## 2. Partial exchanges inside components

For $Y\subseteq B$ let $N(Y)\subseteq F$ be its neighbours and $F(J)$ the members meeting $J$. Define
$$
 f(J)=\max_{Y\subseteq B}\left(|J|+|Y|-|F(J)\cup N(Y)|\right).                \tag{2}
$$
This is the exact best certificate from mixing the two fixed packings. After taking $Y$, keep every full member outside $F(J)\cup N(Y)$. Conversely any such mixture keeps at most this many. Consequently
$$
 f(\varnothing)=0,\qquad f(I)=g,\qquad L(J)\ge f(J)-e.
$$
For the second equality the best mixture outside $I$ has size exactly $m_0$. The computation separates over components, giving $f(I_i)=g_i$. For fixed $J$ it is also a minimum-cut computation. Give each outside member profit one, each full member outside $F(J)$ cost one, and force each chosen outside member to take all its chargeable neighbours. Use unit arcs from the source to profits and from costs to the sink, with arcs of capacity $1+m+m_0$ for the implications. Subtract the cut value from $m_0$ and add $|J|-|F(J)|$ to obtain (2).

**Simultaneous splitting theorem.** The function $f$ is increasing and supermodular. Increasing $J$ by one point can lose at most one full member. For supermodularity, $|F(J)\cup N(Y)|$ is a coverage function on the disjoint union of the variables $I$ and $B$. It is submodular since each covered member contributes an indicator of hitting a fixed set. The objective of (2) is therefore jointly supermodular. Apply the union and intersection inequality to maximizing pairs $(J_1,Y_1),(J_2,Y_2)$ and bound the two resulting objectives by their maxima. This gives
$$
 f(J_1)+f(J_2)\le f(J_1\cup J_2)+f(J_1\cap J_2).
$$

Hence disjoint $J_1,\ldots,J_b$ with $f(J_i)\ge1+\lambda$ satisfy
$$
 L\left(\bigcup_{i\in D}J_i\right)\ge (1+\lambda)|D|-e
 \qquad\text{and}\qquad b(1+\lambda)\le g.                       \tag{3}
$$
The switches certifying different groups may overlap. The proof constructs a valid bound for the union without assuming the individual switches coexist. This is a property of the two-packing certificate. No supermodularity of the true loss function is assumed.

Taking $\lambda=e$ proves that the best slot count certified in this way is exactly the matching number of the hypergraph of inclusion-minimal $J$ with $f(J)\ge e+1$. Indeed each slot must pass the singleton test for this certificate, and disjoint passing sets suffice. For $e=0$ the hyperedges can be read as minimal sets of row deletions unlocking a strict exchange gain including the credit for the deleted points.

**Matroid and a guaranteed split.** The integer function $\rho(J)=|J|-f(J)$ is a matroid rank function on the row. It vanishes at the empty set, is submodular, and each one-point increment is zero or one. Indeed each objective in (2) increases by zero or one. For a direct rank argument take the sets with $\rho(J)=|J|$ as independent. They are hereditary by the unit increment bound. If no point of a larger independent set augments a smaller one, diminishing increments give the same rank on their union as on the smaller set, a contradiction. Greedily adding rank-increasing points inside any set attains its rank.

Thus $f$ is the nullity. When $e=0$ the minimal certified slots are exactly the circuits, meaning the minimal dependent sets. On component $i$ the rank is $r_i-g_i=d_i$. In particular for any common charge $\lambda\ge0$ one can obtain at least
$$
                 \sum_i\left\lfloor\frac{r_i}{d_i+1+\lambda}\right\rfloor
$$
disjoint groups each with $f\ge1+\lambda$, by taking blocks of $d_i+1+\lambda$ arbitrary points within each component. This guarantees splitting for bounded $d_i$ regardless of the component order. With $\lambda=0$ a more adaptive bound follows by greedily removing disjoint circuits. If every circuit in a component has size at most $l_i\ge1$, the final remainder has at most $d_i$ points, so at least $\lceil g_i/l_i\rceil$ circuits were taken there. In particular, failing to split a high-nullity component into many slots requires large circuits.

## 3. Ramsey recovery and its range

Use integers $0\le\lambda\le e$ with $h-e+\lambda\ge0$, and $b\ge1$ disjoint groups as in (3). Put
$$
 t=h-e+\lambda+b,\qquad \eta=g-\lambda-b\ge (b-1)\lambda.
$$
A recovery installs
$$
             N=M(t)-b+h+u-t=M(t)-b+\eta+e_0                       \tag{4}
$$
sites, with $M(c)=R(3,c+1)-1$ and $M(0)=0$.

Indeed reserve $b$ independent labels in one triangle-free graph of order $M(t)$ and independence number $t$. Install its other vertices as sites contacting all points of the groups indexed by adjacent labels. The row union is independent and adjacent sites have disjoint contacts because of triangle-freeness and group disjointness. A nonempty independent selection seeing $j$ labels has size at most $t-b+j$ by adding unseen labels. If $j>0$, (3) pays this since $h-e+(1+\lambda)j\ge t-b+j$. If $j=0$, then $t-b\le h$. Add $h+u-t$ further sites with full row $I$ and no site edges. Taking any of these bounds the exterior by $a-u$ and the number of sites by $h+u$. All new edges are bare and no new witness is created. This proves (4) by the [simultaneous loss criterion](ReturnSlots.md#1-which-requirements-actually-cost-a-site).

## 4. The price of deleting the region

Now assume a minimum-marked first failure of order $M(C)+1$. Use the inherited [comparison through twelve, rank-thirteen lower bound and four-point step](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs). For $0\le t\le D\le C$ these imply
$$
 \Delta_D=M(C)-M(C-D)\ge M(t)+4(D-t).                             \tag{5}
$$
Indeed if $C-D+t\ge3$ apply the four-point step $D-t$ times above this rank and use superadditivity by disjoint union. Otherwise $C\ge13$, $M(C)\ge66+4(C-13)$ and $M(C-D)+M(t)\le M(2)=5$ suffice. This uses no compatibility of independent extremizers.

**Direct component price.** Delete $P$ and any union $U$ of component supports. Write $m_U$ for its full packing count. The remaining rank is at most $a+e-|U|+m_U$ by keeping the other packed sets and the bound on $R$. Recomputing witnesses after deletion can only lower it. Thus for $D_U=h-e+|U|-m_U>0$ smaller-cap comparison requires
$$
              p+|U|\ge 1+\Delta_{D_U}.
$$
In particular every such union satisfies
$$
             3|U|-4m_U\le p+4(e-h)-1                              \tag{6}
$$
by (5) with $t=0$ (for $D_U\le0$ this follows directly since $p\ge1$). Each packed bare edge contributes two to the left side, each packed triangle five, and each unused point three, giving at least $|U|$. Thus a component of size at least $p+4(e-h)$ pays, irrespective of its splitting behaviour. In fact the price argument works for any union of full packing members and unused points.

**Dominance theorem.** If $b\ge2$ or $\lambda=0$, deleting $P\cup W$ affords at least the net recovery in (4), in the precise sense
$$
                         \boxed{\Delta_{C-s(R)}\ge w+N.}            \tag{7}
$$
In particular if $N\ge p$ the deletion alone contradicts first failure. No separator of the graph is needed.

To prove this, let $K=|O|-m_0$ and $D=C-s(R)$. Then
$$
 D=h-e+w-m=t+K+\eta.
$$
We have $|O|\le2K$, $e_0\le K$ since $a_0\ge s(R)$, and $r-g=m-m_0\le K$ since every full member uses at least one point of $O$. Substitution gives
$$
\begin{aligned}
 w+N-M(t)
   &=|O|+(r-g)+e_0+2\eta+\lambda\\
   &\le 4K+2\eta+\lambda\le 4(K+\eta).
\end{aligned}
$$
The final step uses $\eta\ge(b-1)\lambda$ under the stated hypotheses. Apply (5). This comparison includes the case of zero error and every ideal splitting obtained by the two fixed packings.

The proof actually needs only $2\eta\ge\lambda$ for the final step. A single group with a large error charge can fall outside this comparison. Neither (7) nor supermodularity is claimed for arbitrary alternative packings chosen separately for different deletions, for true losses beyond (2), or for designs testing only the patterns realised by a particular auxiliary graph.

## 5. A single component with an unbounded splitting gap

Take any connected simple cubic graph $L$ of girth $\ell$, with $n$ vertices and $q=3n/2$ edges. Build $H$ as follows.

* Use one point $x_{ve}$ per incidence $v\in e$, and points $y_e,i_e$ per edge. Take $I=\{i_e:e\in E(L)\}$.
* For every vertex $v$ make its three incidence points a triangle $A_v$. For every edge $e=vw$ make $x_{ve},x_{we},y_e$ a triangle $B_e$. Add the bare edge $y_e i_e$ and no other edges.

These are precisely the forbidden sets. The triangle blocks meet linearly and their intersection graph is bipartite, so a triangle using three different blocks is impossible. No edge belongs to two triangles, hence there is no $K_4$. Take $W=V(H)$. The full packing consists of all $A_v$ and all bare edges. The outside packing consists of all $B_e$. Their overlap is the incidence graph of $L$ with one pendant full member at each edge node. It is connected.

**Exactness for every deletion.** For $J\subseteq I$ identify the corresponding edge set with $J$ and write $V(Y)$ for endpoints in $L$. Then
$$
            \boxed{L_H(J)=f(J)=\max_{Y\subseteq J}(|Y|-|V(Y)|),}     \tag{8}
$$
where $L_H$ denotes row loss, to distinguish it from the cubic graph. In (2) choosing outside members indexed by $Y$ costs their endpoint triangles and the bare pairs on $J\cup Y$. The objective reduces to $|Y\cap J|-|V(Y)|$, so one may restrict to $Y\subseteq J$.

Here is a direct proof that this certificate is exact. Use omissions to hit every surviving forbidden set in the frozen table after forbidding $J$. The $n$ vertex triangles and $q-|J|$ surviving bare pairs require distinct omissions. Every $B_e$ with $e\in J$ must still be hit. For any $Y\subseteq J$, only $|V(Y)|$ of these demands can be met by using one of the already counted omissions per vertex triangle. The others cost at least $|Y|-|V(Y)|$ extra omissions when positive.

Conversely match as many edges of $J$ as possible to distinct incident vertices in $L$. The number left unmatched is the right side of (8), by Hall's theorem with that many universal dummy vertices added. For each matched incidence omit $x_{ve}$ from its vertex triangle, using arbitrary omissions at the remaining vertex triangles. Omit $y_e$ on every surviving bare pair and on every unmatched edge of $J$. This attains the count. In particular
$$
 a=4q-n-q=3q-n,\quad a_0=2q,\quad e=e_0=0,\quad g=u=q-n=q/3.
$$
Indeed outside the row the $q$ disjoint $B_e$ bound rank by $2q$, and all vertices of $L$ can be matched to distinct incident edges since every vertex subset has at least $3/2$ times its size in incident edges. This also proves maximality of both packings. In fact each maximum packing is unique. Outside the row a maximum must cover every $y_e$ by its only available triangle. In the full graph any nonempty collection of $B_e$ displaces as many bare pairs and at least one vertex triangle. There are no other forbidden sets to use. Thus no choice of maximum packings can disconnect the overlap.

A positive slot therefore needs a subgraph with more edges than vertices, so some connected part has at least two independent cycles. Conversely disjoint edge sets of this kind give simultaneous slots by (3). In particular the **true** maximum slot count satisfies
$$
              b_*\le q/\ell,\qquad b_*/g\le 3/\ell.                 \tag{9}
$$
Each row group must spend at least a whole cycle. This obstruction persists under arbitrary recolouring or changes of the packings because (8) concerns actual selections.

For completeness, finite connected cubic graphs of unbounded girth can be built starting with $K_4$. Given a graph, lift each vertex to copies indexed by bit vectors with one coordinate per edge. Traversing an edge toggles its own bit. The lift is simple and cubic. A cycle projects to a closed walk with no immediate reversal, also across the join. Such a walk no longer than the old girth must be a shortest simple cycle, since a repeated vertex would give a shorter cycle. Traversing a simple cycle toggles distinct bits and cannot close upstairs. Any connected component therefore has larger girth. Iteration proves the claim without any numerical search.

**One marked input and a paid deletion.** Add one old site adjacent only to two points of a vertex triangle $A_v$. It lies on a triangle and creates no $K_4$. Opening it gives exactly $H$. The old graph has cap $C=a+1$, since a maximum of $H$ can omit one of these two neighbours in the construction for $J=\varnothing$ and take the site. Delete the site and all $q$ row points. The cap drops by at least $1+q/3$ for cost $1+q$, paid by (5) in the first-failure regime. Thus even the row deletion alone, together with the opening, suffices. This family cannot be a minimum-marked first failure.

## 6. Remaining issue

The gain in (1) cannot in general be converted to a constant fraction of that many disjoint slots. Nevertheless a successful multi-slot construction certified solely by (3) is subsumed by the region price. To improve on that price, one needs information beyond the simultaneous exchange bound of two fixed packings, for example actual conditional losses from crossing forbidden sets that the local rank estimate discards. The argument does not prove that every failing opening admits a paid deletion.

**Finite checks.** Run [forbidden_packings.py](forbidden_packings.py) with Python assertions enabled. It checks the exchange bound, monotonicity and supermodularity for 31,886 choices of nonempty row and maximum packing pair over all 958 labelled five-vertex $K_4$-free graphs. It checks (8) by direct safe-rank recursion on all 64 row deletions in the incidence construction based on $K_4$, as well as both packing uniqueness claims. It tests the last numerical comparison of §4 on 15,260 parameter choices. None of these computations is used to infer the unbounded statements.
