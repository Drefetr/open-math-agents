# Marginal prices, recolouring and reinsertion

**Result.** The exact marginal price can be compared with a constructive upper bound on additional deletion cost. A bipartite matching pays for a merge, and one graph on contact points gives upper bounds for the entire downward curve, allowing old classes to split. A separate reinsertion argument can spend freed labels on previously deleted vertices. At a global minimum of the budget excess these imply simultaneous restrictions without monotonicity of Ramsey jumps.

There is a real difference between withdrawing whole colours and reassigning their points. For any $k>m\ge2$ a marked family can have positive excess at $k$, zero budget at $m$, and a free reassignment to $m$ while every whole-class map fails at that price. More generally the reassignment problem on a specified row contains arbitrary graph colouring. These are paper proofs with [finite checks](marginal_prices.py).

## 1. Price every move from the same state

Use the [supported traces](CoupledTraces.md#2-one-family-for-all-deletion-budgets) of a single opening $P$ of size $p$ touching a mark in a $K_4$-free graph at safe cap $C$. Set $H=G-P$, fix $1\le b\le C$ and write $l=C-b$. A state at $k\le b$ consists of $Y\subseteq V(H)$ and at most $k$ labels on an independent set $I$ of $F=H-Y$, one label per point. For every safe $T$ in $F$ require
$$
                q(T)\ge r(T)=|T|-l,
$$
where $q$ counts distinct represented labels. Only $r>0$ matters. Safety is intrinsic in $F$. Each record on $T$ includes one actual witness per selected edge, in all possible ways. After further deletion, every surviving selection was safe before deletion and retains at least one record. After reinsertion this implication requires a separate proof.

Write $M(c)=R(3,c+1)-1$, $M(0)=0$, $\Delta_j(c)=M(c)-M(c-j)$, and
$$
 B_k=M(C)-M(l+k)+M(k)-k-p,\qquad E=|Y|-B_k.
$$
Let $z_k$ be the minimum feasible deletion cost, allowing a new assignment. In a minimum-marked first failure $z_k-B_k\ge1$ by the [mixed comparison](CoupledTraces.md#2-one-family-for-all-deletion-budgets). For $0\le m\le k$, $j=k-m$, put
$$
             P_{km}=B_m-B_k=\Delta_j(l+k)-\Delta_j(k)+j.           \tag{1}
$$
Thus an additional cost $t$ succeeds at $m$ if $t\le P_{km}-E$. Costs telescope along any sequence of moves, including moves through levels at which the budget gets worse. No sign of a difference of individual jumps is assumed. For example $P_{k0}\ge k$ by disjoint union, even if some intermediate prices are negative.

## 2. A constructive one-step upper bound

Suppose $k\ge2$. Merge colours $i,j$ by giving both classes the same name. Exactly the tight selections $q(T)=r(T)$ seeing both colours become deficient. They form a subfamily of the critical selections for withdrawing either one alone. The least additional cost keeping this merge fixed is the transversal number of all their surviving record supports.

For each such selection choose one of its points of each colour and join the pair in a bipartite graph $D_{ij}$ on the two classes. Deleting a vertex cover hits every critical selection, including all its witness choices. Thus
$$
                     z_{k-1}\le |Y|+\nu(D_{ij}),                  \tag{2}
$$
where $\nu$ is maximum matching size. Indeed from unmatched left points follow alternating paths along unmatched edges to the right and matched edges back. Unreached left points and reached right points cover the edges, with exactly one point per matched edge and no unmatched point, by maximal cardinality. This matching number gives an **upper** bound on the required deletion cost. It need not be a lower bound because a point elsewhere may hit many selections.

For a cross-boundary variant, split any available points into two sides and choose one point on each side of each critical **record support**, including witnesses. The same proof works if every record admits such a pair. If some do not, first hit those by a common deletion and use the bound on the remaining records. This permits mixing points of $W$ and $R$ even when both old colours lie in $W$.

A stronger fixed-pool move allows each point $x$ of colour $i$ to choose its own new name. Delete $x$ only if **every** other colour occurs alongside it on some tight selection containing $x$. Otherwise give it any missing name, meaning one absent on every such selection containing $x$. Loose selections can lose at most one colour, and every surviving tight selection using $i$ now receives a name it did not previously see. This supplies another explicit upper bound. One may first delete points anywhere to remove tight records, then compute the missing names. In particular a tight trace containing several points of colour $i$ needs only one successful substitute, so this rule is sufficient only.

## 3. One graph for all retained counts

For each safe $T$ with $r(T)>0$ choose $r(T)$ points of $I\cap T$ with distinct current labels. On $I$ form $D$ by making each chosen set a clique. All choices use the same state. The current colouring is proper on $D$. This graph records required distinctions, not adjacency in $H$.

**Recolouring theorem.** For every $m\in[0,k]$, any induced $m$-colourable subset $A$ of $D$ gives
$$
                z_m\le |Y|+|I|-|A|.                               \tag{3}
$$
Delete $I-A$ and use a proper colouring on $A$. Each surviving selection still contains its entire chosen clique. All remaining contact points are independent in the exterior, and no new witness can arise from deleting vertices. The empty subset works for $m=0$.

One can instead start with any independent pool $I$ having at least $r(T)$ points on each relevant $T$, and choose representatives without respecting the old labels. The minimum chromatic number over these graphs is precisely the least number of labels possible on this pool with no additional deletion. A valid assignment supplies the choices in one direction, and proper colouring supplies the assignment in the other. Unused points can always be labelled for positive $m$. If an exterior point set $Z$ is deleted first, one may build $D$ afresh on the surviving records and add $|Z|$ to (3).

**Explicit profile.** Write $d_x$ for degrees in $D$, and $s_1\le\cdots\le s_k$ for old class sizes including zeros. Then
$$
 z_m-|Y|\le U_m=\min\left\{\sum_{i=1}^{k-m}s_i,\quad
          \sum_{x\in I}\left(1-\frac{m}{d_x+1}\right)_+\right\}.  \tag{4}
$$
The first bound deletes the smallest classes. For the second order the points uniformly at random and retain those having fewer than $m$ earlier neighbours. Greedy colouring in that order works on the retained points. The chance of retaining $x$ is $\min(1,m/(d_x+1))$. For a deterministic construction fix the next point to maximize conditional expected retained size. For an unplaced point with $a$ already placed neighbours and $d$ still unplaced neighbours the probability is $\max(0,\min(1,(m-a)/(d+1)))$. Thus the upper bound is constructive. Different $m$ may use different orders. A single fixed order also gives nested feasible subsets, with their actual costs, simultaneously for all $m$.

A useful alternative is to peel vertices of degree below $m$, delete a chosen vertex from the remaining core, and repeat until empty. Colour the undeleted vertices in reverse peeling order. This charges only deliberate deletions. In particular if the $m$-core is empty, recolouring is free.

For any constructed state, success follows if
$$
                 \max_{0\le m\le k}(P_{km}-U_m)\ge E.              \tag{5}
$$
One can substitute any smaller verified cost, including (2) and the peeling rule. The inequalities use a whole jump interval. Requiring every intermediate withdrawal to improve the excess would weaken the test.

## 4. Reinsertions and a global minimum

After a move to $m$ costing $t$, let the new exterior be $F'$ with labelled points $I'$. Choose $j\le b-m$ points $U$ from the **original** $Y$, independent in $H$. Restore them with distinct fresh labels. First delete a set $Z\subseteq V(F')$ containing $N_H(U)\cap I'$ and meeting every edge bare in $F'$ having a common neighbour in $U$. Write $c=|Z|$. These costs can overlap. They are computed in the same exterior.

Indeed the surviving old labels and $U$ are jointly independent. In any safe selection after restoration the old part is safe in $F'$. An old bare pair that could become marked has been hit, and no triangle on old vertices changes. The $U$ part adds exactly as many fresh labels as selected points. This proves
$$
              z_{m+j}\le |Y|+t+c-j.                               \tag{6}
$$
In particular an upward move alone succeeds if
$$
         \Delta_j(k+j)-\Delta_j(l+k+j)\ge E+c.
$$
A sideways exchange at $m+j=k$ can improve the deletion cost even if the Ramsey jumps do not help at all.

For fixed $P,b$ choose a state minimizing $z_k-B_k$ over the **entire** curve. Its excess equals $E_{\min}$. Every constructed move as above satisfies
$$
        t+c-j\ge B_{m+j}-B_k.                                    \tag{7}
$$
If the graph is a first failure all its levels also have excess at least one. Equation (7) follows from optimality, not from a monotonicity property. For every representative graph and every $m\le k$ we have $U_m\ge P_{km}$. If $P_{km}>0$, every such graph has an $m$-core requiring at least $P_{km}$ deliberate deletions under any successful peeling order. For $m=k-1\ge1$, every pair projection in (2) has a matching of size at least $P_{k,k-1}$, and each class has at least that many points blocked from individual renaming by tight selections. For every free recolouring to $m$, restoring $k-m$ eligible points must cost at least $k-m$ in (6). These restrictions hold together for one state.

Tie breaking sharpens the test. At the **smallest** minimizing index, (7) is strict for final indices below $k$. At the **largest** it is strict for final indices above $k$. These can be different states. If a state has not been optimized, the success threshold is instead $t+c-j\le B_{m+j}-B_k-E$.

### A restriction on the whole price curve

Take the smallest minimizing index $k$ and suppose $k>0$. For every $1\le j\le k$ delete the $j$ smallest classes. Their total size is at most $\lfloor j|I|/k\rfloor$. Since $I$ is itself safe in the current exterior, $|I|\le l+k$. Strictness toward smaller indices therefore gives the simultaneous tests
$$
 \boxed{\Delta_j(l+k)-\Delta_j(k)\le
        \left\lfloor\frac{j(|I|-k)}{k}\right\rfloor-1
        \le\left\lfloor\frac{jl}{k}\right\rfloor-1.}             \tag{8}
$$
If any one fails at an arbitrary state, withdrawing those classes does at least as well in excess as that state. This is a comparison of optima, not automatically a contradiction to first failure.

**Consequently the smallest minimizing index is zero or $k<l=C-b$.** At $j=k$ the left side of (8) is $M(l+k)-M(l)-M(k)$. For $l=0$ it is zero. If $k\ge l\ge1$ and $k\ge3$, the inherited [ordinary merge](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs) bounds it below by $l+1$. For $1\le l\le k\le2$ it is at least $l$ by $M(1)=2$, $M(2)=5$, $M(3)=8$ and $M(4)\ge13$ (the [circulant construction](ReturnSlots.md#2-a-recovery-theorem)). All contradict (8). Thus if $l\le1$ the direct endpoint is always optimal. For $0<k<l$ and $l\ge3$, the same merge implies $|I|\ge 2k+2$ and hence $k\le l-2$. This exclusion uses only sizes and applies even if the graph is not a first failure.

## 5. How complicated can reassignment be?

Let $D_0$ be any nonempty finite simple graph on a prescribed row $I$. For each nonedge $xy$ of $D_0$ add a private three-edge path $x-a_{xy}-b_{xy}-y$. Take the union of these paths and the row points, with no other edges. Call this triangle-free graph $F_0$ and let $f$ be the number of nonedges. For a prescribed subset $J$ of row points the largest safe selection meeting the row in exactly $J$ has size
$$
                  f+|J|-\overline e(J),                           \tag{9}
$$
where $\overline e(J)$ counts nonedges within $J$. Each outside pair contributes one except when both its row endpoints are selected. All such choices coexist.

At threshold $l=f$, feasible assignments confined to $I$ are exactly proper colourings of $D_0$. Singletons force every row point to be labelled. Each edge forces two different names by (9). Conversely a proper colouring loses at most $\overline e(J)$ to repetitions, since a class contributing $s$ points spends $\binom{s}{2}\ge s-1$ nonedges. This holds at every deficit. The rank is $f+\omega(D_0)$, since one can remove at most one point per nonedge to leave a clique and a largest clique realizes equality.

In particular one cannot generally assume that reassignment is governed by perfect graphs or by pairwise merges of the old names. This encoding concerns a specified pool. Other independent pools, changes of opening, and deletions off the pool remain available.

## 6. A strict separation at the actual marginal price

Fix arbitrary $k>m\ge2$, and write $j=k-m$. Take $D_0$ to be disjoint $m$-cliques indexed by all $m$-subsets of $[k]$. In each clique use its indexing subset as the distinct old names. Every pair of old names occurs together in a tight selection by (9). Thus no single merge is free. More generally no map from old names to $m$ names, even allowing some names to be removed, can work for free. Removing a name fails on a singleton row trace, and identifying two names fails on an edge trace. Recolouring each clique separately costs zero. In §3 the representative graph can be exactly $D_0$. For each selection choose all the required representatives **in one** largest clique of its row trace. There are enough by (9), since deleting at most one point per nonedge leaves a clique. The edge traces force every edge of $D_0$.

Here is a way to put this gap at the budget threshold in a connected marked graph without specifying a numerical Ramsey jump. Choose arbitrarily large $C$ with $\Delta_1(C)$ arbitrarily large. This is possible because $M(c)/c$ tends to infinity by the [elementary construction](ReturnSlots.md#2-a-recovery-theorem) and disjoint union. Indeed one fixed high-ratio example can be repeated at every sufficiently large capacity, leaving bounded unused capacity. Bounded eventual increments would contradict this. Put
$$
 b=k,\qquad p=\Delta_j(C)+M(m)-m,\qquad
 a=C-k-f-1,\qquad q=p-j-2.
$$
For sufficiently large choices $a\ge2$, $q\ge0$, $p>M(k)-k$ and $q\le M(a-1)-(a-1)$. For the last inequality use $\Delta_j(C)\le j(C+1)$ by removing a vertex and its independent neighbourhood at each step and use the same limit. Take a triangle-free graph of order $M(a-1)$ with a maximum independent set of size $a-1$. Retain that set $A$ and any $q$ further points to form $Q$. Its rank is $a-1$.

Start with the disjoint union of $F_0,Q$, an edge $wv$, a triangle, and $j-1$ isolated points. Join $w$ to one vertex in each component of $F_0$ and $Q$, to one triangle vertex, and to each of the $j-1$ isolated points. These links are bare and create no new triangle. The connected graph has cap
$$
                (f+m)+(a-1)+1+2+(j-1)=C.
$$
The component bounds give the upper bound and taking $v$ instead of $w$ attains it. Taking the entire triangle in that same choice proves sharpness.

Open $w$, the $q$ extra points of $Q$, two triangle vertices and the $j-1$ formerly isolated points. This is exactly $p$ old sites touching a mark. The exterior consists of $F_0$ and $a+1$ isolated points, namely $A,v$ and the surviving triangle vertex. Thus $l=C-k=f+a+1$, and (9) still characterizes assignments on $I$ because the isolated points can always be taken together. At the old assignment with $Y=\varnothing$ we have
$$
                  B_k=M(k)-k-p<0,\qquad B_m=0,\qquad
                  E=P_{km}>0.
$$
The allowed additional cost at $m$ is exactly zero. Every whole-class map from the given assignment fails this price. The new assignment succeeds, and $z_m=z_k=0$. This is a separation of moves for one starting assignment and one target. It does not assert that every other point of the curve is unprofitable.

This family cannot be a first failure. For example deleting the old triangle costs three and drops capacity by two, paid already by disjoint union with a pentagon. The padding in this experiment sets the marginal price. The arbitrary-colouring obstruction itself is entirely in (9).

## 7. Scope

The upper bounds use actual selected points or full witness supports. They work for arbitrary depths and do not infer affordability from a lower bound on transversal size. At a positive minimum of the curve, costly representative graphs, tight pair projections and costly reinsertion must coexist. The minimum could also occur at the direct-deletion endpoint, where the downward tests are empty. The results do not prove that one of the moves must succeed on every minimum-marked first failure.

**Checks.** Run [marginal_prices.py](marginal_prices.py) with Python assertions enabled and [boundary_gain.py](boundary_gain.py) alongside it. It checks 16,384 colourings of all four-point input graphs in (9), and checks two-colour starting assignments on induced subgraphs of labelled four-vertex $K_4$-free graphs. These give 1,934 merges, 5,802 profile entries and 1,920 reinsertion checks. The finite checks do not establish the Ramsey jump arguments or the general proofs.
