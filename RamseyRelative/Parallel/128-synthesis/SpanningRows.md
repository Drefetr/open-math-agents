# Every obstruction must span the remainder

The boundary obstruction of [RowLaw](RowLaw.md) could be repaired by one outside contact. Here we allow contacts anywhere, but charge the actual change in marks. At a suitably chosen opening in one extremizer, **every obstructing subfamily of intrinsic maxima covers all vertices outside the opened vertex's twin class**. This includes a minimal certificate chosen adversarially. There is no hypothesis on link colourings, separation or the number of demands.

The [previous maximum-degree exchange](MarkedRequests.md) guarantees coverage by the full family after a singleton deletion. Such exchanges can leave a proposed subfamily. The distinction matters for testing whether a small list already explains the failure. We use a convex tie-break so that coverage holds inside the proposed list itself.

## 1. The opening and its exact row problem

Suppose $C$ is a least failing cap. Among four-clique-free graphs of safe rank at most $C$ choose $G$ of maximum order $n=L(C)>M(C)$, then minimise the number of marked edges, then minimise total edges, then **maximise** $\sum_x d(x)^2$. Safety excludes bare edges and triangles. Degrees and counts in this note are physical, including every twin. Write $g(x)$ for the number of incident edges in triangles and put
$$
                    b(x)=\sum_{y\in N_G(x)} d(y).
$$
Order vertices by decreasing priority $(g(v),d(v),-b(v))$ lexicographically. One can use **any vertex** $v$. The first vertex is marked since a triangle-free graph at this order exceeds the cap. Write $D$ for the class of points with the same open neighbourhood as $v$. Open any $w$ of them including $v$, $1\le w\le |D|$, writing $H$ for the remainder, $P=N_G(v)$ and $j$ for the number of edges of $H$ which were marked in $G$ and are now bare. The class is independent and $|D|\le C$. Removing the chosen points loses $wg(v)+j$ marks and $wd(v)$ edges.

Consider any row $R\subseteq V(H)$ safe in $G$. Install $w$ independent sites all with row $R$. Let $p(R)$ count its nonisolates, and $r(R)$ its internal edges bare in $H$. Call the row improving when
$$
        (wp(R)+r(R),\ w|R|)<_{\rm lex}(wg(v)+j,\ wd(v))
$$
or equality holds and the degree square sum strictly increases. These are the exact changes off the common graph $H$. The new graph is four-clique-free and a selection without sites remains safe in $G$.

Let $\mathcal T$ be **all** intrinsically safe sets of $H$ of size $C-w+1$. A row blocks $T$ if $T$ contains a row isolate or the two ends of a row edge. By [RowLaw §1](RowLaw.md), the installation preserves cap iff it blocks all $\mathcal T$. Indeed a selection with a site cannot exploit a newly supported old edge. Any intrinsically safe set of $H$ passing the row can take all sites. Passing is hereditary, so testing the threshold size suffices. Testing only inclusion-maximal sets can miss a passing subset when $w>1$.

A core is any subfamily of $\mathcal T$ not simultaneously blocked by an improving row. The full family is a core by extremality. For $w=1$ all tests are intrinsic maxima. No member contains a remaining twin of $v$. Such a member could add all the removed twins in $G$, contradicting the cap.

## 2. A forced clone for every centre

Let $U_v$ consist of the vertices outside $D$ of priority at most that of $v$, including ties. For every $u\in U_v$ the row $N_H(u)$ is improving. Its internal edges already have tip $u$, and the number of added marks is $wg_H(u)\le wg(v)$. At equality of the mark counts we have $j=0$ and $g_G(u)=g_H(u)=g(v)$. Therefore $d_H(u)\le d_G(u)\le d(v)$. Equality also of the edge counts implies $u$ sees no point of $D$, so $Q=N_H(u)=N_G(u)$ and $b(u)\ge b(v)$. The sites have the old class degree. All other degree changes are given by $w(1_Q-1_P)$, hence the square sum increases by
$$
                 2w(b(u)-b(v))+w^2|P\triangle Q|>0 .
$$
Indeed $Q=P$ would put $u$ in the class of $v$.

Thus for **every core** $\mathcal A$ and every $u\in U_v$ there is a member $T$ with
$$
                       T\cup\{u\}\text{ safe in }H .                 \tag{1}
$$
The test uses exactly the bare neighbours and supported link edges of $u$ in $H$. For $w=1$ this forces $u\in T$. In particular for a first vertex $v$,
$$
    \boxed{\quad \bigcup_{T\in\mathcal A}T=V(G)-D,\qquad
       |\mathcal A|\ge\left\lceil\frac{M(C)+1-|D|}{C}\right\rceil .\quad}
$$
Thus even an inclusion-minimal list defeating all improvements is global. More generally any prescribed region $W$ misses at least $|U_v-W|$ incidences of every core. If each member uses at most $b$ points off $W$, at least $|U_v-W|/b$ members are needed when $b>0$.

For $w>1$ let $A(T)=\{u\notin T:T+u\text{ safe in }H\}$. Every independent subset of $A(T)$ returns together, so $\alpha(H[A(T)])\le h=w-1$. Every neighbourhood in $H[A(T)]$ is triangle-free of independence at most $h$, so greedy colouring gives
$$
 U_v\subseteq\bigcup_{T\in\mathcal A}(T\cup A(T)),\qquad
 |U_v|\le|\mathcal A|\,[C-h+h(1+M(h))].                               \tag{2}
$$
Moreover a class of at least $w$ twins meeting $U_v$ must meet some $T$ itself. If wholly absent, availability of one would allow adding $w$ at once. No unproved ability to pick a common maximal extension is used here.

## 3. Paying only for necessary contacts

For any core as above, every member must be blocked by $P$ since that row reinstalls $G$. Choose **one** blocking test per member, a singleton isolate or a row edge. Their union must be all of $P$. Otherwise restrict the row to the chosen union. This preserves the tests, introduces no marks and saves an edge, contradicting the core property. In particular each neighbour is required by every test of some one member. No member can force more than two such points, or more than one if it forces an isolate. Thus
$$
            |\mathcal A|\ge d(v)-g(v)+\lceil g(v)/2\rceil .            \tag{3}
$$
For arbitrary $u$ with $wg_H(u)<wg(v)+j$, let $\mathcal A_u$ be the members satisfying (1) at $u$. Let $Z$ be **any independent set in $H$** meeting all of $\mathcal A_u$. Then there is a single $T$ outside $\mathcal A_u$ such that every blocker of $u$ on $T$ meets $N_H(Z)$. Indeed otherwise pick a blocker avoiding $N_H(Z)$ for each member outside $\mathcal A_u$. Use the union of their points together with $Z$ as the row. Its only edges lie in the old link at $u$. Every chosen singleton stays isolated, and all of $Z$ are isolates. The row costs at most $wg_H(u)$ marks regardless of its order. This would block the whole core at a strict saving.

Equivalently, for **every** choice of one blocker per member outside $\mathcal A_u$, with union $B$, the remaining traces $T-N_H(B)$ for $T\in\mathcal A_u$ have no independent transversal. When there is just one such $T$, every point of $T$ must see $B$. The same argument works at a mark tie if $|B\cup Z|<d(v)$. All tests concern the same list in the same intrinsic remainder. In particular the strict budget applies at every marked neighbour of a first vertex $v$, since deleting $v$ removes at least that marked incidence.

## 4. A constraint on repeated incidence columns

Take $w=1$ and write $I_u=\{T\in\mathcal A:u\in T\}$. Whenever $g_H(u)<g(v)+j$ and $\varnothing\ne I_u\subseteq I_y$, use $Z=\{y\}$ above. One member missing $u$ has **all** its blockers at $u$ hit by neighbours of $y$. In particular for distinct $u,y$ there is a common neighbour in that member. For equal columns every such selected blocker point lies outside their entire equal-column class, because the member misses that class.

Here is a count that still distinguishes different choices of blocker. Let $S$ be a nonempty equal-column class with nonempty column $I$, all at the strict mark budget. For $T\notin I$ choose for each $u\in S$ one arbitrary blocker $e_{uT}$ there. Put
$$
             a_T=\max_{x\in T}|N_H(x)\cap S|.
$$
Then for each $u\in S$
$$
 S\subseteq\bigcup_{T\notin I} N_H(e_{uT}),\qquad
 |S|\le \sum_{T\notin I}|e_{uT}|\,a_T .
$$
This includes $y=u$, using the singleton transversal $\{u\}$. In particular any points with disjoint open neighbourhoods in $H$ have incomparable columns if both are at the strict budget. By Section 2 these columns are nonempty. For a first vertex this applies simultaneously to all marked neighbours, with no assumption on the other members of the core.

[Checks](spanning_rows.py) accompany the proof. This is an obstruction to a local explanation of failure. It does not show that a spanning family can be pierced at the required price.
