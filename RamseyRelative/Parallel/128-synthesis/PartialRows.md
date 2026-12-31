# Forcing a maximum out of a low-price set

**Follow-up.** [Separated requests](SpreadRequests.md) exclude the concentration case throughout the range of Section 2 and strengthen Section 3.

[LinearCore](LinearCore.md) left a concentration question about exact maxima. Here we choose the exceptional set by individual return costs. A single new vertex tests the exceptional part of an unknown maximum. We need no compatibility of separately obtained maxima.

Two different obstructions survive. If the maxima stay concentrated, many edges between endpoints of active constraints must have many triangle tips **both inside and outside** the exceptional set. If a maximum spreads out but its simultaneous allocation fails, many owners in that maximum must have triangle blockers split across the neighbourhood of **one** outside point. Either result has a quantitative form. We do not exclude these two structures.

## 1. The partial request

Take a four-clique-free graph $G$ of maximum order $n=L(C)>M(C)$ at the least failing cap. Here $M(d)$ is the maximum triangle-free order of independence number at most $d$, and $L(C)$ uses safe rank at most $C$. Safety excludes bare edges and triangles, with witnesses frozen in $G$. Every neighbourhood is safe, so degrees are at most $C$. No tie-break is needed.

For any partition $V=Z\sqcup H$ let $m$ be the largest $|T\cap H|$ among original safe maxima $T$. Call an edge of $G[Z]$ active if both endpoints occur together in some original maximum. For $x\in H$ let $E_x$ consist of the active edges tipped by $x$, and let $R_x$ be their endpoints. Use only labels $x$ with no bare neighbour in $Z$.

**Lemma.** For any independent set $A$ of these labels put $R=\bigcup_{x\in A}R_x$. If $D\subseteq R$ meets all original bare edges and triangles inside $R$, then
$$
                         m\ge |A|-|D|.                         \tag{1}
$$

Add a vertex adjacent exactly to $R-D$. Its row is originally safe, so no old bare edge gains a tip and no four-clique is created. By [maximum order](CompanionForest.md#1-the-order-and-the-direction) there is an original maximum $T$ compatible with this vertex. In particular $T$ contains no edge inside the row. Now $((T\cap Z)-D)\cup A$ is originally safe. A mixed triangle would use just one label and an edge of this same $T$, hence an active edge having both ends in the row. A mixed bare edge is excluded by the label restriction. Comparing sizes with $C$ proves (1). The comparison set constructed after seeing $T$ need not itself be maximum.

In particular if $|A|>m$, a maximal disjoint collection of conflicts in $R$ has size at least $(|A|-m)/3$. Each $R_x$ lies in one safe neighbourhood. A conflict therefore needs at least two distinct labels.

## 2. Consequence of concentration

For a vertex $v$ let $Q_v\subseteq N(v)$ be a minimum set hitting all original blockers of $v$, namely single bare neighbours and pairs forming triangles with $v$. Put $q_v=|Q_v|$. Fix constants
$$
            \epsilon>0,\quad a>0,\quad a+3\epsilon<1/2,\quad
            h=C^{1/2+\epsilon}.
$$
Use $Z=\{v:q_v<h\}$ and $H=V-Z$. Then
$$
                      |Z|=O(h^2\log C).                         \tag{2}
$$
Indeed repeatedly choose a surviving member of $Z$, deleting it and all its remaining cover points. The pivots return in reverse order to every remaining safe set. After $d$ steps the bill is at most $(h+1)d$, and smaller-cap comparison and disjoint union force $M(d)<(h+1)d$ when $d>0$. Thus $d=O(h\log C)$ by [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex). At termination the bill covers $Z$.

Discard from $H$ every member of $\bigcup_{v\in Z}Q_v$, leaving $X$. By (2) we have $|X|=n-o(n)$ since $|Z|h=O(C^{3/2+3\epsilon}\log C)$. These labels have no bare contact to $Z$. Set $J_x=E(G[R_x])$. If $uv\in J_x$ for $x\in X$, then $v\in Q_u$ and $u\in Q_v$, by the triangle $uvx$. Write $E_*=\bigcup_{x\in X} J_x$.

**Theorem.** Suppose $m\le C^a$. For **every** $P\subseteq X$ of size $\Omega(n)$ put
$$
 d_P(e)=|\{x\in P:e\in J_x\}|,\qquad
 l_P(z)=|\{x\in P:z\in R_x\}|.
$$
For $e=uv\in E_*$ let $B_e=\{z\in Z:uvz\text{ is a triangle}\}$. Then
$$
 \boxed{\displaystyle
 \sum_{e\in E_*}d_P(e)\sum_{z\in B_e} l_P(z)
                    =\Omega(|P|^2/C^a).}                       \tag{3}
$$
A constant fraction of this lower bound comes from edges and tips satisfying
$$
 \begin{aligned}
 d_P(e),\ l_P(z)&\ge C^{1-a-4\epsilon}/\log^4 C,\\
 |B_e|&\ge C^{1/2-a-3\epsilon}/\log^4 C .
 \end{aligned}                                                  \tag{4}
$$
Both exponents are positive. The vertices counted in $l_P(z)$ tip actual active edges incident with $z$. They cannot also tip $e$ by four-clique exclusion.

In particular, mark all incidences $(e,z)$ satisfying (4) for $P=X$, with $z\in B_e$. **All but $o(n)$ vertices of $X$ occur in both roles**. Each such vertex $x$ has some marked incidence with $e\in J_x$, and some possibly different marked incidence with $z\in R_x$. Indeed a positive-density set missing either role could serve as $P$, contradicting (3)–(4) since both weights only decrease on restriction. For each marked incidence the two label sets are disjoint, so each role also has at least $C^{1-a-4\epsilon}/\log^4 C$ distinct opposite labels.

**Counting proof.** The number of bare edges inside $Z$ is at most $|Z|h$. There are at most $|Z|h^2$ triangles there. Draw arcs from each $v$ to $Q_v$. Every vertex of a triangle sends an arc to another vertex of that triangle. Following these arcs gives either a directed cycle or a mutual pair with the third vertex pointing into the pair. In both cases a directed path of length two with distinct vertices records the triangle.

Take a uniform $k=\lceil 4 C^a\rceil$ element subset of $P$. The expected number of induced label edges is $O(k^2 C/|P|)=o(k)$. The expected number of bare edges in the union of the rows is at most $|Z|h(kC/|P|)^2=o(k)$ since the two endpoints need distinct labels. Triangles with three distinct labels representing their vertices contribute at most $|Z|h^2(kC/|P|)^3=o(k)$, using $2a+4\epsilon<1$. These estimates use $|P|=\Omega(C^2/\log C)$ and the sampling probability for any specified distinct labels.

A triangle remaining to be counted has an edge $e$ in $J_x$ and third point $z\in R_y$ for distinct sampled $x,y$. It contributes to the sum in (3) before sampling. The use of $J_x$ here is essential. Its endpoints participate in active constraints at $x$, but $e$ itself need not occur in a maximum. Thus the expected number of these triangles is at most $(k/|P|)^2$ times that sum. On the other hand, after removing at most one label per induced label edge we have an independent set. By (1) the number of conflicts inside the original row union is at least $k-m$ minus the number of induced label edges, since even taking one point per conflict is a cover. Taking expectations proves (3).

For (4) use
$$
       \sum_e |B_e|\le 3|Z|h^2,\qquad |E_*|\le |Z|h,
       \qquad d_P(e),l_P(z)\le C .
$$
Terms with either weight below the first threshold total at most twice that threshold times $3C|Z|h^2$. Edges below the second threshold contribute at most that threshold times $C^2|Z|h$. Both bounds are $O(C^{4-a}/\log^3 C)=o(|P|^2/C^a)$.

## 3. When a maximum spreads out

Let $\alpha,\beta>0$, $f=\lfloor C^\alpha\rfloor$, $t=\lfloor C^\beta\rfloor$, and $g=2\alpha+\beta$. For this section require additionally
$$
                     2g<a,\qquad g<2\epsilon .
$$
The parameters can be chosen for every $g<1/7$. Suppose an original maximum $S$ has more than $C^a$ owners in $H$.

We seek $f$ independent owners in $S$ with $t$ records each, as in [LinearCore, Section 3](LinearCore.md#3-exact-maxima-and-a-common-safe-comparison). Each record uses an original blocker wholly outside $S$ and a mixed conflict connecting one of its points to $S$ outside the chosen owners. If that conflict uses two starts, reserve both whole blockers. All resources except the repeated owner are disjoint across records. The union of the blockers must be safe so they can be included in **one** originally safe $T$ outside $S$ with deficit $O(\sqrt{Cft\log C})$. Then returning any subset of the owners requires $t$ omissions per owner.

**Theorem.** If this construction fails, there is a point $b\notin S$ and $\Omega(C^{a-g})$ distinct owners $i\in S\cap H$ each having $\Omega(C^{1/2+\epsilon-g})$ triangles
$$
               ixy,\qquad x,y\notin S,\qquad
               x\in N(b),\quad y\notin N(b)\cup\{b\}.
$$
The pairs $xy$ are disjoint within each owner. The same $b$ serves the whole list. This is a restriction on the original graph even when the high-price owners do not all lie in the linear region of the earlier argument.

**Proof.** Put $F=f^2$ and $L=100Ft$. Try to construct $F$ groups first, without requiring independent owners. Within a group the blockers lie in one neighbourhood. Between groups require the first blockers to be anticomplete. At each stage let $B$ be all previously reserved outside points and $D\subseteq S$ the earlier owners and reserved base points. We have $|B|\le4Ft$, $|D|\le3Ft$.

If an unused $i\in S-D$ has $L$ disjoint blockers outside $S\cup N[B]$ (closed neighbourhood), take one start per blocker. In their union with $S-(D\cup\{i\})$ all conflicts are mixed, and a transversal has size at least $L-|D|-1$. Greedily reserve $t$ mixed conflicts and their corresponding whole blockers. Each choice removes at most three points from the set under test since only one start was taken per blocker. This is precisely the [local packing](PrescribedBatches.md#2-local-packing). The base points avoid all earlier owners and later owners avoid them in turn. If the construction finishes, the triangle-free graph on $F$ owners has $f$ independent points (a neighbourhood or a greedy colouring). Keep those groups. Complete the union of their blockers by clearing $S$ and their closed neighbourhood at cost $O(Cft)$ and applying smaller-cap comparison as in LinearCore.

Freeze a failed stage. For each $i\in S-D$ a maximal disjoint list gives a cover $K_i$ of fewer than $2L$ points for the restricted blockers. Any independent subset $I$ of $S-D$ can return after deleting $S,N[B]$ and those $K_i$ for $i\in I$. Thus for $d=|I|>0$,
$$
              M(d)< C+(C+1)|B|+2Ld=O(C^{1+g}).
$$
Consequently $\alpha(G[S])=O(C^{(1+g)/2}\sqrt{\log C}+|D|)=o(h)$. The degree inside $S$ of every owner is also $o(h)$ by triangle-freeness.

For each $i\in (S-D)\cap H$ take a maximal disjoint list of global blockers. It has at least $h/2$ members. Discard those meeting $S$, $B$, or $K_i$, losing only $o(h)$ members. Each surviving blocker touches the open neighbourhood of some $b\in B$. Otherwise it evades $K_i$ in its test domain. In particular $B$ cannot be empty.

For a fixed $b\in B$, fewer than $F$ owners of $S$ can each have $L$ disjoint blockers wholly in $N(b)-S$. Otherwise run the group construction afresh on these owners in this one safe neighbourhood. Protect all $F$ designated owners by excluding them from the base in every mixed test. Exclude also earlier base reservations. At most $4Ft$ blockers from any list can touch earlier outside reservations by disjointness. Hence at least $L-4Ft$ starts remain and at most $F+2Ft$ base points are excluded. The same transversal argument supplies every group. No cross-group separation is required because the whole outside union lies in $N(b)$.

Discard the fewer than $|B|F=O(C^{2g})=o(C^a)$ owners exceptional for any $b$ in this restart test. For each remaining high-price owner at most $|B|L=O(C^{2g})=o(h)$ members of its list are wholly in some $N(b)$. Every other surviving member must be a pair split across a neighbourhood that it meets. Assign it to one such $b$. Some $b$ gets $\Omega(h/|B|)$ pairs at this owner. Pigeonholing once more over owners proves the theorem.

## 4. A control for the split triangles

Take $s\ge2$ owners $i$, each with two disjoint private sets $X_i,Y_i$ of size $t\ge2$. Join the union of the $X_i$ completely to the union of the $Y_i$. Join $i$ just to $X_i\cup Y_i$. Attach a private leaf to each nonowner in those sets. Let $S$ consist of the owners and leaves.

This graph is four-clique-free. Its triangles are exactly $ixy$ with $x\in X_i,y\in Y_i$. Leaf edges are bare, so $S$ is maximum by charging each nonowner to its leaf pair. Every owner has $t$ disjoint blockers wholly outside $S$. Nevertheless any two whole blockers of different owners contain a bare cross edge. No safe comparison outside $S$ can carry both. For any $b\in Y_1$, all the other owners have $t$ disjoint triangles split across $N(b)$, precisely as in Section 3. The order $s+4st$ is below $2|S|\le M(|S|)$, so this does not show the pattern survives the Ramsey order hypothesis.

## 5. Scope

The two theorems use the same graph and the same price cut. Without the desired common comparison, either (3)–(4) hold throughout the large side or the split triangles of Section 3 coexist at one outside point. In particular, a graph with maximum pair codegree $o(C^{1-a-4\epsilon}/\log^4 C)$ **and** $o(C^{1/2+\epsilon-g})$ cannot avoid the comparison. The conclusions do not prove a profitable recovery. Tips from different books may interfere, and the split triangles have just one endpoint in the chosen safe neighbourhood. [Local checks](partial_rows.py) exercise the request, support count and packing arguments.
