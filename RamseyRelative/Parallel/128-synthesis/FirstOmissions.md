# First omissions across a family of maxima

**Result.** At Ramsey order, against each of any fixed number of prescribed maxima one can choose the same independent family of $\Omega(C/\log C)$ labels so that maxima covering the labels need at least
$$
                 \Omega\left(\sqrt{C\log\log C/\log C}\right)
$$
distinct additional entrants in total. In a [maximum-order first failure](DistanceRecovery.md) this applies to every choice of incident erasure witnesses. The finite theorem identifies the actual triangles required for sublinear reuse costs. A family below Ramsey order attains the quadratic reuse scale at two blockers, even using erasure witnesses at **every** incident edge of the labels.

## 1. Charge a point only when it first disappears

Use original bare edges and triangles as conflicts in a four-clique-free graph of safe rank $C$. Fix a maximum safe set $T$ and any ordered list of maxima $S_j$. Let $I$ be independent outside $T$. For each $i\in I$ fix $k\ge2$ disjoint blockers on $T$, meaning bare neighbour singletons or pairs forming triangles at $i$. Require **privacy**: every point of their union $F_i$ sees only $i$ among $I$. Thus different unions are disjoint.

Write $B_j=S_j\cap I$, $E_j=S_j-(T\cup I)$, $U=\bigcup B_j$, $Y=\bigcup E_j$, $q=|Y|$, $r=\max_j|E_j|$. Each $S_j$ omits at least $k|B_j|$ points of $T$. Hence
$$
 |T-S_j|=|B_j|+|E_j|\le kr/(k-1).
$$

At step $j$ take $D_j$ to consist of points of $T-S_j$ present in **all earlier** maxima of the list and belonging to $F_i$ for labels $i$ not yet seen in any earlier maximum. Up to and including the first appearance of $i\in U$, every point missing from $F_i$ at that appearance was counted at its first omission. Therefore $\sum_j |D_j|\ge k|U|$.

From $S_j$ remove first-time labels and first-time extras, then restore $D_j$. Any conflict must contain a restored point $t$. It cannot use a retained label by privacy, and it must use an old extra $y$ because $T$ is safe. Since $t$ was always present when $y$ appeared earlier, the conflict cannot be a bare pair. A triangle cannot use two restored points for the same reason. It must have the form
$$
                  t,y,w
$$
where $w$ is a retained point of $T$ or another old extra. The pair $yw$ **occurs together for the first time** in $S_j$. Otherwise that earlier maximum also contained $t$.

Form a bipartite graph between $D_j$ and those pairs $yw$, with an edge for every such triangle. A vertex cover of this graph destroys the conflicts by dropping each chosen restored point and one endpoint per chosen pair. The cap and the bipartite matching theorem give a matching of size at least $|D_j|$ minus the number of first-time labels and extras at this step. The resulting triangles have distinct restored points and distinct opposite pairs **over the entire list**. They need not be vertex-disjoint.

Let $P$ count the matched pairs. For each $y\in Y$ let $K_y=T-S_{j(y)}$ at its first appearance. Each matched pair $yw$ with $w\in T$ has $w\in K_y$. Consequently
$$
 \boxed{(k-1)|U|\le q+P
 \le q+e(G[Y])+\sum_{y\in Y}|N(y)\cap K_y|
 \le q+\binom q2+\frac{k}{k-1}rq.} \tag{1}
$$
This replaces the cubic estimate in [EntrantPaths](EntrantPaths.md). In particular a sublinear bill $q=o((k-1)|U|)$ requires almost $(k-1)|U|$ distinct such triangles or more. The bound holds for every ordering. In the absence of the two triangle types the bill is linear.

There is also a version without labels. Set $I=\varnothing$ and count **all** first omissions of $T$ instead. The same proof bounds $|T-\bigcap_j S_j|$ by $q+e(G[Y])+\sum_y|N(y)\cap K_y|$ with $Y=\bigcup_j(S_j-T)$. No blocker assumption is needed for this version.

## 2. Privacy at Ramsey order

Take $n\ge M(C)$ and any fixed $h$ prescribed maxima. Within any fixed positive fraction of the graph, [point sampling, section 2](PatternSampling.md#2-a-bare-or-triangle-alternative-in-one-prescribed-maximum) leaves $\Omega(n)$ common outsiders each with $2k$ disjoint blockers on each prescribed maximum, for $k=\Omega(\log\log C)$. Use a sufficiently small constant in $k$ and exceptional fraction for each maximum. The argument uses the external independence estimate recorded there.

Select candidates independently with probability $p=1/(10hC)$. Conditional on selecting $i$, the probability of another selected neighbour is at most $Cp$. Across the $h$ lists the expected number of spoiled blockers, those seeing another selected label, is at most $4khCp$ by the degree bound $C$. Thus the probability of adjacency or more than $k$ spoiled blockers is at most $Cp+4hCp\le1/2$. Drop all bad labels. Some outcome leaves $\Omega(n/C)$ independent labels with $k$ private blockers on each maximum. This trades a factor of order $\log\log C$ in family size for privacy compared with [the multiplicative exchange theorem](PatternSampling.md).

Apply (1) with $r\le q$ and $U=I$ to get the stated lower bound, using $n=\Omega(C^2/\log C)$ as in the same paper. In the edge-minimal maximum-order choice, every edge $ix$ has a safe $(C+1)$-set after erasure and dropping $x$ gives a maximum through $i$. Each chosen label has neighbours by its blockers. Use any such witnesses covering $I$, even all of them. The extras are measured separately relative to each prescribed $T$.

## 3. A quadratic control with actual erasures

Fix $m\ge2$. Build two copies indexed by $c=0,1$. Each has two sides $a,b$, a point $z_c$ and points $t^c_{ij}$ for $1\le i,j\le m$. All edges are specified below.

On each side use ports $u_1,\ldots,u_m$ and the following slots, each slot a single edge.

* Use $L_iR_i$ for $1\le i<m$. Join $u_i$ to $L_i$ and $u_{i+1}$ to $R_i$.
* For $1<i<m$ add the slot $P_iQ_i$ and edges $R_{i-1}P_i,Q_iL_i$.

In this triangle-free side graph all slot and port-to-slot edges stay bare. In a safe set the number of ports plus occupied slots is at most $2m-3$ plus one if any port occurs. Indeed between consecutive selected ports $u_i,u_j$ there must be an empty slot. Otherwise the first main slot chooses $R_i$, the last chooses $L_{j-1}$ and a switch from $R$ to $L$ empties the intervening auxiliary slot. For $j=i+1$ the main slot itself is empty. Different gaps use disjoint slots. Conversely one prescribed port $u_i$ allows all slots occupied by choosing $L$ before $i$, $R$ from $i$ onwards, $P$ through $i$ and $Q$ afterwards.

Join $z_c$ to every port in its copy. Give each port a separate point $w$ adjacent to it and $z_c$. Join all opposite ports within each copy and join $t^c_{ij}$ to the $i$th port of side $a$ and the $j$th of side $b$. Join all side-$a$ ports across the two copies by a complete bipartite graph. Finally add independent labels $x_{ij}$ seeing exactly $t^0_{ij},t^1_{ij}$. The cross-copy edges and the label contacts are bare. No four-clique occurs: within each copy the port graph is bipartite, the common neighbours of opposite ports are nonadjacent, and each $w$ or $t$ lies in only one triangle.

Take $T$ consisting of all $L,P,w,z,t$ points. It is safe. To bound any safe set, call a copy active if it uses a port. Each active copy loses at least one $z$ or $w$, so by the slot bound its possible net gain before counting $t$ and labels is at most one, and only if both sides use ports. At most one copy can do that by the bare cross edges. Each selected label costs both corresponding $t$ points. If any label occurs this offsets the possible gain. If none occurs, a copy using both sides still loses a $t$ to a selected port pair. Thus $T$ is maximum.

For each $i,j$ and each copy $c$, select just those two opposite ports there and fill the slots as above. Drop $z_c,t^c_{ij}$ from the base, keeping all other non-slot base points. This gives a maximum. Adding $x_{ij}$ creates exactly one conflict, the bare edge to $t^{1-c}_{ij}$. Erasing it gives a genuine excess witness since no support changes. Dropping that opposite endpoint gives the required maximum through the label. Across all these witnesses the $m^2$ labels have two private blockers each, but only $O(m)$ distinct extras occur, namely ports and alternate slot points. Thus the exponent in (1) is necessary for unrestricted graphs even with both incident erasures available.

The control has order linear in its safe rank and does not meet Ramsey order. It does not resolve whether the paired triangle charges in (1) can concentrate this strongly at maximum order. [Finite checks](first_omissions.py) verify slot bounds on small sides, the graph and witness properties, and first-omission bills in several orders. The general arguments are paper proofs.
