# How a short cover must hide the original erasure witnesses

The swap argument from [ContestedRows §7](ContestedRows.md#7-excluding-even-a-cover-after-a-rank-drop) can be used **without a rank drop**. There is a price even when every surviving vertex lies in an intrinsic maximum. We use the same original witnesses for many different openings.

* In the original extremal graph a cover of the maxima by bases of bounded deficit, provided the cover also tests down to the size of the bases, needs $\Omega(C^3/\log^5 C)$ members. This applies in particular to the number of distinct maxima.
* After deleting one point $v$, consider a short cover testing at least the first two levels. For almost every original edge, **every** erasure witness must avoid $v$ and contain two disjoint edges whose unique original tip is $v$. Thus deleting a vertex whose sole-tip edges form a star, including a vertex with no such edges, cannot give this short cover.
* Simultaneously, if there are many such singleton openings, one fixed witness contains many of these disjoint-edge pairs with different tips. Section 5 gives a weighted version for arbitrary openings and an extraction on physically disjoint points.

The word short in the second assertion includes $C^{2-\epsilon}$ bases of subpolynomial deficit for any fixed $\epsilon>0$. This is a structural alternative. We have no general upper bound on the size of the smallest cover.

## 1. Extremal choice and the finite test

Use [DistanceRecovery §1](DistanceRecovery.md#1-which-extremizer). At a least failing cap $C$, maximize order $n=L(C)>M(C)$ among four-clique-free graphs of safe rank at most $C$, then minimize marks and then bare edges. Safe means avoiding triangles and bare edges (edges with no common neighbour). Degrees in $G$ are at most $C$ since neighbourhoods are safe. By the two tie-breaks, erasing any edge $e=xy$ gives a safe $(C+1)$-set $W$ in $G-e$. Both ends occur. In $G$ all forbidden cliques in $W$ contain $e$, and there is at least one. Thus $W-x$ and $W-y$ are original maxima. If $e$ is marked, $W$ contains a tip of $e$.

Delete $Y$ and write $H=G-Y$. All selection tests in $H$ use **intrinsic** safety. Let $1\le b\le C$ and let $q\ge1$ bases $B_i\subseteq V(G)$ of sizes from $C-b+1$ to $C$ cover the maximal selections of deficit below $b$. Precisely, for every such $T$ some $i$ satisfies $|B_i\cup T|\le C$. This extends to every safe $T$ of deficit below $b$ by taking a maximal extension. The bases can meet $Y$ and need not even be safe. Define
$$
 V_b=\left(\sum_{j=0}^{b-1}\binom nj\right)^2,\quad
 r=\lceil\log_2(qV_b)\rceil,\quad
 L=3\binom{r+3}{3}+3\binom{b+3}{3}.
$$
The total number of safe selections of deficit below $b$ in $H$ is at most $qV_b$. In either direction their differences from a covering base have size below $b$.

## 2. Only a small set of vertices can enter near a base

For each $B=B_i$ let $E_B$ consist of the points outside $B$ occurring in some safe $T$ in $H$ with $|B-T|\le1$. Then
$$
                              |E_B|\le L.                           \tag{1}
$$
If $B$ survives and is intrinsically safe, take any independent family $I\subseteq E_B$ in $H$. Fix for each point at most one omission in $B$ allowing it to enter. Every subset of $I$ enters simultaneously after taking the union of its omissions, since all conflicts are cliques. This produces $2^{|I|}$ distinct selections of size at least $|B|$. **Payments may repeat.** Hence $|I|\le r$, and the elementary recursion $R(4,r+1)\le\binom{r+3}3$ bounds the order.

Otherwise designate one deleted point of $B$, or one forbidden clique inside $B$ in $H$. Every relevant $T$ omits exactly one designated point $u$. For fixed $u$ each entrant joins $B-u$ without payment. Independent entrants join together, so there are at most $\binom{b+3}{3}$ possibilities per $u$ by the cap and the same recursion. There are at most three choices.

## 3. The zero-loss bound

Count the original edges with some witness $W$ disjoint from $Y$ for which both $W-x,W-y$ are intrinsic maxima of $H$. There are at most
$$
                       q\left(2L+2\binom{b+3}3^2\right).               \tag{2}
$$
Indeed choose $B$ covering $W-x$, so $B\subseteq W-x$. Then $x$ belongs to $E_B$ by $W-y$. If $x$ has a blocker on $B$ in $H$, one fixed blocker leaves at most two choices for $y$ since $B-y+x$ is safe. If it has none, $x$ joins $B$ for free, as does each extra of $W-x$ outside $B$. The full free list has independence at most $b-1$ and size at most $f=\binom{b+3}3$. If $y$ is outside $B$ there are at most $f^2$ pairs. If $y\in B$, the original conflict cannot be a bare edge since $x$ is free. Its triangle needs a third point $z\notin B$ also on the free list. For each $(x,z)$ at most one point $y\in B$ works, because $W-y$ is safe, so $x,z$ have no other common neighbour in $B$. This proves (2).

At $Y=\varnothing$ every edge is counted. Write $m=|E(G)|$. By taking vertices first in their closed neighbourhoods in a random permutation and applying Cauchy,
$$
                m\ge (n^2/C-n)/2=\Omega(C^3/\log^2 C)
$$
by [classical Ramsey growth](RankLoss.md). If $b$ is bounded and $q\le C^3$, then $L=O_b(\log^3 C)$. This gives the first assertion, also immediate if $q>C^3$. For $b=1$ one can take the list of all actual maxima.

## 4. Allow one lost point, even the last tip

Suppose $b\ge2$. Write $U=N_G[Y]$, the union of the closed neighbourhoods of the deleted points. For an edge $e=xy$ with both ends outside $U$, use any erasure witness $W$. Let $J$ consist of edges other than $e$ in $W-Y$ that were marked in $G$ and became bare in $H$. Define
$$
                     c_Y(W)=|W\cap Y|+\operatorname{vc}(J).
$$
The edge $e$ cannot change status and $J$ lies inside $U$. The number of original edges touching $U$ **or** having some such witness with $c_Y(W)\le1$ is at most
$$
 \boxed{\quad C\bigl(|U|+3qL+(2b+5)q\bigr)+q|U| .\quad}                 \tag{3}
$$
All witnesses for edges outside this exception must therefore cost at least two.

First set aside the vertices of $U$ and all $E_B$. For each base and each $z\in E_B$, if there is an original forbidden clique on $B+z$ through $z$, designate one and set aside its other one or two points. Finally join base indices when their symmetric difference has size at most $2b+2$. On a spanning forest of this graph set aside both differences on every forest edge. This costs at most $(2b+2)q$ points. Also set aside one entire original conflict per originally unsafe base, costing at most $3q$ vertices. Outside the set-aside vertices membership in the bases is constant on each component. The total number of incident edges is bounded by the first term of (3).

Consider an edge avoiding those vertices with $c_Y(W)\le1$. Remove the deleted points in $W$ and a minimum cover of $J$. At most one point $w$ is lost, necessarily in $U$. Call what remains $W_0$. Then $W_0-x$ and $W_0-y$ are safe in $H$ with deficit at most one. Pick covering bases $B$ and $B'$ respectively. Each base differs from its selection by at most $b-1$ extra selection points and at most one extra base point. Hence their mutual symmetric difference has order at most $2b+2$ by the triangle inequality.

Outside the exceptional vertices, $y\in B$ and $x\in B'$ by (1). Forest membership therefore gives $x,y\in B\cap B'$. In particular $B\subseteq W_0$ since $x$ is already missing from $W_0-x$ and that selection misses at most one base point. The base must be originally safe. Otherwise its designated conflict in $W_0$ would use both endpoints, which were not set aside. In particular $xy$ is not bare.

Any original tip $z$ in $W_0$ lies outside $B$ and belongs to $E_B$ by $W_0-x$. The designated conflict at $z$ on $B+z$ necessarily uses both $x,y$, contradicting their survival. So the **only** original tip in $W$ is the removed point $w$. For fixed $B,w$, the original graph on $B+w$ has a conflict, and every such conflict is a triangle containing $w$ and $xy$. Choosing any one of them determines $xy$. This costs at most $q|U|$ further edges, proving the claim.

For $Y=\{v\}$ and every nonexceptional edge, $W$ misses $v$. Indeed if $v\in W$, every edge of $J$ would form an original triangle with $v$ not using $xy$, impossible. Therefore $J$ has cover number at least two. It lies in the triangle-free link of $v$, so contains two disjoint edges. Each has $v$ as sole original tip. This argument includes the case of several original triangles on $xy$.

## 5. Simultaneous price

For $k=|Y|$, the exceptional fraction in (3) is
$$
       O\left(\frac{(kC+qL+bq)C+qkC}{m}\right).
$$
For $k,b=C^{o(1)}$ and $q\le C^{2-\epsilon}$ it tends to zero, uniformly in the opening. For any probability distribution on openings satisfying these bounds, first fix an actual witness for each edge, independently of the opening. By averaging there is one witness on which the probability of cost at least two with ends outside $U$ is at least one minus this error.

In particular let $A$ be a family of vertices whose singleton openings have such covers. Take the uniform distribution on $A$. One $W$ contains the two disjoint sole-tip edges for each of $(1-o(1))|A|$ different tips outside $W$. All these edges are distinct by uniqueness. Each point of $W$ occurs in at most $C$ of the two-edge records by its degree, so greedy packing gives $\Omega(|A|/C)$ physically disjoint records when $A$ is nonempty. Their tips are distinct and external. If $|A|=\Omega(n)$ this gives $\Omega(C/\log C)$ disjoint records inside one witness with their tips outside.

There is an additional load bound using only the marked graph. Write $g_A(u)$ for the number of marked neighbours of $u$ in $A$. Each exposed tip uses **four** distinct marked contacts into $W$, so for the same witness
$$
  4(1-o(1))|A|\le\sum_{u\in W} g_A(u)
       \le (C+1)\max_u g_A(u).
$$
In fact the sum of the largest $C+1$ such degrees suffices. For example if the maximum marked degree is $o(C/\log C)$ then all but $o(n)$ singleton deletions have no short cover at these depths. More generally, if the uniform exceptional fraction from (3) is at most $\delta$, all but $\sqrt\delta\,m$ edges satisfy the exposure conclusion for at least $(1-\sqrt\delta)|A|$ tips **simultaneously for all their witnesses**. Count exceptional edge-tip incidences before picking any witness, and use Markov's inequality.

These bounds do not exclude concentrated marked contacts and many sole-tip losses in the general case. It isolates a simultaneous obstruction in the original graph. [Checks](erasure_exposure.py) exercise witness projections, including loss of the sole internal tip, and the two-edge extraction. These are paper arguments.
