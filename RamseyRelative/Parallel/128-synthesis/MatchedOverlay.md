# Keeping the label graph and matching all selected sites

There is a way to count a failed installation without paying the user multiplicity in the trace radius or the template degree in the tail exponent. Keep **all original edges between sampled labels** in addition to the template, after a small cleaning. An excess using $j$ sites now gives one old safe set at least as large as its old part, with **$j$ distinct points**, one per selected site. Each point is its own site's label or a lost contact of that site. Even a single rival taking contacts from many sites costs no factor in the exponent.

This extends [TemplateCeiling](TemplateCeiling.md) and uses a matching within one excess, complementing the union of requests in [BalancedRequests](BalancedRequests.md).

## 1. Installation and decoding

Let $R$ have order $n-k$, be four-clique-free and have safe rank at most $C-a$, $a\ge1$. Safety excludes triangles and bare edges (edges having no common neighbour). Take a triangle-free template $Q$ on sites with independence number at most $b$. Assign distinct labels $y_i$ in $R$. Let $B$ be the graph induced by the labels, drawn on the sites. Require
* $Q$ and $B$ are edge-disjoint,
* no triangle of $Q\cup B$ uses a $Q$-edge.

Install $Q\cup B$ on the sites. Start each site with all old neighbours of its label. At each old point $x$ retain contacts to an independent subset of its users in $Q$, keeping every isolate of that user graph. This includes the option of retaining exactly the isolates. No matching condition on users is needed.

Every template edge is bare by construction. No lost contact can be a sampled label, since the two users and that label's site would make a mixed triangle. After ignoring template edges the map to labels (identity on old points) preserves edges. Thus there is no four-clique, and any edge projecting to an old bare edge stays bare, since no triangle uses a template edge.

**Decoding theorem.** Suppose a safe $(C+1)$-set uses old part $U$ and sites $J$, $j=|J|$, so $a+1\le j\le b$ and $J$ is independent in $Q$. There is a safe $S$ in $R$, contained in $U\cup y(J)$, with $|S|\ge |U|$, and an injection $\phi:J\to S$ such that for each $i$
$$
 \phi(i)=y_i\quad\text{or}\quad
 \phi(i)\in U\cap N_R(y_i)\cap N_R(y_l)
          \quad\text{for a template neighbour }l\notin J
$$
in the second case with the contact at $i$ actually removed.

**Proof.** Give each site whose label already belongs to $U$ its own label. Let $J_0$ consist of the remaining $j_0$ sites. Form the bipartite graph of lost contacts between $J_0$ and $U$. Take a maximum matching of size $t$ and a minimum cover $Y\cup X$, $Y\subseteq J_0$, $X\subseteq U$. By bipartite matching duality each matching edge meets the cover exactly once and all cover vertices are matched. In particular $X$ contains no sampled labels.

Use
$$
             S=(U-X)\cup y(J_0-Y),\qquad |S|=|U|+j_0-t.
$$
It is safe in $R$. All required edges between distinct projected vertices lift among the retained representatives, including between sites by $B$. An old triangle would lift to a triangle, and an old bare edge to a bare edge. Give sites of $J_0-Y$ their labels and sites of $Y$ their matching points outside $X$. These points are not sampled labels. This proves the injection.

There is a second count on the original $U$. Writing $r=j-j_0$ for repeated labels, we have
$$
                      C-|S|=r+t-1,\qquad r+t\ge a+1 .
$$
Thus $U$ itself contains $r+t$ distinct representatives from repeated labels and matched losses. The enlarged $S$ carries all $j$ representatives, possibly using different ones.

## 2. A finite order gain test

Fix a label region $V$ of size $N$ and put $P=V\cup N_R(V)$. Start with $m$ sites of maximum template degree $\Delta$. Allow a further deletion of $z$ old points and of their sites if sampled, with $m>k+2z$. Fix an integer $L\ge1$. Write
$$
 \rho=C/N,\quad
 D=\binom m2/N + m\Delta\rho/2+
       m\Delta^2\rho/2 + m^2\Delta\rho^2/2,\qquad
 \lambda=m\rho+\Delta L C^2/N.
$$
At each $a+1\le j\le b$ take a list of safe extensions covering all old safe sets of size at least $C+1-j$ by containment. It suffices to use maximal safe sets of that size or larger. On $P$ cover their traces by $F_j$ symmetric-difference balls of integer radius $r_j<j$ centred at such traces. Write $u_j=j-r_j$. An order gain above $n$ at cap $C$ follows if
$$
 \boxed{\quad
 \frac{D}{m-k-2z}
 + |R|(em\rho/L)^L+
 \sum_{j=a+1}^b F_j\left(\frac{4e\lambda}{u_j}\right)^{u_j}<1 .
 \quad}                                                        \tag{1}
$$
The statement remains true if, given the sample and the installation, up to $z$ old points may be chosen so that only safe sets **avoiding those points** need the containment property. The lists and balls must be fixed before sampling. Delete those points and all their sites after installing. Safety after deletion implies safety before it. The decoded $S$ avoids the payment since both $U$ and $y(J)$ do. Extensions may use paid points.

**Cleaning.** Sample independently and uniformly with replacement. Delete a site for each duplicate pair, overlap edge, or mixed triangle. The expected bill is bounded by $D$. An overlap costs probability at most $\rho$ per template edge since degrees in $R$ are at most $C$ by neighbourhood safety. Two template edges with a closing label edge cost at most $\rho$ per wedge. A template edge with two label edges costs at most $\rho^2$ per choice of edge and third site by conditioning on the third label. Markov gives the first term. With failure probability at most the second term every old point sees at most $L$ sampled labels, counting repetitions, by a binomial subset bound.

**The tail estimate.** For a fixed centre $A\subseteq P$, $|A|\le C$, the injection leaves at least $u=u_j$ distinct target sites represented on $A$. Each target either has label in $A$ or sees a point of $A$ also seen by some template rival outside $J$. Work on the original sample before cleaning. Independently colour each site red or blue with equal probabilities. For a successful sample fix witnesses for $u$ targets. With probability at least $4^{-u}$ all those targets are red and their chosen rivals blue. Repeated rivals only increase the probability.

Condition on the colours and blue labels alone. Discard blue exposures exceeding the $L$ bound at any point. For each red $i$ let $A_i$ be the points of $A$ seen by at least one blue template neighbour of $i$. Then
$$
        \sum_{i\ \mathrm{red}} |A_i|\le \Delta L |A|.
$$
The independent red tests $y_i\in A$ or $N_R(y_i)\cap A_i\ne\varnothing$ have total mean at most $\lambda$ by the union bound. The chance of $u$ successes is at most $\lambda^u/u!\le(e\lambda/u)^u$ by counting subsets. We did not condition red trials on regularity or cleaning. Undo the colour split and sum over centres. This proves (1).

## 3. Scale at maximum order

Suppose $n=L(C)$, $N=\Omega(n)$, $k\le C(\log C)^A$ for fixed $A\ge0$, and $a\ge C^\zeta$ with $0<\zeta<1/2$. Take
$$
 m=2(\lceil C(\log C)^A\rceil+1),\qquad
 z=\lfloor m/8\rfloor,\qquad
 \Delta=\lfloor C^\gamma\rfloor,\quad 0<\gamma<\zeta .
$$
Use the [same Ramsey templates and lower bound](TemplateCeiling.md#4-conditional-application-and-the-depth-tradeoff) as before, so $b=O(C^{1-\gamma}(\log C)^{A+1})$. With $L$ a sufficiently large constant times $(\log C)^{A+1}$, the first two terms are $o(1)$ since $\Delta^2 C/N=o(1)$ and $m\Delta(C/N)^2=o(1)$. Also $\lambda=O(\Delta(\log C)^{A+2})$.

Taking $r_j=\lfloor j/2\rfloor$, some $j\in[a+1,b]$ therefore requires
$$
                      F_j\ge\exp(\Omega(j\log C)).
$$
Indeed each tail is at most $\exp(-c j\log C)$ for a fixed $c>0$, and there are only polynomially many indices. Take maximal separated lists separately by extension depth and sum their sizes for $F_j$. At a single depth $a\le d<j$ there are then $\exp(\Omega(j\log C))$ maximal safe selections separated on $P$ by more than $j/2$. For a conditional seed as in TemplateCeiling use the corresponding maximal extensions through the seed and count depth on the fresh part. The separation applies to the union region $P$ and may use points outside $V$.

For any fixed small enough $c'>0$ one may instead prescribe up to $\exp(c' j\log C)$ balls per index. There is a single cleaned installation for which **every** further deletion of at most $z$ old points and their sites leaves an intrinsic excess decoding outside those balls at its index, even after maximal extension. Indeed the probability estimate excludes every represented injection in these balls and the remaining order is above $n$. This conclusion concerns a preassigned list of balls. The excess and index may vary with the deletion.

The missing step is an upper bound on these simultaneous traces or a way to use them for recovery. The counting argument does not give a contradiction at Ramsey order. [Checks](matched_overlay.py) test the installation and matching decoder.
