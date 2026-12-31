# The exterior of a stalled maximum

There is a global consequence of the [allocation](PartialRows.md#3-when-a-maximum-spreads-out) that does not require analyzing individual competing pairs. If the allocation stalls, clear a vanishing fraction of the graph. **All remaining mixed conflicts have two points on the prescribed maximum.** This gives two different contact scales on the same cut.

* In any positive-density region one can take $\Omega(C/\log C)$ independent exterior points, each tipping $\Omega(\log C)$ edges of the maximum, all those edges vertex-disjoint.
* An exterior safe selection of deficit $d$ with $d=o(C)$ needs average contact at least of order $\log^{3/2}(C/d)$ with the maximum. At the smaller-cap recovery scale this exceeds the global average by a growing factor. The extra contacts must be active in actual triangles.

The first conclusion uses the preprint independence estimate from [PatternSampling](PatternSampling.md#1-point-sampling-with-the-exact-overlap-correction). The second needs only the triangle-free estimate and classical Ramsey growth. Neither step assumes a residual subgraph preserves the cap.

## 1. One clearing

In a four-clique-free graph of order $n>M(C)$ at the least failing cap, take **any** original safe maximum $S$ of size $C$. As usual safety forbids bare edges and triangles in the original graph. Use $f,t,F=f^2,L=100Ft$ from PartialRows with $Ft=O(C^g)$, $0<g<1$. If its greedy construction finishes we have the common comparison (in its stated range). Otherwise freeze the first failed stage with reserved exterior points $B$, unavailable base points $D$ and covers $K_i$ for $i\in S-D$. Only the following facts are needed:
$$
 |B|\le4Ft,\quad |D|\le3Ft,\quad |K_i|<2L,
$$
where $K_i$ hits every original blocker of $i$ wholly outside $S\cup N[B]$. Indeed a maximal disjoint list there has fewer than $L$ members, each of size at most two.

Set
$$
 O=V-\left(S\cup N[B\cup D]\cup\bigcup_{i\in S-D} K_i\right),
 \qquad k=n-|O|\le C+7Ft(C+1)+2LC .
$$
Every neighbourhood is safe, so degrees are at most $C$. No bare edge joins $S$ to $O$, and no edge of $O$ has a tip in $S$. For $x\in O$ put $J_x=G[N(x)\cap S]$. Adjacent exterior points have **disjoint neighbourhoods on $S$**. For any originally safe $T\subseteq O$ write $J(T)$ for the union of the $J_x$ on vertex set $S$, including isolates. For every $A\subseteq S$,
$$
       T\cup A\text{ is safe}\quad\Longleftrightarrow\quad
       A\text{ is independent in }J(T).
       \tag{1}
$$
This is exact since the only possible conflicts are triangles $xij$ with $i,j\in A$. In particular $J(T)$ is triangle-free and $\alpha(J(T))\le C-|T|$.

## 2. Many simultaneous requests in the reverse direction

For any fixed $\eta>0$ there are $\xi,\lambda>0$ such that after removing **any** $Q\subseteq S$ of size at most $\xi C$, fewer than $\eta n$ points $x\in O$ have matching number below $\lambda\log C$ in $J_x-Q$. The exceptional points may depend on $Q$.

Suppose $N\ge\eta n$ points fail. For each take the endpoints of a maximal matching as a cover, padding to $b=\lceil 2\lambda\log C\rceil$ with private dummies. Colour $S-Q$ and dummies independently uniformly with $r$ colours. Put a point in bin $i$ if all its cover points and dummies receive colour $i$. Any independent subset of this bin can join $S$ after removing $Q$ and colour $i$, by (1). The sum of the bin independence numbers is at most $C+(r-1)|Q|$.

With $\rho=r^{1-b}$, each point survives with probability $\rho$ and adjacent points share a bin with probability exactly $\rho^2/r$ by disjointness. The weighted Jensen argument of PatternSampling with its independence function $\phi(u)=c\log(u+2)/(u+1)$ therefore gives
$$
             \rho N\phi(\rho C/r)\le C+(r-1)|Q|.
$$
Choose $r$ a sufficiently large fixed integer depending on $\eta$, then $\xi=1/(2r)$ and $\lambda$ small enough that $r^{-b}\ge C^{-1/2}$. The left side is at least $c' r N\log C/C>2C$ for large $C$ by Ramsey order, a contradiction.

Now prescribe any region of size $\epsilon n$ or larger and use $\eta=\epsilon/4$. Greedily select exterior points there, vetoing their closed neighbourhoods and putting the endpoints of $\lfloor\lambda\log C\rfloor$ disjoint current edges per point into $Q$. For a sufficiently small constant $c_\epsilon>0$, up to $c_\epsilon C/\log C$ choices the veto costs at most $\epsilon n/4$ and $|Q|\le\xi C$. The initial clearing costs $o(n)$. Thus we obtain an independent $I$ of the stated size with a single matching on $S$ partitioned among its points. Every $I'\subseteq I$ needs at least $\lfloor\lambda\log C\rfloor |I'|$ omissions from $S$ to enter. This reaches a linear total bill, with all witnesses on one maximum.

## 3. A higher contact scale for near maxima

For any originally safe $T\subseteq O$ put $d=C-|T|$. For each $x\in T$ let $a_x$ count the nonisolated vertices in $J_x$. These are active contacts, each lying on a triangle through $x$ and a second point of $S$. We claim, uniformly as $C/d\to\infty$,
$$
             \boxed{\displaystyle \sum_{x\in T} a_x
                        =\Omega\!\left(C\log^{3/2}(C/d)\right).}       \tag{2}
$$
Here $d\ge1$ by (1). In fact $\alpha(G[S])\le d$.

For a real $z\ge 4$ remove the $m_z$ points with $a_x\ge z$. The remaining union graph on $S$ has independence number at most $d+m_z$ by (1) and average degree at most $C^{-1}\sum_{a_x<z}a_x^2$. A triangle-free graph on $C$ vertices with independence number at most $u=o(C)$ has average degree $\Omega((C/u)\log(C/u))$. Here is a short proof. For average degree $D$ the elementary ordering bound gives $D\ge C/u-1$ (keep points earlier than every neighbour and use convexity). Restrict to at least half the vertices of degree at most $2D$, and take a uniform independent set $I$ there. At a retained vertex $v$, conditional on $I$ outside its closed neighbourhood, let $j$ neighbours remain unblocked. They are independent, so the conditional inclusion probability of $v$ is $1/(1+2^j)$ and the conditional expected number of selected neighbours is at least $j/4$. According as $j$ is below or above $(\log_2 D)/2$, the conditional expectation of
$D\,1_{v\in I}+|I\cap N(v)|$ is at least a constant times $\log D$ for large $D$. Summing gives $3D u\ge c_0 C\log D$, as required.

Take dyadic $z=2^j$ from a sufficiently large constant through $C/d$. Either $m_z\ge C\sqrt{\log z}/z$, or $d+m_z\le 2C\sqrt{\log z}/z$. In the latter case the average degree bound gives $\Omega(z\sqrt{\log z})$, with absolute constants for all sufficiently large $z$. Thus at every scale
$$
              z m_z+z^{-1}\sum_{a_x<z}a_x^2
                          \ \ge\ c_1 C\sqrt{\log z}.                \tag{3}
$$
Sum over the scales. Each $x$ contributes at most $2a_x$ below or at $a_x$, and at most $2a_x$ above it by geometric summation. The right hand side gives (2). The argument uses all subcollections obtained by thresholding this same $T$.

### Consequence at Ramsey order

Take $T$ intrinsically maximum in $G[O]$. It is originally safe. Smaller-cap comparison and disjoint union give
$$
         M(d)< k=O(C^{1+g}),\qquad
         d=O(C^{(1+g)/2}\sqrt{\log C}).
$$
Hence (2) forces $\Omega(C\log^{3/2} C)$ active incidences on this $T$. In contrast the entire exterior has at most $C^2$ incidences to $S$, averaging $O(\log C)$. More precisely, every safe $T$ of deficit at most $C^{1-\delta}$ for fixed $\delta>0$ draws $\Omega_\delta(C\log^{3/2} C)$ contacts from the **same** set
$$
             H=\{x\in O:a_x\ge c_\delta\log^{3/2} C\}
$$
for sufficiently small $c_\delta>0$, since lighter points cannot pay half of (2). This set has order $O_\delta(n/\sqrt{\log C})$. In Section 2 one can even restrict all the requests to its complement.

The concentration can be tested with a further common deletion. For $W\subseteq O$ set $K=k+|W|$ and let $d_W$ denote the intrinsic deficit on $O-W$. Then $M(d_W)<K$ and (3) holds for a maximum there. In particular, if $K\le C^{2-\gamma}$ for fixed $\gamma>0$, the same high contact conclusion holds with $\delta=\gamma/3$. This forbids paying the incidences entirely from any polynomially smaller exceptional set.

The unresolved gap is the size of $H$. Its upper bound saves only a logarithmic factor. Clearing it need not leave polynomially small relative deficit, and (2) at the newly increased deficit need not exclude a maximum made of the lighter points. Nor is the independent set of Section 2 guaranteed to lie in an exact exterior maximum. [Checks](exterior_contacts.py) test the cut identity, the bin probabilities and the simultaneous threshold accounting. These results are on paper.
