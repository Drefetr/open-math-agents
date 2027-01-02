# Paying once for opposite shores

The sharp obstruction of [SharedBits](SharedBits.md) defeats even one new bare site. We can remove it at **one physical point per block** while allowing interactions between blocks. At sufficiently many coordinates the gain is of full Ramsey order. Section 3 shows that every deletion is necessary on the same interface, even on examples where no pure deletion of labels repays itself with a disjoint Ramsey graph.

## 1. Result

Fix $\gamma>0$, $K\ge1+\gamma$, $A>0$. Use a four-clique-free graph $H$ of safe cap $c$. Safety excludes triangles and edges without a supporting tip. There are $B\le u^A$ disjoint blocks. Each has $q$ coordinates with two disjoint shores per coordinate, all shores disjoint, where
$$
 (1+\gamma)\log_2 u\le q\le K\log_2 u.
$$
In one block the shores at coordinate $i$ have equal size $w_i$ with $\sum_i w_i=u$ and $w_i\ge u/(2q)$. Sizes may vary between blocks. Each union of one shore per coordinate in one block is independent. Edges between opposite shores are unrestricted. The maximum degree counting only edges between blocks is at most $\beta u/\log u$ for a sufficiently small fixed $\beta>0$.

Call such a union a pattern $U$. Require for every safe $T$ with $d=c-|T|<u/2$ that
$$
                    |U-T|\le d\qquad\text{for some pattern }U.             \tag{1}
$$
It suffices to check maximal selections by extending $T$. The hypotheses allow arbitrary contacts to the rest of $H$.

For all sufficiently large $u$ we can delete one point per block and install
$$
                m=\min\{\lfloor\eta u^2/\log u\rfloor,\,2^{q-2}\}           \tag{2}
$$
triangle-free sites with bare contacts only to surviving block points, at cap $c$, for a fixed $\eta>0$. Constants depend only on the three fixed parameters. Logarithms without a base are natural.

**Application to the least failing cap.** Take maximum order $N=L(C)>M(C)$ then minimum marks. With $H$ this graph and $c=C$ we must have $B\ge m$. The same test on a host with fewer marks of order $N-p$ requires $B+p>m$ at cap $C$, or $B+M(c)-N+p\ge m$ at smaller cap $c$. These follow by order, mark loss or smaller-cap comparison, respectively. No new edge is marked.

Take one pattern from every block. Their union has $Bu$ vertices and degree at most $\beta u/\log u$, so greedy independence gives
$$
                m\le B\le C(\beta/\log u+1/u).
$$
This excludes the configuration when $m\log u/C\to\infty$. For linear $u$ there is overlap with a simple deletion test. Deleting all blocks drops the cap by at least $\lceil u/2\rceil$ by (1), and already pays whenever $2Bu\le M(\lceil u/2\rceil)$, with $M$ the triangle-free Ramsey order. The new price permits $B$ far beyond that range.

In fact **when $q\ge2\log_2 u$ the configuration is impossible even at $u=\Omega(\sqrt C)$**. Otherwise $B\ge m=\Omega(u^2/\log u)$, so the union just chosen has size $X=Bu\ge C^{1+1/3}$ eventually. Apply [MixedConflicts §1](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover) with all induced edges as the cover. The degree bound implies
$$
          \beta u/\log u\ \ge\ \Omega((Bu/C)\log C/\log\log C).
$$
This contradicts the lower bound on $B$ since $u^2/C$ is bounded below. Here $u\le C$ by independence of a pattern and the polynomial block bound is automatic with $A=3$ by the greedy estimate. This conclusion uses no asymptotic upper estimate for $L(C)$.

## 2. Construction

Write $\ell=\log u$. Use a triangle-free site graph from [NeighbourhoodCodes §1](NeighbourhoodCodes.md#1-a-triangle-free-graph-with-expanding-small-sets) with parameter $r=\lfloor\epsilon u/\ell\rfloor$, where $\epsilon$ is a sufficiently small fixed constant. Its order is $\Theta(r^2\log r)$ and independence at most $K_0 r\log r$. Keep any $m$ sites, choosing $\eta$ small enough, but sample centres in the full graph. Each site has probability at most $K_1/r$ of belonging to the open neighbourhood of a uniform centre, and any $1\le j\le r$ sites have probability at least $\kappa j/r$ of being hit. Colour the sites properly with at most $K_2 r$ colours. Indeed by [Ramsey growth](RankLoss.md) any $n$ remaining vertices have an independent subset of size $\Omega(\sqrt{n\log(2n)})$. Removing these greedily costs $O(\sqrt{n/\log(2n)})$ colours from initial order $n$, by summing over halving intervals. All $K_i,\kappa$ are absolute.

Give each site a distinct binary word of length $q$ starting with zero. Within each colour require distance greater than $2\rho q$ between words for a small fixed $\rho>0$. This is possible greedily. Used words consume at most half the space. Earlier words of the same colour exclude at most $O(u)$ balls of volume at most $2^{H_2(2\rho)q}$, where $H_2$ is binary entropy (the bound follows by summing binomial probabilities with parameter $2\rho$). Choose $0<\rho<1/4$ with $(1-H_2(2\rho))(1+\gamma)>1$. These balls consume a vanishing fraction.

Each site uses only the shores indicated by its word in each block. Delete one point from shore one of the first coordinate in every block. For a given pattern, index a site by its distance from the **complement** of the pattern word, so distance counts agreements with the pattern.

* At distance zero there is at most one site. The deleted point belongs to this pattern since the site's first bit is zero.
* At distances from one through $\rho q$, the sites have distinct colours. We will provide distinct contacts in the pattern using those colours.
* At larger distances we supply enough contacts jointly by neighbourhood sampling.

Partition the surviving points of each shore into two banks, each of size at least $w=\lfloor u/(6q)\rfloor$. Use the first for the short distances and the second for the long ones. Both assignments are installed before seeing the pattern.

### First bank

For each colour choose one point per shore of every block, using fresh points for different colours. For that colour require no edges between the chosen points in different blocks. Also require that in each block at most $\rho u/24$ second-bank points see any chosen point in another block. Sites of the colour take the chosen points on their indicated shores only. This pays for the short distances by taking any one agreement per such site. The contacts are distinct even when two sites use the same coordinate.

Here are details ensuring the two requirements coexist. Make choices one colour at a time. At least $w/2$ points per shore remain by taking $K_2 r\le w/2$. Use independent uniform choices from these remaining sets. Put $D=\max(1,\text{maximum cross-block degree})$. For every crossing edge between available points forbid choosing both ends. Each event has probability at most $4/w^2$ and the sum of probabilities incident to a shore is at most $2D/w$, by averaging over its choice. Assign twice the true probability as local lemma weight. For small enough $\beta$, the sum of weights at a shore is at most $1/4$. The product bound over two shores is at least $(3/4)^2$, so simultaneous avoidance has positive probability as in [TraceBatches §1](TraceBatches.md#1-a-finite-criterion).

Conditional on avoidance, any prescribed choices at $k$ shores have joint probability at most $(4/w)^k$. Indeed discard conditions touching the $k$ shores from the numerator, leaving independent conditions, and charge their avoidance in the denominator at least $(3/4)^k$ by the same local lemma induction. For a target block write $a_x$ for the number of its second-bank points adjacent to candidate $x$ outside it. Then $a_x\le D$ and $\sum a_x\le 2uD$. For $Z$ the sum of $a_x$ over chosen points, expand the product of $1+(e^{a_x/D}-1){\bf1}_{x\text{ chosen}}$. The joint bound (and zero probability for conflicting prescriptions) gives
$$
                \mathbb E[e^{Z/D}\mid\text{avoidance}]
                        \le \exp(8(e-1)u/w).
$$
Thus the probability of exceeding $\rho u/24$ is at most $\exp(8(e-1)u/w-\rho u/(24D))$. Since $u/w=O_K(\ell)$, take $\beta$ sufficiently small to sum over $B$ blocks with total below one at each step. Fix a successful colour and continue.

### Second bank

For each site allow second-bank points only on its indicated shores, excluding those seeing any of its first-bank contacts in other blocks. For any fixed pattern and any long-distance site, at least $\rho q w-\rho u/24\ge \rho u/10$ points of the pattern remain eligible for that site.

Independently per second-bank point propose the neighbourhood of a uniform centre in the full site graph, restricted to retained sites. Use a fixed order on points. Retain an eligible proposal only if no earlier neighbour in another block proposed to the same site, even counting ineligible earlier proposals. This is the pruning rule of [SitePruning](SitePruning.md), with eligibility now varying by site. Within a block there are no clashes on indicated shores. Sites seeing any one point are independent in both banks, so the final contacts are bare.

For each site and each block the probability that earlier proposals block more than $\rho u/20$ points in that block is at most
$$
          \exp(2(e-1)K_1 u/r-\rho u/(20D)).
$$
Indeed sum proposals weighted by the number of later cross-neighbours in the block. The weights are at most $D$ with sum at most $2uD$. Apply the preceding exponential moment argument with probability $K_1/r$. On choosing $\beta$ small after $\epsilon$, a union bound over all sites and blocks costs less than $1/4$.

Fix a pattern and a set of $j\le r$ long-distance sites, $j>0$. In the absence of overload at least $\rho uj/20$ point-site incidences are eligible and unblocked just before their respective points propose. There are at most $u$ pattern points. Thus at least $\rho u/40$ points have at least $\rho j/40$ available sites. This test is known before each point's random draw. On the first $\lfloor\rho u/40\rfloor$ qualifying trials the conditional hit probability is at least $\kappa\rho j/(40r)$. Pad any missing trials with fresh coins of this probability. By successive uniform coupling and the binomial lower tail, for some fixed $\lambda>0$ depending only on $\rho,\kappa$, the probability of no overload and fewer than $\lambda uj/r$ distinct hits is at most $\exp(-\lambda uj/r)$. Padding is unnecessary on that event. This argument does not condition the draws on absence of overload.

Sum over the at most $B2^q$ patterns and at most $m^j$ choices at each size. The total is below $1/4$ for small enough $\epsilon$, since $u/r\ge\ell/\epsilon$. Also take $K_0 r\log r<\min(\lambda,1/2)u$. Thus every independent selection of long-distance sites has at least its size in distinct pattern contacts. Up to $r$ sites this follows directly, and above $r$ just $r$ sites already hit at least $\lambda u$ points. The choices of constants can be made in the order $\rho,\lambda,\epsilon,\eta,\beta$.

For any safe exterior selection $T$ after deletion, safety also held before deletion. If its deficit is below $u/2$, take its pattern from (1). For any compatible independent site set the three distance ranges supply disjoint points absent from $T$, counting the deleted point for distance zero. Their total pays the site count. A larger deficit pays by the independence bound. This proves (2).

## 3. Necessity and comparison on one host

Use $B=u$ blocks with balanced shore sizes, complete bipartite graphs at each coordinate and no other label edges. Take $q=\lceil2\log_2 u\rceil$. Enforce the $B2^q$ patterns as options in the [path switch host](SitePruning.md#3-separation-on-an-actual-host). Explicitly, with $l=2Bu$ labels and $f=B2^q$ options, make $l$ levels of binary switch trees on the options. An internal node is an edge whose ends see the option vertices in the respective child subtrees. In each level join each option to every label outside its pattern by a private path of length three. This host is triangle-free.

With $s_0$ paths, at fixed independent labels the optimum equals $s_0$ plus the optimum with direct option-label exclusions. Indeed a path contributes one internal point unless both ends are selected. Dropping all offending option vertices costs at most the number of lost points. In the direct system a level supplies $f-1$ without options and at most $f$ with them, since $j$ chosen leaves disable $j-1$ switch edges at branching nodes. One compatible option attains $f$. Thus cap is $s_0+lf+u$, every pattern occurs as the exact label part of a maximum, and every selection of deficit below $u$ has at least $u-d$ labels in one pattern.

Restrict deletions and new bare contacts to labels, retaining the rest of this host. **Any positive installation must delete at least one point in every block.** Otherwise the contacts of a single site on an untouched block are independent and miss an opposite pattern. Its maximum survives all deletions elsewhere and can take the site. The theorem attains this minimum and gains $\Theta(u^2/\log u)$ sites before the linear cost.

Even arbitrary label deletion followed by a disjoint Ramsey graph cannot yield positive order gain. To drop rank by $d$ requires at least $d$ deletions per block by the original maxima. Also $d\le u$ by dropping all labels from one maximum. For large $u$, $M(d)\le ud$ uniformly for $1\le d\le u$ by Ramsey growth (or greedy independence for $d<u$ and growth at equality). Thus $Bd$ already pays at least the possible disjoint recovery. This comparison is below extremal order and restricted to the stated interface.

The general first failure need not admit the common block description. Highly interacting blocks and traces outside every such description remain unresolved. [Checks](opposite_shore_codes.py) cover the simultaneous payment, switch ranks and deletion lower bound.
