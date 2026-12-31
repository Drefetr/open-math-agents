# Sparse requests and dense packings of short paths

Let $G$ be four-clique-free of maximum order $L(C)$ at safe cap $C$. As usual, safety excludes triangles and edges in no triangle. Delete any $k$ points and use the intrinsic remainder $H$. For an independent set $I$ of $t$ labels in $H$, let $m$ be the size of **any maximal packing** of paths of length two or three between labels, with distinct unordered endpoint pairs and pairwise disjoint interiors outside $I$. Labels may recur as endpoints. For large $t$,
$$
 \boxed{\begin{aligned}
       k+m & =\Omega(t^{3/2}/\sqrt{\log t}),\\
       k+m & =\Omega(t^2/\log^2 t)
               &&\text{if the labels are at mutual distance at least three.}
 \end{aligned}}                                                     \tag{1}
$$
In the second line all paths have length three. The stronger estimate still holds with $k$ increased by the number of shared neighbours if packing three-edge paths after excluding these neighbours. The constants are absolute. Taking $k=0$ gives conclusions in the original graph, with no preliminary assumption about deficit through the labels.

The second line uses sites that request only logarithmically many labels. We also prove an obstruction to using fewer. At most two labels per site allows at most $2t^{3/2}$ sites in this model. Reaching quadratic order up to powers of the logarithm requires request size of order at least $\log t/\log\log t$, and that order of request size suffices.

## 1. The recovery rule

Use the first graph of [RecoveryLayers](RecoveryLayers.md) alone. In a remainder $R$ choose independent labels $I$. Give each vertex $v$ of a triangle-free graph $Q$ a request $D_v\subseteq I$. Require
$$
      \left|\bigcup_{v\in J}D_v\right|\ge |J|
                    \quad(J\text{ independent in }Q).             \tag{2}
$$
Let $W_v=N_R(D_v)$, the union of the requested neighbourhoods. Require $W_v$ safe, with every original bare neighbour of a requested label isolated in $R[W_v]$. Require $W_v,W_w$ disjoint for $vw\in E(Q)$. Here original means in $R$. We only need legality of each individual request.

Remove $I$ and install $Q$ with each $v$ seeing $W_v$. No old bare edge gains support, site edges are bare, and there is no four-clique by the row conditions. If the selected sites are $J$, the old part of a safe selection can take every label in their union in $R$. Bare conflicts are excluded by isolation, each link edge is tested by a selected site, and independence excludes conflicts using two labels. Thus (2) preserves cap. If $R$ has order $L(C)-K$ we must have $|Q|-t\le K$.

## 2. Avoiding a sparse list of forbidden pairs

Fix $16\le L\le \log t$ and take $t$ sufficiently large. Write
$$
    q=\left\lceil 10\log t/\log L\right\rceil,\qquad
    b=\left\lfloor\min(t/(8q),t/L)\right\rfloor,\qquad
    r=\lfloor t/(Lb)\rfloor .
$$
Let $F$ be any graph of at most $t^2/(64q)$ forbidden pairs on the labels. There is a triangle-free $Q$ of order $rM(b)$ with requests of size $q$ satisfying (2), disjoint on adjacent sites, with every request independent in $F$. Here $M(b)$ is triangle-free Ramsey order. Only the request sets are asserted disjoint across edges. To apply Section 1 we will use disjoint label neighbourhoods.

**Proof.** Take $r$ separate copies of a triangle-free extremizer at $b$. Its maximum degree is at most $b$ by neighbourhood independence. Thus $\alpha(Q)\le t/L$, and $|Q|\le t^2$ by the elementary greedy bound $M(b)\le b(b+1)$.

Discard labels of $F$-degree above $t/(8q)$, losing at most $t/4$ labels. Process the sites in any fixed order. Draw $q$ successive uniform labels per site excluding those discarded, all labels of earlier neighbouring sites, all already drawn at the current site, and all their $F$-neighbours (only the current site's draws impose this last restriction). At most
$$
           t/4+bq+q+q\,t/(8q)\le 3t/4
$$
are excluded. For any prescribed $j$ sites and any $j$ labels, the probability all their draws lie in those labels is at most $(4j/t)^{qj}$. This bound holds conditionally at every specified draw, with no conditioning on the final outcome of earlier requests.

A failure of (2) would give such a confinement for some $1\le j\le t/L$, padding the union to $j$ labels. Its probability is at most
$$
   \sum_{1\le j\le t/L} t^{3j}(4/L)^{qj}
       \le \sum_{j\ge1}t^{-2j}<1,
$$
since $\log(L/4)\ge(\log L)/2$. In fact this enforces expansion for all site subsets through that size.

By [Ramsey growth](RankLoss.md), $rM(b)=\Omega(tb/(L\log t))$. Two choices give
$$
\begin{array}{c|c|c}
 L & q & |Q|\ \text{at least up to an absolute factor}\\ \hline
 16 & O(\log t) & t^2/\log^2 t\\
 \log t & O(\log t/\log\log t) & t^2/\log^3 t .
\end{array}
$$
This is a probabilistic existence proof. It uses no comparison between independently selected old maxima.

## 3. Packing actual paths

Let $F$ have the $m$ used endpoint pairs as edges. Delete the interiors of the packing to get $R$, so $K=L(C)-|R|\le k+2m$. For every nonedge of $F$ the two labels now have disjoint anticomplete neighbourhoods, by maximality. Indeed a common point or a crossing edge would give an available path. Its internal vertices are outside $I$ by independence.

**Separated labels.** Neighbourhoods are disjoint even across edges of $F$. Every independent set of $F$ is a legal request, since each neighbourhood is safe by four-clique exclusion and they are mutually anticomplete within the request. Disjoint requests have disjoint rows. If $m>t^2/(64q)$ with $L=16$ the conclusion already holds. Otherwise apply Section 2 to obtain
$$
                         k+2m\ge rM(b)-t .                        \tag{3}
$$
This proves the second line of (1). More generally after paying to remove shared neighbours one can apply the same assertion to the new remainder, counting only paths avoiding those points.

One can restrict the middle edges in advance as in [PrescribedForests](PrescribedForests.md). In the separated case, in the original disjoint rows list every bare edge, triangle, and edge incident to a bare neighbour of its own label within the whole union. Each crosses rows. For each record designate one crossing edge of that record and allow only the designated middle edges. In this version freeze statuses in $H$ for the recovery even after removing the path interiors. Any forbidden record in a request would still have its designated edge between two requested labels' rows, contrary to maximality and independence in $F$. No edge bare in $H$ gains support, and the insertion proof returns the labels in $H$. This handles also triangles across three different rows.

**More distinct pairs with bounded reuse.** In the separated case one may exclude an arbitrary initial list $F_0$ of endpoint pairs. The proof of (3) works with $F_0\cup F$ whenever $|F_0|+m\le t^2/(64q)$. If $k=o(t^2/\log^2 t)$, this gives $\Omega(t^2/\log t)$ distinct pairs with congestion $O(\log t)$ on interior vertices. Indeed start with an empty list, take a maximal packing avoiding the list, append its pairs and restore the interior vertices for the next round. Until the total exceeds $t^2/(64q)$ each round adds $\Omega(t^2/\log^2 t)$ pairs by (3), so at most $O(\log t)$ rounds suffice. The same reasoning works with the fixed designations above.

**Arbitrary independent labels.** At least $t/2$ labels have $F$-degree at most $4m/t$. Greedily colour these low-degree labels with at most $1+4m/t$ colours. Within each colour class of size $s$ the neighbourhoods are disjoint and anticomplete in $R$. Recover this class using $M(s)-s$ sites. Namely reserve $s$ independent anchors in a triangle-free extremizer of order $M(s)$ and use their neighbours' requests, each site requesting all its adjacent anchors. An independent site set extends by the unrequested anchors, proving (2). Use singleton classes for remaining labels. There are no edges across site graphs, so neighbourhoods from different classes can overlap freely.

Writing $s_i$ for the low-degree class sizes, [Ramsey growth](RankLoss.md) and Cauchy–Schwarz give
$$
       k+2m+2t\ \ge\ \sum_i M(s_i)
       \ \ge\ \frac{c t^2}{(1+4m/t)\log(2+t)}
$$
for an absolute $c>0$. Multiplying through gives $(k+m+t)^2=\Omega(t^3/\log t)$, proving (1).

## 4. Why pairs have a ceiling

Consider any triangle-free $Q$ satisfying (2) with requests of size at most $q$ and disjoint requests across each edge. Write $N=|Q|$. The graph has maximum degree at most $t$, since each neighbourhood is independent. Keep each label independently with probability $p$. Retain a site only if all its requested labels remain and a further independent coin of probability $p^{q-|D_v|}$ succeeds. Each site survives with probability $p^q$ and each edge with probability $p^{2q}$ by disjointness.

Deleting one endpoint per surviving edge leaves an independent set, whose size by (2) is at most the number of kept labels. Taking expectations,
$$
          Np^q-\tfrac12 Nt p^{2q}\le tp .
$$
At $p=t^{-1/q}$ this gives
$$
                    \boxed{N\le 2t^{2-1/q}.}                      \tag{4}
$$
For $q=2$ the exponent is attained by [CyclicSites](CyclicSites.md), starting with a singleton site per label and using the affine incidence construction. Each new site requests the two endpoint labels. To check (2), restrict to sites whose requests lie inside any fixed set of labels. The ordered operation cannot raise independence there since a selected new site can be replaced by a missing endpoint, and an operation whose new site is absent only adds an edge or leaves the restricted graph unchanged.

In particular $N\ge c t^2/\log^a t$ for fixed $a,c>0$ requires $q\ge\log t/(a\log\log t+\log(2/c))$. By applying (4) to induced subgraphs, even the number of sites with short requests obeys this ceiling. Section 2 attains the necessary order of request size for a polylogarithmic loss. This limitation is specific to disjoint requests across edges with the full expansion test.

## 5. A separation and the remaining gap

Partition $t$ labels into $128q$ nearly equal classes with $q=\lceil 10\log t/\log 16\rceil$. Forbid all within-class pairs. There are at most $t^2/(64q)$ such pairs for large $t$. A template that partitions the labels into wholly compatible groups and reserves anchors separately in each group has order at most $O(tq)$, since every group has size at most $128q$ and $M(s)\le s(s+1)$. Section 2 gives $\Omega(t^2/\log^2 t)$ sites for the same forbidden pairs.

These restrictions occur on actual disjoint neighbourhoods. For each forbidden pair join the labels by a separate path of length three, with private internal vertices. Use no other edges. The graph is triangle-free. A within-class pair makes a requested neighbourhood union unsafe, and every set avoiding these pairs works. The control is below extremal order. The separation concerns the specified labels with no extra payment.

The results are necessary structure for an order maximizer. The paths can still exist, and (1) does not force an affordable opening. In particular the second bound does not give a prescribed family of endpoint pairs, whereas the forest theorem does. [Checks](sparse_requests.py) exercise the expansion and path arguments. This is a paper proof.
