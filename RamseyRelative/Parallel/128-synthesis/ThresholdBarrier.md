# The sparse-region threshold at Ramsey order

There is a limitation to [ContactInformation](ContactInformation.md). **At its advertised large-site scale, its threshold sum necessarily fails on the original first failure, for every choice of the regions and preliminary deletion.** This happens already before drawing the random wiring. It does not show that the wiring fails for the reason detected by the sum. In fact the threshold can fail for every region choice on a host with a successful installation of the same order of magnitude.

The appropriate quantity in that example is how many positions each selection can pay across many separate templates. We give a finite rule, a dual bound for arbitrary installations and an exact family. All ranks below exclude triangles and edges without a supporting tip in the indicated graph.

## 1. When a threshold certificate already pays by deletion

Use a four-clique-free host $G$ of safe cap $C$. Delete $Y$ and consider $m$ regions $X_v$ and threshold $b>2s$ from ContactInformation, with $s$ the independence of the proposed triangle-free site graph. Assume $m\ge 2s$. Write $w(x)$ for the fraction of regions containing $x$ and $\bar X$ for their average size.

Suppose the sum test pays using a cover of all the following shallow safe selections, as in the maximal-set test. A test that independently rules out some selections in advance need not have this property. For every intrinsically safe $T$ of $G-Y$ with $|T|\ge C-s+1$, some covering set $A$ has
$$
 B_A=|\{v:|A\cap X_v|<b\}|\le a+|A\cap Y|,\qquad
 |A-T|\le C-|T|-a,\qquad a\ge0.                                      \tag{1}
$$
Indeed $T$ was originally safe. A term covering it cannot be omitted for having price at least $s$, since $|A\cap Y|\le |A-T|$. If the first inequality fails its term equals one. This works also for traces covering by the second inequality alone, without containment.

Thus $B_A<s$ and every other region meets $T$ in more than $b/2$ points. Consequently $\sum_{x\in T} w(x)>b/4$. Delete also
$$
          Z=\{x\notin Y:w(x)\ge b/(4C)\},\qquad
          |Z|\le 4C\bar X/b.                                          \tag{2}
$$
Every such $T$ meets $Z$, so the new cap is at most $C-s$. No missing support can increase safety. At a least failing cap with $N=L(C)>M(C)$ this directly contradicts smaller-cap comparison if
$$
                       |Y|+4C\bar X/b<N-M(C-s).
$$
Here $M$ is triangle-free Ramsey order at a given independence bound. This calculation needs only (1), with no probabilistic estimates.

## 2. Many simultaneous witnesses to failure of (1)

Fix the graph of maximum order at the least failing cap. Take $l=\log C$, $t=\log l$ and $\epsilon=(t/l)^{1/3}$. Suppose
$$
      m=\Theta(C^2/l^2),\qquad |Y|\le m,\qquad
      \max\{g,\Delta\}=O(C/l),
$$
where $g$ is maximum site degree and $\Delta$ bounds the induced degree in each region of $G$. The regions may be chosen after $Y$. They may include deleted points provided the degree bound applies on the entire region. Assume $2s<b\le C$. No mark tie-break is used.

First, $s=\Omega(C)$. We include the degree estimate for clarity. In a triangle-free graph of maximum degree at most $D\ge2$, a uniform independent set has average inclusion probability $p=\Omega(\log D/D)$. At a vertex expose its choice outside the closed neighbourhood. With $z$ unblocked neighbours, its conditional inclusion probability is $1/(1+2^z)$ and the expected number of chosen neighbours is $z2^{z-1}/(1+2^z)\ge z/4$. Averaging at a uniform vertex gives $\mathbb E z\le4Dp$, hence $p\ge2^{-1-4Dp}$ by convexity, proving the estimate. Take $D$ a sufficiently large constant times $C/l$ on the site graph. In particular $b=\Omega(C)$.

By [MixedConflicts §1](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover), applied with all induced edges as cover, every such region has
$$
                       |X_v|=O(C^2t/l^2).                              \tag{3}
$$
For size below $C^{4/3}$ this is immediate, and above it the average degree is at least a constant times $(|X_v|/C)l/t$. Thus (2) would already pay since $N-M(C-s)>M(s)=\Omega(C^2/l)$ by disjoint union and [Ramsey growth](RankLoss.md).

More strongly, **before any regions are chosen**, put $d=\lceil\epsilon C\rceil$. We can fix
$$
                    h=\Theta(\epsilon^2 C/l)
$$
pairwise disjoint sets $T_i$ of size $C-d$, intrinsically safe in $G-Y$. Indeed $M(d)=\Omega(\epsilon^2 C^2/l)$ dominates $m$. Choose the constant in $h$ small enough that $|Y|+hC<M(d)$. Repeated smaller-cap comparison gives each next selection outside the preceding ones, since $N-M(C-d)>M(d)$. Restore the preceding vertices, which cannot hurt safety.

For **any** allowed region $X$, the uniform law on this same list satisfies
$$
             \mathbb E_i|T_i\cap X|\le |X|/h=O(\epsilon C).              \tag{4}
$$
Thus a single law of entropy at most $\log h$ and point marginals at most $1/h$ misses every region at threshold $b$ with probability $1-O(\epsilon)$. The assertion persists on arbitrary maximal extensions in $G$, adding at most $d$ to each overlap. For any tuple of regions, on all but $O(\sqrt\epsilon)$ of the indices, all but $O(\sqrt\epsilon)$ of the sites meet $T_i$ in fewer than $b/2$ points, by two applications of Markov. Even allowing the tuple to include points of $Y$ does not help. Every possible representative satisfying the second inequality of (1) adds at most $d$ points. Hence these same indices force $B_A=(1-o(1))m$ while $a+|A\cap Y|\le d$. Even counting just the independence number on the missed sites would give $\Omega(C)>d$ by the degree estimate.

This law certifies a barrier to the threshold argument. Its members are not claimed to be excesses in the installed graph, and it does not replace the coupled response law of ContactInformation. In particular the small-miss premise used there to deduce large information cost is a substantive extra hypothesis.

## 3. The actual joint requirement

For any proposed bare installation retaining $H=G-Y$ with unchanged old supports, take a safe exterior $T$ of deficit $d_T=C-|T|$. Write $N_T(J)$ for its points contacted by the sites in $J$. Exactly the following is required at this $T$ and all its subsets:
$$
             |N_T(J)|\ge |J|-d_T\quad\text{for every independent }J.      \tag{5}
$$
Necessity follows by using $T-N_T(J)$, and that is also the largest usable subset of $T$. Equivalently for each independent $J$ there is a matching of all but at most $d_T$ of its sites into $T$, by Hall with $d_T$ dummy points.

Apply this to §2. Fix **one** maximum independent site set of size $s$. Success would require at least $s-d$ distinct matched contacts into each $T_i$. All the matchings coexist, with disjoint old endpoints, allowing a site to serve many different selections. For all but $O(\sqrt\epsilon)$ of the indices, all but $O(\sqrt\epsilon)$ of this fixed independent set have region overlap below $b/2$, by applying (4) to just those $s$ regions. Thus $\Omega(hC)$ distinct matched contacts would have to come from below the threshold when rows use their assigned regions. The test in (1) loses precisely this possibility.

There is also a Ramsey upper bound on confinement. For **any** group $J$ of sites, not necessarily independent, put $w=|N_T(J)|$. Then
$$
                        |J|+w\le M(w+d_T).                              \tag{6}
$$
Retain the induced site graph on $J$, append its $w$ contacted points as independent anchors and use the installation contacts. This is triangle-free since each old point sees independent sites. By (5) any independent site subset plus its available anchors has size at most $w+d_T$. This proves (6) even when $T$ originally had internal edges.

## 4. Separate templates sharing a deficit

In $H$ take blocks indexed by $i$, each consisting of $r_i\ge1$ disjoint groups of points with independent union **within the block**. Points in different blocks may be adjacent or even coincide. Count missed groups with multiplicity across blocks. Suppose
$$
       \sum_i |\{j:T\cap P_{ij}=\varnothing\}|\le C-|T|
                \quad\text{for every safe }T\text{ of }H.              \tag{7}
$$
When points repeat, testing just maximal sets may miss violations. Then one can add
$$
                         \sum_i (M(r_i)-r_i)                           \tag{8}
$$
bare sites at cap $C$. This gives an order gain if (8) exceeds $|Y|$.

Indeed take a separate extremal triangle-free graph for each block and distinguish $r_i$ independent anchors (independence is exact by adding an isolate otherwise). Keep its nonanchors as sites, with no edges between templates. Replace each anchor by contacts from its site neighbours to its whole group. Every site has an independent row and every old point sees independent sites, so all new edges are bare. In each template $j$ independent sites see at least $j$ anchors, since otherwise adjoining the unseen anchors violates the independence bound. All these anchor groups must be missed by an accompanying safe $T$. Summing proves the claim. This uses the anchor construction of [SurplusGroups](SurplusGroups.md) with one joint quota across incompatible blocks.

For comparison, deleting the union of any $p\le C$ groups drops the cap by at least $p$ by (7). Thus at a first failure this union plus $Y$ must cost at least $N-M(C-p)$. The template gain does not need to pay for deleting those groups.

### Concentration required for the separate construction

At the scale of §2 the separate construction from (7) also cannot pay. In fact a useful concentration result needs no site degree hypothesis. Suppose (8) is $\Omega(C^2/\log^2 C)$ and exceeds $|Y|$. Keep just blocks with $r_i\ge C/\log^3 C$, and let $R$ be their total number of groups. By (7) at the empty set there are at most $C$ groups overall. The discarded gain is $O(C^2/\log^3 C)$ even using $M(x)=O(x^2)$. Thus $R=\Omega(C/\log C)$ and there are at most $\log^3 C$ retained blocks. Their union costs at most $C\log^3 C$ since each block is independent.

Write $r_*$ for the largest retained size. The total gain including discarded terms is $O(Rr_*/\log C)$ by Ramsey growth on the retained range. Deleting all retained groups gives
$$
    \Omega(R^2/\log C)\le M(R)< |Y|+C\log^3 C
                   \le O(Rr_*/\log C)+o(R^2/\log C).
$$
Hence $r_*=\Omega(R)$. One template must supply a positive fraction of all gain. If the gain is $\Theta(C^2/\log^2 C)$ this forces $R=\Theta(C/\sqrt{\log C})$.

But if the installed site graph has degree $O(C/\log C)$ as in §2, remove the discarded templates first. The remaining site graph still has $\Omega(C^2/\log^2 C)$ vertices and the same degree bound. Thus its independence is $\Omega(C)$ by §2, impossible since it is at most $R$.

More generally, for **any** successful bare installation, deleting all old neighbours of an independent site set $J$ costs at least $N-M(C-|J|)-|Y|$ old points by (5). Thus at the scale of §2 the rows of every linear-sized independent site set must collectively reach $\Omega(N)$ old points (use $M(C)=O(C^2/\log C)$ and $N-M(C-|J|)>M(|J|)$). This rules out confining such a set to polylogarithmically many independent blocks even with adaptive assignments.

## 5. Exact capacity with incompatible rows

Take a complete bipartite graph on sides $A,B$ of size $C$ each and remove rectangles $A_i\times B_i$, where the nonempty $A_i$ are disjoint and likewise the $B_i$. Set $r_i=\min(|A_i|,|B_i|)$ and assume
$$
            \sum_i r_i+\max_i(|A_i|+|B_i|)\le C.
$$
Use this graph as $H$ with no deletion. A safe set is independent. It lies on one side or inside a single hole $A_i\cup B_i$, since a mixed nonedge determines its unique hole. The cap is exactly $C$.

**The maximum number of new sites with all new edges bare and all old edges unchanged is exactly (8).** In each hole pair $r_i$ distinct points of each side across the hole, one group per pair. A pure selection misses at most one group per omitted side point. A mixed selection has enough deficit for all groups. Thus (7) holds.

Conversely every site must contact both entire-side maxima. Its independent row therefore lies in one unique hole. For the sites assigned to hole $i$, use (6) on the maximum given by the side of its smaller part. They contact $w\le r_i$ points there, so their number is at most $M(w)-w\le M(r_i)-r_i$. The latter function increases strictly by disjoint union with an edge. This bound allows arbitrary legal edges between types. Equality forces every smaller part to be fully contacted and the augmented graph of (6) to be Ramsey extremal there, on both sides for balanced holes.

For a scale comparison let $q=\lceil\log C\rceil$ and take $q$ balanced holes of width $w=\lfloor C/(256q)\rfloor$. Formula (8) gives $\Theta(C^2/\log^2 C)$ sites. The constructed site graph has $g\le w$ by triangle-freeness of each template and $s\le qw$. Take $b=\lfloor C/4\rfloor$. Even the positive exponent requirement in ContactInformation holds for $\Delta\le w$ for large $C$, since $(b-2s)/(8w)>(7+o(1))\log C$ while $\log(2mC)\le(3+o(1))\log C$.

Yet for **any** $\Delta=O(C/\log C)$ a region cannot meet both sides in at least $b$ points each. Each point misses at most $w$ opposite points, giving induced degree at least $b-w$ in such a region. One entire-side maximum therefore misses threshold at half the sites or more. Its representatives in (1) can only be subsets of that maximum with $a=0$. Thus even optimising all regions cannot make the full threshold sum pay.

The example has order $2C$, far below Ramsey order. It separates the two recovery tests. It does not supply (7) at a least failure or prove a universal order gain.
