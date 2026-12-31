# Weighted sampling of deletion patterns

The obstacle to [pattern sampling](PatternSampling.md) is that adjacent candidates can request many of the same marked points. First suppress the total edge weight of just such pairs by the [shared history](SharedHistory.md) construction. Then sample the colours. The two losses multiply in a way that allows **order $\sqrt{\log C}$ marked points** in place of order $\log\log C$.

In the [collision alternative](AbsorbingCycles.md#4-consequence-for-three-edges-per-owner), one can consequently select repeated contacts in one independent family, with growing disjoint payments on **both** prescribed selections away from the contacts. The asymptotic statements use the same preprint independence estimate as PatternSampling. We isolate that input below.

## 1. Finite inequality

Let $G$ be four-clique-free of safe cap $C\ge2$. All forbidden bare edges and triangles are original. Let $T$ be safe of size $C-a$, and let $N>0$ candidates $x$ outside $T$ each admit insertion into $T$ after deleting a set $P_x\subseteq T\cap N_G(x)$ of at most $b$ points. At most $k$ of these are marked neighbours (the edge to $x$ lies in a triangle). Take integers $b,k,s\ge1$, $r\ge2$ and set
$$
 L=s+1+\lceil4k\log C\rceil,\qquad W=e(2kL)^k,\qquad \rho=r^{1-b}.
$$
Suppose $W\le C$, $0<\gamma\le 1/W$. Let $f$ be any decreasing convex function giving $\alpha(H)\ge |H| f(\bar d(H))$ for nonempty induced subgraphs of $G$, with $\bar d$ the average degree. Then
$$
 \boxed{\quad \gamma\rho N f\left(\frac{\gamma\rho C}{r}
              \left[1+\frac{8e^2 k r^k}{s}\right]\right)
                  \le |T|+ra .\quad}                              \tag{1}
$$

For each $t\in T$ take the candidates requesting it as a marked point. This set lies in $N_G(t)$, hence is triangle-free and has size at most $C$. Each candidate occurs in at most $k$ sets. Apply [SharedHistory, Section 3](SharedHistory.md#3-one-step-and-its-cost) with these sets all active, no passive members and $D=k$. Its weight calculation gives random weights $0\le w_x\le W$ of mean one. On the edges $xy$ whose ends share such a set,
$$
                 \sum_{xy}\mathbb E[w_xw_y]\le 4e^2 CNk/s .
$$
For clarity, the update at each set keeps either a sparse remainder or one removed independent class, with inverse probability rescaling. The mass remaining after removing concentrations in past classes has second moment at most $2e$ times the squared set size. The surviving edges at that update therefore cost at most $2e$ times the squared size divided by $s(1-1/(2k))$. Charge an edge at its last shared update and sum squared sizes at most $CNk$. For every other edge the expected product is exactly one by conditional mean preservation, since no update touches both ends. These calculations use no independence estimate.

Given the weights, sample each candidate independently with probability $\gamma w_x$. Independently colour $T$ and private padding points uniformly with $r$ colours, padding each request to size $b$. Keep each sampled candidate in the bin of its pattern if monochromatic. Expected total occupancy is $\gamma\rho N$. For adjacent $x,y$ the probability of a common bin before weight sampling is
$$
                     (\rho^2/r)\,r^{|P_x\cap P_y|}.
$$
Every intersection point is marked for both because it tips $xy$. Thus twice the expected total within-bin edge count is at most
$$
       (\gamma^2\rho^2/r)(NC+8e^2 CNk r^k/s).
$$
Any independent subset of a bin can enter together after deleting that colour in $T$. The bin independence numbers therefore sum to at most $|T|+ra$ in every outcome. Apply Jensen to nonempty bins weighted by their orders times outcome probabilities, and use monotonicity to get (1).

## 2. A uniform threshold for marked contacts

Assume the [independence input of PatternSampling](PatternSampling.md#1-point-sampling-with-the-exact-overlap-correction), $f(u)=c\log(u+2)/(u+1)$ with absolute $c>0$. For every $\eta>0$ there are $\xi,\lambda>0$ such that when $a\le\xi C$, fewer than $\eta C^2/\log C$ candidates have patterns satisfying both
$$
             b\le\lambda\log C,\qquad k\le\lambda\sqrt{\log C}.   \tag{2}
$$
Here and below use integer floors for request limits. Choose $r$ a large constant depending on $\eta,c$, then $\xi=1/(2r)$ and $\lambda$ sufficiently small. In (1) use the two bounds as $b,k$ and take $s=\lceil 8e^2 k r^k\rceil$. Then
$$
 \log W\le k^2\log r+O_r(k\log\log C)=O_r(\lambda^2\log C)+o(\log C).
$$
We may ensure $W\le C^{1/4}$ and $\rho\ge C^{-1/4}$. Take $\gamma=1/W$. The argument of $f$ is at most $2\gamma\rho C/r$ with $\gamma\rho C\ge C^{1/2}$. For sufficiently large $C$ the left side is at least $c r N\log C/(9C)$, contradicting $|T|+ra\le 3C/2$ at the stated population.

A blocker on $T$ for $x$ is a bare neighbour singleton or the other two points of a triangle through $x$. Taking all bare neighbours and both ends of a maximal matching of triangle blockers gives an insertion pattern. Consequently outside the exceptional population every candidate has either $\Omega(\log C)$ bare neighbours or $\Omega(\sqrt{\log C})$ disjoint triangle blockers on $T$. If all mixed conflicts use two points of $T$ and adjacent candidates have disjoint neighbours there, one gets $\Omega(\log C)$ triangle blockers by [ExteriorContacts](ExteriorContacts.md#2-many-simultaneous-requests-in-the-reverse-direction). Indeed in this case the overlap term vanishes, so use unit weights and $\gamma=1$ in the bin proof.

The threshold statement remains valid on any prescribed subset of $T$ still meeting the deficit bound. The exceptional population can change with the subset.

**Simultaneous consequence without a cleared cut.** Fix any constant number of originally safe sets of size $C-o(C)$ and a pool of at least $\eta C^2/\log C$ candidates outside their union. There is an independent family of $\Omega(C/\log C)$ candidates each with $\Omega(\sqrt{\log C})$ disjoint blockers on each set. Disjointness across candidates is simultaneous on each prescribed set. Blockers on different prescribed sets may overlap if the sets do.

Indeed, choose candidates one at a time and exclude their closed neighbourhoods from the candidate pool. On each prescribed set separately remove the used blockers before applying the threshold again. Up to $c' C/\log C$ choices, the neighbourhoods cost at most $c'(C+1)C/\log C$ and the used points on each set cost $O(C/\sqrt{\log C})$. Choose $c'$ small, and take the exceptional fraction per set less than $\eta$ divided by twice the number of sets. The next candidate exists by a union bound. This gives a simultaneous total payment of order at least $C/\sqrt{\log C}$ per comparison.

## 3. Repeated contacts with separate witnesses

Use a cleared cut with exact safe base $S$, safe $T\subseteq O$ of deficit $o(C)$ and the paired indices of [AbsorbingCycles](AbsorbingCycles.md). Suppose at least $\eta C^2/\log C$ candidates collide under the original conflict charging rule, in blocks of size $H\le C^{1-\delta}$ for fixed $\delta>0$. Assign each one a witnessing link edge $ii'$ and a terminal index $j$ in the block of $i$, where $xt_j$ is charged by a forbidden set. Thus $xii'$ is a triangle and $i\ne j$. Record the whole terminal conflict, including its third vertex when present. Group by $(i,j)$. There are at most $CH$ groups, each independent by the cleared cut.

For integers $1\le w\le c_1\sqrt{\log C}$ we can select $\Omega(C/(w\log C))$ groups with disjoint index pairs and exactly $w$ candidates per group, all selected candidates **jointly independent**. Each selected $x$ additionally has
$$
       \left\lfloor c_2\log C/w\right\rfloor
          \text{ disjoint triangle blockers on }S,\qquad
       \left\lfloor c_2\sqrt{\log C}/w\right\rfloor
          \text{ disjoint blockers on }T .                         \tag{3}
$$
Here $c_1,c_2$ are sufficiently small positive constants. All additional blockers are disjoint across all candidates and avoid every recorded contact, including the paired points at $i,j$ and the other endpoints of the original conflicts. The original records themselves may overlap within a group.

To prove this, at each step reserve all earlier records, both paired positions of their indices $i,j$, and all earlier additional blockers. Discard candidates whose records or paired positions touch the reservation. Each reserved vertex costs $O(C)$ candidates, since record vertices other than $x$ are neighbours of $x$ and each paired position has a unique mate. Also discard selected candidates and their neighbours. After $g$ groups the reservation has size $O(g(w+c_2\log C))$. Thus up to $g=\lfloor c_3 C/(w\log C)\rfloor$ with small enough $c_3$, the discarded population is below a quarter of the initial lower bound and the remaining parts of $S,T$ meet the deficit thresholds of Section 2.

Use Section 2 separately on the remaining parts of $S,T$, with population parameter $\eta/8$. Outside the union of the exceptions each candidate has disjoint lists of lengths at least $c_4\log C$ and $c_4\sqrt{\log C}$ respectively. Some group contains at least $w$ such candidates, since $wCH=o(C^2/\log C)$. Take any $w$ of them. Delete their recorded points and paired positions from consideration for the additional lists. This loses $O(w)$ entries per list. Greedily choose (3) for each candidate in turn, losing at most $2c_2\log C$ further entries on $S$ and $2c_2\sqrt{\log C}$ on $T$ from previous choices in this group. Taking $c_1,c_2$ sufficiently small compared with $c_4$ proves the assertion. The constants can be fixed in the order $c_4,c_2,c_1,c_3$.

For example $w=\lfloor(\log C)^{1/4}\rfloor$ gives growing multiplicity and growing disjoint payments on both sides. Any subset of the selected candidates entering either comparison must pay its corresponding full sum of (3), even after all recorded contacts on that side have already been deleted. This separates the repeated obstruction from the additional payments. The argument does not put the candidates into $T$ itself or prove that a maximum must use them. Nor does it eliminate the high entropy alternative.

[Finite checks](weighted_patterns.py) verify the moment calculation and the two sampling stages on actual conflicts. The asymptotic claims are paper results conditional on the stated independence input.
