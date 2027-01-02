# Choosing the pivots after the near-maxima

We can put repeated records with disjoint blocker points **inside** near-maxima at nearly the scale of [BankReturns](BankReturns.md). The point is to keep many more candidate labels than can ever return together. During a failed attempt we can charge a different lost edge for each of a positive fraction of these labels. Only after all attempts do we impose independence.

## 1. Result

At a least failing safe cap $C$ let $G$ be four-clique-free of order $n>M(C)$, where $M(k)$ is the largest triangle-free order at independence at most $k$. Safety excludes bare edges (edges without a common neighbour) and triangles. Write $l=\log C$. In any prescribed region of at least $\delta n$ points, for fixed $\delta>0$, we can choose an independent opening $W$ and a fixed active subset $P\subseteq W$. Outside $W$ we obtain disjoint selections $T_i$, each intrinsically safe in $G-W$ and of size at least $C-j+1$. The following scales hold for large $C$, with each entry giving order of magnitude.

| Input | $j$ | opening size | active size | number of selections |
|---|---:|---:|---:|---:|
| Elementary pool selection | $C/l$ | $C/l$ | $C/l^6$ | $C/l^3$ |
| Independence estimate used in [LinearFrequencies](LinearFrequencies.md) | $C$ | $C$ | $C/l^2$ | $C/l$ |

Take $|W|=16j$. The second line is conditional on the Davies et al. input there. Both use the usual triangle-free [Ramsey growth bounds](RankLoss.md).

There is one incidence graph between $P$ and the selections, with minimum degree on either side at least a constant fraction of the size of the opposite side. For every incidence $(x,i)$ we specify

* an original bare neighbour of $x$ in $T_i$, or
* two points of $T_i$ forming an original triangle with $x$, together with a different tip of their edge outside $W$ and outside **all** retained selections.

All blocker points are distinct. The entire supports, including tips, are disjoint between different pivots. Within one pivot only its extra tips can repeat across rounds. Thus the second line gives $\Omega(C^2/l^3)$ simultaneous records. Every active pivot in that line participates in $\Omega(C/l)$ selections. We do not require all of $W$ to receive records. Unlike [ReservedTips](ReservedTips.md) this proof concerns individual pivots, without prescribed groups. It requires no sparsity in their links.

## 2. A finite calculation with extra labels

Write $B_j=n-M(C-j)$ for $1\le j\le C$. Use $\Delta(G)\le C$ since every neighbourhood is safe. Take a candidate set $A$ of size $a$ such that every subset of $A$ of size at least $a/4$ contains an independent $j$-set. Search outside **all** of $A$. For positive integers $R,K$ with $K\ge\max(C,16)$ suppose
$$
 a+RC+Ra/K+2nC/K < B_j,\qquad R/K\le 1/16.                   \tag{1}
$$
The search produces $R$ disjoint intrinsic selections in successively smaller induced graphs. In each, at least $a/4$ different candidates have a record of the stated type, with the extra tip allowed anywhere outside that selection except at the candidate itself. At this stage exterior points may be shared. Each physical point occurs in at most $3K$ records across the entire list, excluding label roles.

**Attempt.** Search in the current induced graph $H$ outside $A$. The budget below keeps its order above $M(C-j)$, giving an intrinsically safe $T$ of size $C-j+1$ by smaller-cap comparison. Fewer than $a/4$ candidates are individually insertible into $T$ in $G$. Otherwise $j$ independent ones could all return, since no forbidden clique uses two of them. Each remaining candidate has a bare singleton or an opposite edge in $T$ as blocker.

Keep cumulative counts of extra-tip use in successful rounds. A point at count at least $K$ is retired from extra-tip service and removed from search if present. Within an attempt allow each unretired tip up to $K$ additional uses. For each label take at most one record. Use any bare singleton or any opposite edge with an available tip different from its label, allowing tips in $A$. Greedily continue to $a/4$ labels or until stuck. A success commits the assignments and removes $T$ from search. There are at most $Ra/K$ retirements. The cumulative extra-tip count per point is below $2K$. As a blocker endpoint a point occurs only in one successful selection and sees at most $C$ different labels there.

**Stall.** Let $D$ be the tips used $K$ times in this attempt, so $|D|\le a/K$. Among blocked unassigned labels discard those retired or in $D$. At least $a/4$ remain for $K\ge 16$, since fewer than $a/4$ assignments were made and $Ra/K\le a/16$. For each remaining $x$ take one opposite edge in $T$. No bare singleton is possible. Every current search tip of this edge belongs to $D$, and there is at least one by intrinsic safety. Moreover **no second remaining label can tip that edge**. It would itself be an available extra tip for $x$. So the chosen edges are distinct even though their endpoints can overlap.

Cancel tentative assignments and delete only $D\cap V(H)$ from search. Each charged edge is now bare there and can never recur in a later intrinsic selection. This uses the smaller search graph even when tips in $A$ still support that edge in the original graph. There are at most $4|E(G)|/a\le 2nC/a$ stalls, costing at most $2nC/K$. This proves (1) pays for the entire run. In particular the calculation does not require future selections to avoid every lightly used tip.

## 3. Removing collisions without changing the selections

First keep rounds independently with probability $1/2$. Discard records of omitted rounds and any record whose extra tip lies in another retained selection. Since selections are disjoint, each record survives with probability at least $1/4$. Fix a choice with at least $Ra/16$ records. Every remaining tip avoids all retained selections.

Sample labels in $A$ independently with probability $p=1/(1000K)$. Keep a record only if its label is sampled, has no sampled neighbour, its extra tip is not sampled, and no record of a different sampled label shares an exterior point with it. Records at the same label cannot collide at endpoints across rounds, but **could reuse the same tip**. This is the only reuse allowed.

Conditional on sampling its label, each record forbids at most $C+1+9K$ other labels by the physical load bound. Thus with $Z$ the number of retained records and $L$ the sample size,
$$
 \mathbb E[Z-RL/64]\ge paR(0.98/16-1/64)>paR/32 .
$$
Fix such an outcome with $Z-RL/64>paR/32$. One may also require $L\le 4pa$ when $pa$ grows, by the binomial tail bound and $Z\le RL$ (or use $\mathbb E[L\,1_{L>4pa}]=pa\Pr(1+\mathrm{Bin}(a-1,p)>4pa)$). Use the slightly weaker threshold $paR/40$ below.

Repeatedly drop labels with degree below $R/400$ and rounds with degree below $pa/400$. This loses at most $4paR/400+paR/400$, leaving positive density on both sides. Use the surviving labels as $P$. Their closed neighbourhoods occupy at most $4pa(C+1)$ points. Exclude also all assigned extra tips, at most $4paR$ points. Together these cost less than $a/4$. The surviving labels are independent and no assigned tip is one of them. To extend $P$ to $W$ we use that every subset of $A$ of size at least $a/4$ contains **$16j$** independent vertices and $4pa\le16j$, verified below. Each retained selection stays intrinsically safe on restoring the search deletions outside $W$. This proves the stated simultaneous conclusion.

## 4. Paying for the candidates

We have $n=\Theta(C^2/l)$ and $B_j>M(j)$ by the [order bounds](BankReturns.md). Use $\rho=\gamma/l^2$ in the elementary line and $\rho=\gamma$ in the conditional line. Sample the prescribed region at rate $\rho$. With positive probability $a\ge\delta\rho n/2$, $a\le 2\rho n$, and maximum degree inside $A$ is at most $2\rho C$ by binomial concentration and a union bound. For fixed $\gamma>0$ the mean scale $\rho C$ dominates $\log n$.

Every quarter of $A$ therefore contains an independent set of size at least a constant times $n/C$ by greedy selection. With the [Davies et al. estimate stated here](LinearFrequencies.md#1-the-theorem) it has size at least a constant times $n l/C$ for constant $\rho$. The constants can be chosen independently of $\gamma$. Take $j$ a sufficiently small fixed multiple of the respective scale rounded down, so even $16j$ fits. Now choose $\gamma$ small enough that $a<B_j/4$. This works since $M(j)$ is respectively $\Omega(n/l^2)$ and $\Omega(n)$.

Take $R=\lfloor c M(j)/C\rfloor$ and $K=\lceil D nC/M(j)\rceil$ for small fixed $c$ and large fixed $D$. These give (1), $R/K=o(1)$ and $4pa=o(j)$. In the two lines $K$ has order $Cl^3$ and $Cl$, respectively. Substitution gives the table. With $W$ fixed, the overall rank deficit per selection is less than $|W|/16$, though it can exceed $|P|$.

## 5. The exact remaining collision and a second use of the construction

For each active pivot $x$ group its triangular records by extra tip $z$. Every class of size $h$ gives a matching of $h$ edges in $G[N(x)\cap N(z)]$ on points of different retained selections. The pair $xz$ is absent by four-clique-freeness. The tips and matching endpoints are private to this pivot. For full disjointness of the assigned records the exact maximum count is the number of bare records plus the number of these nonempty classes, independently at each pivot.

In particular fix an integer $h\ge2$. Either at least half the records are bare or in classes of size below $h$, yielding at least a $1/(2h)$ fraction fully disjoint, or more than half are in classes of size at least $h$. In the latter case there are $\Omega(|P|)$ distinct pivots with such a private partner. More strongly, their combined common-neighbour matchings have $\Omega(|P|R)$ edges with pairwise disjoint endpoints. Taking every partner rather than just one per pivot is important here.

### Testing all alternative tips together

One can strengthen the obstruction before accepting those repeated tips. Let $N$ be the number of retained records. Match the triangular records to **all** original supporting tips outside $W$, even inside other selections. If bare records plus matching size reach $N/2$, we obtain at least $N/8$ fully disjoint records. Indeed keep just bare and matched records, then repeat the random round thinning of §3. The chosen tip of a record is never in its own selection by safety. Surviving tips avoid all retained selections, so collisions with blocker endpoints disappear too. Low-degree pruning as in §3 still gives positive densities on both sides.

Otherwise take a minimum vertex cover in this bipartite graph. Write $D$ for its tip vertices and $L$ for the triangular records outside its record vertices. By matching-cover duality
$$
             |L|-|D|>N/2 .
$$
Every extra tip of every spine of $L$ outside $W$ lies in $D$. In particular over $N/2$ of these disjoint spines lose **all** support on deleting $W\cup D$. The original assigned tips in $D$ remain private between pivots. At least $|L|-|D|$ records are excess uses beyond the first use of those tips. Thus a positive fraction of all records lie in repeated classes, even after insisting on this common cover of all alternatives.

There is a recovery price for that same cover. In either line of the table $|D|\le N\le |P|R=o(M(j))$. Delete $W\cup D$ and allow any further deletion of size at most $\lfloor M(j)/2\rfloor$. Smaller-cap comparison still produces an intrinsic selection of size $C-j+1$, now omitting at least one endpoint of **every** spine in $L$. In particular there are $\Omega(R)$ pairwise disjoint such selections by successive deletion, since $M(j)/C=\Theta(R)$. Each is blocked at all but at most $j-1$ members of $W$ by the original cap. These new blockers cannot be the lost pairs. The count does not guarantee they block the same active pivots, since $|P|$ can be smaller than $j$. This is a remaining obstacle to iteration.

### Forcing the same active pivots to respond

One can pay at the smaller scale by accepting a loss in the disjoint count. Put $b=|P|$, $u=\lfloor b/16\rfloor$ and $m=\lfloor M(u)/4\rfloor$. Use the same bipartite matching with all tips outside $W$. If the matching plus bare count is at least $m$, round thinning gives at least $m/4$ fully disjoint records. Otherwise the tip side of a minimum cover costs less than $m$ and all but fewer than $m$ of the $N$ records lose every support outside $W$ upon deleting those tips. Since $|W|=o(M(u))$, the deletion of $W$ and this cover leaves room for a further $M(u)/2$ deletions at the price $B_u$.

Thus in this branch we get $\Omega(M(u)/C)$ disjoint fresh selections of size at least $C-u+1$. Each blocks all but at most $u-1$ of **the same active pivots**. In fact on each selection one can take at least $\lfloor b/4\rfloor$ different active pivots with disjoint blocker points. After $i$ choices remove their at most $2i$ points temporarily. At most $u-1+2i$ pivots can return against what remains, and only $i$ have already been used. This greedy choice needs no extra tips for the return count. The resulting blockers have surviving tips when triangular, but the tips can coincide. This trade gives a genuine response at active-pool scale, while leaving the compatibility of the new tips open.

The [checks](late_pivots.py) test the lost-edge and availability rules on actual graphs, round thinning, and the alternative-tip obstruction on an arbitrary-width control.
