# Adaptive sampling of competing deletion requests

**Main result.** In a four-clique-free graph of safe rank at most $C$ and order $n\ge M(C)=R(3,C+1)-1$, take any originally safe set $S$ of size at least $(1-\xi)C$. For every fixed $\eta>0$ there are $\xi,\lambda>0$ such that, for sufficiently large $C$, all but at most $\eta n$ outsiders $x$ satisfy
$$
 \boxed{\quad |N_{\rm bare}(x)\cap S|\ge\lambda\log C
 \quad\text{or}\quad
 \nu(G[N(x)\cap S])\ge\lambda\sqrt{\log C}.\quad} \tag{1}
$$
Here $\nu$ is matching number. All triangle pairs in the second alternative belong to this same set $S$. The exceptional set may depend on $S$. Section 4 gives a simultaneous minimum-degree restriction on the competing users at those contacts. Section 5 transfers the improvement to actual erasure records.

The new ingredient is to adapt the deletion probability to the weight of the requests still alive. Independent sampling in [BundleSampling](BundleSampling.md) charged an exponential factor for repeated agreement. Here each step pays for the increase in the expected number of surviving edges directly.

## 1. Finite inequality

Safety forbids original bare edges and triangles. Let $|S|=C-a$. Take $N>0$ outsiders $X$, indexed nonempty deletion sets $A_j\subseteq S$ of total size $W$, and a pattern $P_x$ of at most $b$ indices for each outsider. Assume that $(S-D_x)\cup\{x\}$ is safe, where $D_x=\bigcup_{j\in P_x}A_j$. Sets may overlap and may have repeated copies.

Choose a graph $H\subseteq G[X]$. Call a pair of outsiders mandatory if it is an original bare edge or forms a triangle with a point of $S-(D_x\cup D_y)$. Let $R$ count mandatory edges outside $H$ and $U$ count triangles of $G[X]$ with no edge in $H$. For each index choose active users $V_j\subseteq\{x:j\in P_x\}$ containing both ends of every $H$-edge between its users. Put
$$
 s_j=\sqrt{|A_j|},\qquad L=\sum_j s_j |V_j|.
$$
One may replace any $s_j$ by a larger number. For $r>1$, $B>0$ and $0<\rho\le r^{-b}$,
$$
 \boxed{\quad
 \rho N f\left(\frac{\rho}{N}
  (2e(H)+BL+2r^{2b}R+2\rho r^{3b}U)\right)
 \le a+W/r+L/B .\quad} \tag{2}
$$
Here $f(d)=c\log(d+2)/(d+1)$ is the decreasing convex average-degree bound from [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5). We use their preprint as an input: an induced or non-induced four-clique-free graph of order $m$ and average degree $d$ has independence number at least $mf(d)$.

## 2. Proof by conditional first and second moments

Start with weights $w_x=1$. Process the indices once in any fixed order. At index $j$, using the current weights, set
$$
 Z_j=\sum_{x\in V_j} w_x,\qquad
 p_j=\max\{1/r,\min\{1,Z_j/(Bs_j)\}\}.
$$
With conditional probability $p_j$ delete $A_j$ and divide the weights of **all** users by $p_j$. Otherwise set all their weights to zero. Other weights stay unchanged. Every weight has conditional expectation equal to its old value, hence mean one throughout. No terminal weight exceeds $r^b$. Positive terminal weight certifies that all requested sets were deleted.

The expected total deletion bill, counting even repetitions, is at most $W/r+L/B$, since $|A_j|p_j\le |A_j|/r+s_j Z_j/B$ and $\mathbb E Z_j=|V_j|$.

Track the ordered edge sum $2\sum_{xy\in E(H)}w_xw_y$, with each undirected edge in the sum once. An edge with just one user at this step has unchanged conditional mean. For edges with both ends using $j$ the conditional multiplier is $1/p_j$. Both endpoints are active, so the conditional increase of the ordered sum is bounded by
$$
                    (1/p_j-1)Z_j^2\le Bs_j Z_j.
$$
For $p_j=1$ the increase vanishes, and otherwise $p_j\ge Z_j/(Bs_j)$. Summing expectations bounds the final expected ordered edge weight by $2e(H)+BL$. This calculation does not require independence between weights.

Conditionally on the final weights, select outsiders independently with probabilities $\rho w_x$. On the selection retain all edges of $H$ and all residual mandatory edges, and one arbitrary edge per surviving triangle with no $H$-edge. The expected order is $\rho N$. Twice the expected edge count is at most
$$
 \rho^2(2e(H)+BL)+2(\rho r^b)^2 R+2(\rho r^b)^3 U.
$$
Any independent subset can join the undeleted base. Single entries were certified, two-entrant conflicts have mandatory pairs, and three-entrant triangles have a retained edge. Thus its size is at most $a$ plus the deletion bill. Apply the independence estimate and average by Jensen weighted by outcome probability times selected order, ignoring empty selections. Bounding the weighted average degree by the preceding edge estimate divided by $\rho N$ proves (2).

## 3. A square-root price at Ramsey order

Fix $A,\eta>0$ and $0<\delta<1$. Assume $W\le AC$, $N\ge\eta n$, $R\le NC^{1-\delta}$ and $U\le NC^{2-\delta}$. There are constants $\xi,\lambda_0,\lambda_1>0$ such that
$$
 a\le\xi C,\quad b\le\lambda_0\log C
 \quad\Longrightarrow\quad L\ge\lambda_1 N\sqrt{\log C}. \tag{3}
$$
For fixed $A,\delta$ one can take $\xi=c_1\eta$ with $c_1>0$ independent of $\eta\le1$.

Indeed every neighbourhood is safe, so $\Delta(G)\le C$. We have $n=\Theta(C^2/\log C)$ by the [triangle-free Ramsey lower bound](https://arxiv.org/abs/1302.6279) and $nf(C)\le C$. Choose $\rho=C^{-1+\delta/2}$ and $r$ a sufficiently large constant. Take $\lambda_0$ so small that $r^b\le C^{\delta/8}$. In (2) put $B=CN/L$ for positive $L$, or any positive $B$ if $L=0$. Then $2e(H)+BL\le2NC$, and the two residual terms inside the parentheses are $o(NC)$. The left side is at least
$$
             \rho N f(3\rho C)\ge c_2\delta N\log C/C\ge c_3\delta\eta C
$$
for absolute positive constants. The right side is at most $a+AC/r+L^2/(CN)$. Choose $r$ and $\xi$ to spend at most half the lower bound on the first two terms. This proves (3).

For (1), take the exceptional candidates failing both bounds and use singleton indices. Each requests all its bare neighbours in $S$ and both ends of a maximal matching of triangle blockers in $S$. These deletions suffice. Take $H=G[X]$. A bare contact cannot be shared with an adjacent user, so only triangle requests need be active. For small enough $\lambda$, the two limits in (1) would give $b\le\lambda_0\log C$ and $L<\lambda_1N\sqrt{\log C}$, contradicting (3) if there are at least $\eta n$ such candidates.

For general deletion sets, (3) prices the sum of square roots of sizes at active incidences. In particular for sets of size at most $w$ the mean number of active requests is $\Omega(\sqrt{\log C/w})$. This is a mean over the specified family, with no restriction on overlaps.

## 4. Simultaneous competition at the requested points

There is a stronger conclusion for singleton patterns. Fix any such patterns of length at most $\lambda_0\log C$, using only neighbours in $S$. Start $H$ with all mandatory edges and all outsider edges having at least $C^{1-\delta}$ common neighbours in $X$. Thus every outside triangle with no retained edge can be charged to an edge on fewer than $C^{1-\delta}$ such triangles. There are at most $NC/2$ outsider edges.

For each point $t$ let $X_t$ be its users. While some $x\in X_t$ has positive degree less than $C^{1-\delta}$ in $H[X_t]$, remove all those incident edges from $H$ globally. Continue until no such incidence remains. At most $Nb C^{1-\delta}$ edges are removed, since each charged incidence becomes isolated permanently. Losing one edge can uncover at most $C$ further triangles. Thus the final graph satisfies the residual hypotheses of (3) with $\delta/2$ in place of $\delta$ for large $C$, decreasing $\lambda_0$ as needed.

Now run $\lfloor C^{1-\delta}\rfloor$ rounds. In each round process every $t$ once in any order. Take **any** maximal matching of the current $H[X_t]$ and immediately delete its edges globally. Across all rounds this costs at most $Nb C^{1-\delta}/2$ further edges. Again the residual hypotheses with exponent $\delta/2$ hold. Write $H_*$ for the graph after the last round.

In each round, for all but $\eta n$ outsiders, at least $\lambda_2\sqrt{\log C}$ of their requests are matched, for a positive constant $\lambda_2$. To see this, fix a round and split each singleton index into two copies, used respectively by matched and unmatched users. Unmatched users are independent in $H_*[X_t]$ because no edge is added after the maximal matching. Restrict to outsiders with too few matched requests, keeping the flags for this round and the induced $H_*$ on this subset. If their number is at least $\eta n$, the preceding absolute residual counts still satisfy (3) for exponent $\delta/2$, since the logarithmic and constant factors are absorbed by the power saving. Use $A=2$ and activate only matched copies. This contradicts (3) for sufficiently small $\lambda_2$.

Each matched incidence at $x,t$ supplies an actual triangle $xyt$ with another requester $y$. Moreover $x$ has at least $C^{1-\delta}$ possible partners in the graph immediately after peeling, before any matching deletions. The pair $xy$ cannot be bare. It has either a second tip in $S-(D_x\cup D_y)$ or at least $C^{1-\delta}$ common neighbours in the original outsider family. The two tips in the first case are nonadjacent by four-clique exclusion. Within each round the triangles are edge-disjoint: base incidences are matched once and no outsider pair repeats. Even across rounds every outsider pair is used at most once, though base incidences may repeat. Counting exceptional occurrences, all but $2\eta n$ outsiders succeed in at least half the rounds and so obtain $\Omega(C^{1-\delta}\sqrt{\log C})$ **distinct partners**. The exceptional set may depend on the choices. The constants in this section are chosen for the residual exponent $\delta/2$ and budget $A=2$.

## 5. Consequences for the same erasure witnesses

* In [RobustTriangles, section 2](RobustTriangles.md#2-robustness-at-ramsey-order), replace the insertion threshold by $k=\Omega(\sqrt{\log C})$ using (1). Indeed fewer than $k$ deletions cannot hit $k$ disjoint singleton or pair blockers. The tolerance $\xi$ is still linear in the exceptional fraction as required for label selection. The same finite two-pass inequality therefore forces $\Omega(\sqrt{\log C})$ vertex-disjoint triangle contacts in all but the prescribed fraction of records, after every permitted common exclusion, for $q=o(C/\log C)$.
* In [PersistentOmissions, section 3](PersistentOmissions.md#3-a-simultaneous-rectangle-in-one-maximum), the same replacement shortens the list to $O(C/\sqrt{\log C})$. With $q=O(\sqrt C)$ the time-order argument now permits $\Omega(\sqrt{\log C})$ rows and $\sqrt C\exp(-O(\sqrt{\log C}))$ columns. The tips are distinct and present together in the indicated maximum.
* In [PatternSampling, section 3](PatternSampling.md#3-from-individual-contacts-to-simultaneous-multiplication), one may take $k=\Omega(\sqrt{\log C})$ at the cost of retaining $\Omega(C/\log C)$ independent labels. The greedy load bound becomes $D=O(kn/C)$ and the auxiliary degree is $O(kD)=O(C)$. Greedy independence in its union with the original graph now suffices. Every subset costs $k$ times its size in omissions on every prescribed maximum.

The [control with forced groups](BundleSampling.md#4-forcing-the-bundle-in-every-witness) is below Ramsey order. Its disjoint sets of size $k$ have $\log C=\Theta(k^4)$, so (3) even rules out constant-length patterns of those widths on a positive fraction at Ramsey order. The outstanding gap is whether the large competing groups in section 4 can coexist with the global extremal hypotheses. These estimates do not yield descent.

[Exact checks](adaptive_sampling.py) test conditional weights, both moment bills, terminal conflicts and residual projections. They do not certify the external preprint or asymptotic proof in Lean.
