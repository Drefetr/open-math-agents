# Paying once for a cluster of near-maximum selections

[Splitting neighbourhoods](SplitNeighbourhoods.md) can encounter exponentially many records. They have to remain expensive even after grouping selections that make nearly the same demands on a link. We can **choose a further deletion after seeing the whole assignment**. Only clusters that survive the assignment need payment, and a payment can cover several rows at once.

## 1. Exact adaptive recovery

Let $G$ be four-clique-free at safe cap $C$. Delete any $k$ vertices, possibly inside one prescribed maximum. Write $H$ for the induced remainder. Recompute bare edges and triangles in $H$. Use any triangle-free template $Q$ of order $m>k$ with independence number at most $b$ and a proper colouring with $p$ colours. Give colour $i$ a row $J_i\subseteq N_H(x_i)$ at any centre $x_i$. The rows of adjacent colours must be disjoint. Attach every site to its row. As in SplitNeighbourhoods, this gives a four-clique-free graph $F$, keeps every old bare edge bare, and all template edges are bare.

For each intrinsically safe $S$ of $H$ put $j=C-|S|$. Let $Q_S$ consist of the sites whose rows contain neither a row isolate belonging to $S$ nor both ends of a row edge in $S$. Use the induced template on these sites. Every excess of size $C+1$ in $F$ is exactly
$$
 S\cup I,\qquad 0\le j<b,\qquad I\subseteq V(Q_S)
               \text{ independent},\quad |I|=j+1.                    \tag{1}
$$
Indeed a crossing triangle has just one site and the test accounts for all crossing bare edges.

Take any $D\subseteq V(F)$. An excess (1) disjoint from $D$ survives intrinsically in $F-D$ **exactly** when each of its internal edges has a common neighbour outside $D$ in $F$. This includes old edges with new tips. Thus at order $L(C)$ every $|D|<m-k$ leaves at least one such supported excess. In particular every ordinary transversal of the sets (1) has size at least $m-k$. The latter necessary condition drops the support test and suffices for the recovery below. No intrinsic safe set can appear for the first time by induced deletion.

## 2. Random ownership with joint payment

Use $p$ centres, with repetitions allowed. Independently assign each vertex to a uniform incident index, ignoring vertices in no neighbourhood. Write $r_v$ for its number of incident indices. This gives disjoint rows. Call the old selections of deficit below $b$ the traces.

Take **any** family of clusters covering the traces. For each cluster $A$ choose an old transversal $D_A$ of its traces, of cost $c_A=|D_A|$. For each index $i$ choose disjoint blockers at $x_i$ in a representative $S_A\in A$. These are bare neighbour singletons or pairs forming triangles at $x_i$. Write $\mathcal M_{Ai}$ for the list and $h_{Ai}$ for the maximum number of its members missing at least one vertex in a trace of $A$. Empty lists are permitted. Define
$$
 u_{Ai}=\Pr\left(\sum_{B\in\mathcal M_{Ai}} Z_B\le h_{Ai}\right),
 \qquad Z_B\ \text{independent Bernoulli with mean}\,
                   \prod_{v\in B}1/r_v .
$$
If more than $h_{Ai}$ blockers are assigned in full to $i$, every trace of $A$ is blocked there. Hence the probability that **any** trace of $A$ occurs in (1) is at most $u_A=\min(1,\sum_i u_{Ai})$. There is no independence assumption across rows or clusters.

One may first pay any common old deletion $D_0$ and cover only traces disjoint from it. At maximum order one necessarily has
$$
 \boxed{\quad m-k\le |D_0|+
  \sum_{v\notin D_0}\min\left(1,\sum_{A:v\in D_A}u_A\right)
  \le |D_0|+\sum_A c_A u_A .\quad}                                   \tag{2}
$$
After the assignment take $D_0$ and the union of payments for clusters containing an actual excess trace. This meets every set (1). Take expectations vertex by vertex. A strict violation therefore gives an order gain in the original problem. The assignment, template and deletion all belong to a single output.

## 3. Separated traces at one centre

Fix $x$ of individual deficit $d=\min_{S\ni x}(C-|S|)\ge b$ in $H$. Repeat it at all indices. Every trace omits $x$. For a trace $S$ put $L_S=S\cap N_H(x)$. Removing a transversal of its blockers permits insertion of $x$, hence their transversal number is at least $d-b+2$. There are at least $s=\lceil(d-b+2)/2\rceil$ disjoint blockers by maximal matching. Use $s=d-b+2$ if all incident edges are bare. Put $z=2$ in general and $z=1$ in the bare case.

After any common payment $|D_0|<m-k$, let $P$ be the maximum number of remaining traces with pairwise link symmetric differences greater than $h$ in cardinality, for an integer $0\le h<s$. Then
$$
            (m-k-|D_0|)\le P(h+1)p\Pr(\mathrm{Bin}(s,p^{-z})\le h).    \tag{3}
$$
Indeed a maximal separated family covers the remaining traces by radius-$h$ balls. Pay for each ball with any $h+1$ points of its representative link trace. No trace there can omit all these points. At most $h$ disjoint blockers of the representative are damaged. The number assigned to a fixed row dominates the displayed binomial. Now apply (2). This proof needs only the one-sided differences $|L_{S_A}-L_S|\le h$ for coverage.

**Linear regime.** Suppose $d\ge\epsilon k$ for fixed $\epsilon>0$ and $k$ sufficiently large. For every fixed $A>0$ and **every** set of at most $Ak$ additional old vertices to avoid, there are $\exp(\Omega_{\epsilon,A}(k))$ intrinsically safe selections in $H$ of deficit below $\lfloor d/2\rfloor$, avoiding the set, with pairwise differences on the single link of size $\Omega_{\epsilon,A}(k)$. Take $b=\lfloor d/2\rfloor$, $m=\lceil(A+2)k\rceil$. A fixed triangle-free graph of independence number $t$ and order $M(t)$ with $M(t)/t$ sufficiently large exists by [Ramsey growth](https://arxiv.org/abs/1302.6279). Blow up each vertex by $\lfloor b/t\rfloor$ independent copies and restrict to $m$ vertices. Thus $p$ is bounded in terms of $\epsilon,A$. Take $h=\lfloor s/(2p^z)\rfloor$. The binomial lower tail in (3) is at most $\exp(-s/(8p^z))$ by Chernoff. This proves the assertion.

**Intrinsic strengthening.** When the prescribed deletion $D_0$ avoids $x$, we can demand intrinsic safety in $H-D_0$ itself. Apply the proof there from the start with initial cost $k+|D_0|$, no further common payment, the same template size $m$ and the same $b$. The deficit at $x$ cannot decrease and link distances between remaining sets are unchanged. Thus one may prescribe any part of an original maximum of the indicated size avoiding $x$, even when other points of that maximum were used for the first deletion. When $D_0$ contains $x$ the earlier conclusion asserts only avoidance and safety in $H$.

## 4. An adaptive gain with no successful partition

Take $b\ge2$, $H$ a star with $2b-1$ leaves and centre $x$, $C=2b-1$, $k=2b-2$. For instance $G=K_{2b-1,2b-1}$ gives this remainder by deleting $k$ vertices in one maximum. Use $Q=K_{b,b}$ with one row per shore at $x$. No disjoint pair of rows succeeds without further deletion. Each needs $b$ leaves to stop the $b$ sites on that shore from exceeding the cap together with all leaves outside its row.

Partition into rows of sizes $b,b-1$. Every excess must take all $b$ sites on the short side and all $b$ leaves outside its row. The centre cannot participate in an excess since $1+b\le C$. Delete any one leaf of the long row. The resulting order exceeds $|G|$ by one at cap $C$. For a uniform balanced partition, no preassigned **single leaf** works for every outcome. A preassigned site on the short side would work if the short side were fixed, so one may randomize that side as well. This example separates the two tests on the displayed template only. It is below Ramsey order.

[Checks](trace_payments.py) compare supported excesses with recomputed conflicts, test the adaptive gain and check the cluster probabilities. Neither a linear individual deficit nor an upper bound excluding these separated families has been established in a first failure.
