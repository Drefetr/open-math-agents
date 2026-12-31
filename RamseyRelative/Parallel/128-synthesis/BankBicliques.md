# Many selections with the same exterior witnesses

Use the setting of [ProtectedPayment](ProtectedPayment.md). A safe set avoids original bare edges and triangles. Write $d_F=C-|F|$ and let $c_F(Y)$ count the minimum omissions from $F$ to admit $Y$. Throughout, $G$ is four-clique-free of safe rank $C$, at the least failing cap, of order $n>M(C)$. Fix $0<\epsilon<1/2$ and $H=\lfloor C^{1-\epsilon}\rfloor$. Suppose there are no disjoint safe $V,E$ and $Y\subseteq V$ with
$$
                   c_E(Y)> |Y|+d_V+d_E+H.                         \tag{1}
$$

## 1. The consequence

Take $r=\lfloor C^{1/4}\rfloor$ disjoint selections (called banks) by repeatedly taking an intrinsic maximum and deleting it. The first can be any maximum. Prescribe any region of size at least $\eta n$, for fixed $\eta>0$. For each fixed $0<\lambda<1$ and all sufficiently large $C$, put
$$
             k=\left\lfloor\sqrt{\frac{\lambda\log C}
                                            {8\log\log C}}\right\rfloor .
$$
There are **the same** $2k$ distinct banks for at least $C^{1-\lambda}$ disjoint configurations as follows.

* One point from each bank gives two lists $s_1,\ldots,s_k$ and $t_1,\ldots,t_k$. Together with a set $X$ of at least $C^{1-\lambda}$ exterior points in the region, they induce a complete tripartite graph with those three parts.
* For every $i,j$, the bank of $t_j$ contains two distinct further points adjacent to both $s_i,t_j$. These internal tips miss **all** of $X$. For a fixed $j$ different $i$ may reuse tips. All tips are included in the disjointness between configurations.
* For **each** $x\in X$, every listed bank point is in a triangle with $x$ and another point of its own bank. These last partners may depend on $x$ and are not reserved.

This is a simultaneous obstruction to the comparison (1). Neither outcome is itself an order gain. The proof uses the classical [Ramsey growth bounds](RankLoss.md), without a local independence conjecture.

## 2. Forcing two internal tips

Here is the finite step. Use disjoint banks $S,T,R$ and $D=d_S+d_T+d_R+H$. Apply the cleaning of [Section 3](ProtectedPayment.md#3-choosing-common-centres) on $S,T$, dropping at most $4D$ points per side. Each surviving owner has a common point of all its opposite blockers whenever it has any. A blocker is a bare singleton or a pair completing a triangle. A singleton precludes any other blocker under the common-point condition.

Fix an integer $L\ge 1$. In each direction separately, process each owner once. When possible reserve two different pair blockers with all three points of their union still below load $L$, increasing the load on those points by one. Record the common point as the target and the other two as tips. Delete from each side all points of load $L$, at most $3C/L$ per side. Call the remainders $S_0,T_0$, and set
$$
                D_0=d_{S_0}+d_{T_0}+d_R+H\le 9D+6C/L .
$$
If an owner now has two or more blockers it necessarily obtained a reservation. Its surviving blockers force the recorded target. Keep just these directed arcs in a graph $P$. Their outdegree per direction is at most one and each point is used at most $L$ times as target or tip for this ordered bank pair. The recorded tips remain actual witnesses in the original bank even if trimmed. This procedure is fixed before testing exterior points.

Consider independent exterior $x_i$ with disjoint blockers $B_i$ on $S_0$ and disjoint price-preserving supports $K_i$ on $T_0$ of size at most $A$ (price measured on $T_0$). Suppose $P[B_i,K_i]$ is empty in both directions for every $i$. Then
$$
                         m<1024(2A+5)D_0.                           \tag{2}
$$
Indeed complete the nominations of all remaining owners. For an owner in $B_i$ with just one pair blocker choose an endpoint outside $K_i$. Both endpoints there would make a four-clique with the owner and $x_i$. The same reasoning applies in reverse. A bare singleton cannot nominate across this request since $x_i$ would tip it. The choices are simultaneous because the two lists are each disjoint. Complete the other choices arbitrarily. Now use the arrow argument and reservation rule of [ProtectedPayment, Sections 3–4](ProtectedPayment.md#3-choosing-common-centres) starting on $S_0,T_0$ with no preliminary omissions. Those steps require only the common-point property and the bound on insertion costs supplied by failure of (1). This proves (2). In particular the fixed graph tested here need not include **any** flexible nomination.

## 3. A dense directed graph for each of many candidates

Each bank is originally safe. Its deficit $d$ satisfies $M(d)<rC$ when positive, by comparing the remainder at $C-d$ and using disjoint union. Thus $d=O(\sqrt{rC\log C})$. Every neighbourhood is safe, so degrees are at most $C$. The exterior of all banks in the region has size $N=\Omega(C^2/\log C)$ since $rC=o(n)$.

For each unordered bank pair use a third distinct bank as $R$ and make the above choices with $L=\lceil(\log C)^8\rceil$. Use $A=\lceil K\log C\rceil$ with $K$ sufficiently large depending on $\eta$. For this pair discard candidates with more than $A$ contacts on either bank, costing at most $2C^2/A$. Those with no blocker on either specified trimmed side (missing at least one side) cost at most $(d_{S_0}+d_{T_0})(C+1)$, since independent points with no blocker can all join that side.

For each remaining candidate choose a blocker on $S_0$ and as support on $T_0$ take all points in its blockers there. If no arc joins these lists, greedily select candidates for (2). Each choice rules out at most $1+C+(A+2)C$ others including itself, by independence and disjointness. Hence this last exception costs $O(C(A+2)^2 D_0)=o(N)$ since $D_0=O(C/(\log C)^8)$. Uniformly, at least $3N/4$ candidates have a directed arc with both ends in their respective blockers for this pair.

By summation at least $N/2$ candidates succeed on at least half the bank pairs. For each such $x$, choose one point per bank uniformly and independently from the neighbours belonging to blockers on the original bank, padded to $A$ positions with nulls (use only nulls if more than $A$ neighbours). Each successful pair has probability at least $1/A^2$ of showing its arc. Fix a realization with at least $\delta r^2$ directed bank edges, $\delta=1/(8A^2)$. Only recorded arcs between the chosen points count. This choice is made once for each $x$.

## 4. Keeping the exterior witnesses together

A loopless directed graph on $r$ points with at least $\delta r^2$ arcs has at least
$$
                    r^{2k}(\delta/4)^{k^2}                          \tag{3}
$$
ordered lists of $2k$ distinct points with all arcs from the first half to the second, provided $r(\delta/2)^k\ge 2k$. To see this, count ordered distinct $k$-tuples of predecessors at each target. The falling factorial on nonnegative integers is discretely convex (zero below $k$), so the sum is at least $r(\delta r/2)^k$ by rounding the mean down. Over all $r^k$ source tuples, giving repeated tuples count zero, the mean common outdegree is therefore at least $r(\delta/2)^k$. Apply the same bound to ordered distinct targets. Loops are absent so the halves cannot intersect. This yields (3), and the size condition holds since $k\log(2/\delta)=o(\log C)$.

Average (3) over the candidates and then the ordered bank tuples. One tuple receives at least
$$
                   Q=(N/2)(\delta/4)^{k^2}
                         \ge C^{2-\lambda/4-o(1)}
$$
different candidates. For this tuple each candidate has a single assignment of actual points. There are at most $C L^{k-1}$ assignments. Choose $s_1$, then all targets are determined, and each other source has at most $L$ choices pointing to $t_1$. The tips were recorded in advance.

Group candidates by assignment. Discard groups of size below $C^{1-\lambda}$, losing at most $C^{2-\lambda} L^{k-1}=o(Q)$ points. Each remaining group has at most $C$ points by the degree bound. Its members are common neighbours of every displayed edge. Four-clique-freeness makes them independent, forces independence within each of the two lists, and excludes adjacency to any recorded tip. They lie outside all banks.

Finally each bank point belongs to at most $k^2 L^k$ assignments including tip uses. Specify an incident arc position, choose one of at most $L$ arcs using the point in that role, then its target determines at most $L$ possibilities for each remaining source. Each assignment uses at most $2k+2k^2$ points in the banks. Greedy packing therefore keeps at least
$$
              \frac{Q}{2C(2k+2k^2)k^2L^k}\ \ge\ C^{1-\lambda}
$$
assignments for large $C$. Their exterior groups were disjoint from the outset. This proves the assertion.

## 5. What is missing

The two tips explain a real cost of protecting a target. Inserting its owner while retaining that target forces both tips out if present. The tips can coincide for many owners within a configuration, but may also be private. The exterior group does not see them, so its size alone does not multiply that cost. In particular we have no proof that one can retain the targets cheaply while admitting the sources into a single near-maximum selection. Nor does a tripartite subgraph imply the conditional deficit price required of an [eligible pool](PoolOrder.md). That price must hold against every safe selection in the actual remainder.

[Checks](bank_bicliques.py) test the counting and the local geometry, including shared tips. They do not verify the asymptotic theorem in Lean.
