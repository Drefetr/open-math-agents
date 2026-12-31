# One residual graph for all large regions

The [shared-history argument](SharedHistory.md) can use arbitrary sets of size at most $C$, even when they contain triangles. Charge just the edges having few common neighbours **inside** the set. Selected classes may then contain edges, but their maximum degree stays small under every later reuse.

This gives a single subgraph with a local sparsity property and a simultaneous lower bound on the conflicts in every large region. It handles original bare edges and marked edges in the same sampling argument. All statements about bare edges refer to the host graph. The subgraph is a counting device, with no claim that its intrinsic safe rank is preserved.

## 1. Result

Let $G$ be four-clique-free of safe rank $C$ and order $n\ge M(C)$, where safety excludes original bare edges and triangles. Fix $0<\eta,\alpha<1$, put $g=\log C/\log\log C$ and $b=C^{1-\alpha}$. For $xy\in E(G)$ write $d_S(xy)=|N_G(x)\cap N_G(y)\cap S|$. For all sufficiently large $C$ there are constants $K,\beta>0$ depending only on $\eta,\alpha$ and a spanning $R\subseteq G$ with these properties.

* For **every** $S$ of size at most $C$,
$$
 |\{xy\in E(R[S]):d_S(xy)\le b\}|\le K |S|C/g. \tag{1}
$$
In particular this bounds all edges on any triangle-free induced set of that size, including every original maximum and every neighbourhood.
* Every edge in $R$ has $d_{V(G)}(xy)\le KC/g$.
* In **every** $W$ of order at least $\eta n$, even after any further deletion of at most $\beta nC$ edges of $R[W]$, one of the following holds. At least $\beta nC$ original bare edges remain, or there is a subgraph with at least $\beta nC$ edges in which every edge belongs to at least $b$ triangles **in that same subgraph**.

In particular the same $R$ supplies $\Omega(nC)$ edge-disjoint original forbidden cliques in every such $W$. Indeed take any maximal edge-disjoint packing of original bare edges and triangles in $R[W]$. Its used edges meet every such clique. Deleting at most $\beta nC$ edges cannot achieve this, so the packing has more than $\beta nC/3$ members. The packing can depend on $W$. Within any $S$ as in (1), at most $K|S|C/g$ packing members use a side of internal codegree at most $b$ there.

The constants are uniform over the sets and deletions. Thus in the second case one gets simultaneous lower and upper bounds on common neighbours, the lower bound from the surviving graph and the upper bound even in the original host. In the first case the bare edges themselves obey (1) on every small set since their internal codegree is always zero.

## 2. Sampling sets containing triangles

On a vertex set $X$ of order $N$ take any indexed sets $S_i$ of size at most $C$, with at most $k\ge1$ memberships per point. They may extend outside $X$. In each $V_i=X\cap S_i$ designate any edges with $d_{S_i}(xy)\le b$, and let $P$ be the union of these edge lists. Take arbitrary additional edges $F$ on $X$ from $G$, with $P\cup F$ containing every original bare edge on $X$. Let $U$ count original triangles in $X$ missing $P\cup F$ on all sides.

Use the [conditional steps](SharedHistory.md#3-one-step-and-its-cost) with all $V_i$ active, $D=k$, integer $s\ge1$,
$$
 q=1-1/(2k),\quad L=s+1+\lceil4k\log C\rceil,\quad M=e(2kL)^k\le C.
$$
Start with unit weights. In each step first remove classes from earlier selections whenever one contains more than $1/(2k)$ of the remaining positive mass. Denote the mass after these removals by $Z$. In the second stage use only the designated edges of that index. While a vertex of $V_i$ sees more than $Z/s$ remaining weight along designated edges, remove its remaining designated neighbours as one class. Keep the remainder with probability $q$, otherwise just a uniformly chosen class (nothing if none). Append a selected class to the history. Zero unkept weights in $V_i$ and divide kept weights by their retention probabilities.

There are at most $L$ classes per step by the same geometric decrease and second-stage mass bound. Each weight is at most $M$, since there are at most $k$ updates and the ordinary multipliers cost at most $e$ together. **Every listed class induces maximum degree at most $b$ in $G$.** For a new class at pivot $v$, each member $x$ was joined to $v$ by a designated edge. Its neighbours in the class are common neighbours of $v,x$ inside $S_i$. A reused class inherits the bound by restriction.

Call a pair fresh until jointly selected in a listed class. For every fixed ordered pair, including the diagonal, the expected product times the freshness indicator stays at most $q^{-k}\le e$. A joint update can contribute to freshness only on the ordinary outcome, and one-end updates preserve the mean. After the first removals each remaining point shares prior classes with at most half the remaining weight. Thus $Z^2$ is at most twice the fresh ordered product sum on $V_i$, giving $\mathbb E Z^2\le2e|V_i|^2$.

Charge a designated edge at its last designation. The fresh part of its product can survive that step only in the remainder. Summed over assigned edges its expected cost immediately afterwards is at most $\mathbb E Z^2/(qs)$ by the degree threshold. Later joint steps cost at most another factor $e$ for the fresh part. Consequently the terminal expected fresh cost of $P$ is at most $4e^2 CNk/s$, using $\sum_i |V_i|\le Nk$.

There are two separate error terms. Each edge of $F$ costs at most $e$ in expected fresh product. On **every outcome**, all nonfresh edges together number at most $bNk/2$, since the total size of the listed classes is at most $Nk$. Each costs at most $M^2$. No independence assumption on selected classes is needed.

Select vertices independently given the terminal weights with probabilities $\rho w_x$, $0<\rho\le1/M$. Keep selected edges in $P\cup F$ and a side of each surviving uncovered triangle. Every independent set in this graph is originally safe. Applying the [independence input, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) with outcomes weighted by selected order, as in [SharedHistory](SharedHistory.md#4-sampling-and-ramsey-order), yields
$$
 \rho N f\left(\frac{2\rho}{N}
 \left(4e^2 CNk/s+e|F|+M^2 bNk/2+\rho M^3 U\right)\right)\le C,
 \qquad f(v)=c\log(v+2)/(v+1). \tag{2}
$$

## 3. A common price for additional edges

Take $k=\lfloor\alpha g/64\rfloor$, $s=\lceil\log C\rceil$, $\rho=C^{-1+\alpha/4}$. Then $\log(2kL)\le 3\log\log C+O(1)$ and $M\le C^{\alpha/12}$ eventually. Suppose $N\ge\eta n/2$ and $U\le NCb$. In (2) all terms inside parentheses except $e|F|$ are $o(NC)$. In particular the nonfresh term divided by $NC$ is at most $kC^{-5\alpha/6}/2$, and the triangle term divided by $NC$ is at most $C^{-\alpha/2}$.

For the argument $v$ of $f$, first $1+v\ge c\rho N\log(2)/C=\Omega(C^{\alpha/4}/\log C)$ by [Ramsey growth](https://arxiv.org/abs/1302.6279). Substitution gives $1+v=\Omega(\rho C)$. Therefore some fixed $\lambda=\lambda(\eta,\alpha)>0$ satisfies
$$
                              |F|\ge\lambda nC. \tag{3}
$$

## 4. Constructing the one graph

Starting from $G$, while a set $S$ of size at most $C$ violates (1) with constant $K_0$, record $S$ and remove just its currently counted edges. Keep $d_S$ frozen in $G$. Every neighbourhood is originally safe, hence $\Delta(G)\le C$. Since the removed lists are disjoint, the sum of recorded sizes is at most $ng/(2K_0)$. Choose $K_0$ sufficiently large that at most $\eta n/2$ vertices have more than $k$ recorded memberships. This follows by dividing by $k+1>\alpha g/64$. Let $R_0$ denote the remaining graph.

By (1) on each original neighbourhood, which is triangle-free,
$$
 \sum_{xy\in E(R_0)}d_{V(G)}(xy)=\sum_v e(R_0[N_G(v)])
                      \le K_0 n C^2/g.
$$
Take $K\ge K_0$ so large that $K_0/K\le\lambda/4$. Delete from $R_0$ all edges with original codegree above $KC/g$ to obtain $R$. This costs at most $\lambda nC/4$ edges. Property (1) persists.

Fix any $W$ and further deletions as in Section 1, with $\beta=\lambda/8$. Restrict to $X$ consisting of vertices in $W$ with at most $k$ recorded memberships. Use the recorded edge lists on $X$ for $P$. Put into $F$ the high-codegree deletions and the further deletions on $X$, then all remaining original bare edges on $X$. If the bare alternative fails this costs at most $(\lambda/4+2\beta)nC$.

On the remaining edges of $X$ repeatedly peel any edge in fewer than $b$ current triangles. If the final subgraph has fewer than $\beta nC$ edges, add its edges to $F$. Every triangle avoiding $P\cup F$ was destroyed by peeling. Charging it to its first peeled edge gives $U\le NCb/2$. But now $|F|\le(\lambda/4+3\beta)nC<\lambda nC$, contradicting (3). This proves the simultaneous assertion.

The result does not bound all edges of $R[S]$ when many have large internal codegree in the original $G[S]$. Nor does the existence of $R$ imply descent. [Checks](residual_graph.py) exercise the sampling identities with nonindependent classes, the two error terms and frozen-codegree deletion. The finite controls test the local steps without the asymptotic weight cutoff. This is a paper proof.
