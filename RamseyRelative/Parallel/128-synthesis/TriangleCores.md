# Bare edges or large complete tripartite subgraphs

**Result.** Let $G$ be four-clique-free, of safe rank at most $C$, with $n\ge M(C)=R(3,C+1)-1$. Safety excludes original bare edges (edges on no triangle) and triangles. Fix $\epsilon>0$, an integer $s\ge1$ and $0<\delta<1$. Put $t=\lceil C^{1-\delta}\rceil$.

In every $W\subseteq V(G)$ of size at least $\epsilon n$, for sufficiently large $C$, at least one of the following holds.

* There are $\Omega(nC)$ original bare edges in $W$.
* There are $\Omega(nC)$ induced complete tripartite subgraphs with sides $s,s,t$ in $W$, with **edge-disjoint bases** between the small sides. Every edge is used in at most $t$ blocks. Alternatively one can require fully edge-disjoint blocks and obtain $\Omega(nC/t)$ of them.

The constants may depend on the fixed parameters. The theorem applies at maximum order without requiring separated labels or an initial supply of marked vertices. Section 4 adds a restriction on every individual block from minimum markedness. The alternatives need not be exclusive.

## 1. Sampling a partial cover

Write $N=|W|$. Choose any set $F$ of $f$ edges in $G[W]$ containing all original bare edges there. Let $T$ be the number of triangles of $G[W]$ avoiding $F$ on all three edges. For each integer $1\le m\le N$,
$$
 \boxed{ f+\frac{m}{N}T\ \ge\
       \frac{cN^2}{2C}\log\left(1+\frac{c m\log 2}{C}\right)
                   -\frac{N^2}{2m}. }                               \tag{1}
$$
Here $c>0$ is an absolute constant from the four-clique-free independence estimate of [Davies, Dhawan, Methuku, Nguyen and Seo, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5). We use their preprint as an input. It gives independence number at least $c m\log(d+2)/(d+1)$ at order $m$ and average degree $d$, by convexity of $\log(x+2)/(x+1)$.

Take a uniform $m$-subset. On it retain the edges of $F$ and one arbitrary edge of each surviving uncovered triangle. With $p=m/N$ the expected edge count is at most $p^2 f+p^3 T$. Fix an outcome at or below this mean. Its graph is a subgraph of $G$ and every independent set in it is originally safe. Thus $C\ge c m\log(d+2)/(d+1)$, giving first $d+1\ge c m\log 2/C$ and then $d+1\ge(c m/C)\log(1+c m\log 2/C)$. Combining with the edge bound proves (1). No common output graph or mark descent is assumed in this sampling argument.

## 2. Persistence after edge deletions

Fix $0<\eta<1$ and $L=\lceil C^{1-\eta}\rceil$. Every vertex has degree at most $C$ since its neighbourhood is safe. In $G[W]-F$ repeatedly discard an edge lying on fewer than $L$ remaining triangles. If all edges disappear, charging each triangle to its first discarded edge gives $T\le NCL/2$.

Use $m=\lfloor N C^{-1+\eta/2}\rfloor$. The [Ramsey growth bound](https://arxiv.org/abs/1302.6279) gives $N=\Omega_\epsilon(C^2/\log C)$. Thus $\log(1+c m\log 2/C)=\Omega_\eta(\log C)$, while $N^2/m=o(NC)$ and $(m/N)T=O(NC^{1-\eta/2})=o(NC)$ if the discard procedure empties the graph. Equation (1) forces $f=\Omega_{\epsilon,\eta}(nC)$ in that case.

Consequently after deleting **any** smaller bill containing the bare edges, a nonempty subgraph persists in which every edge has at least $L$ common neighbours inside the subgraph. All its triangles are original. This applies adaptively since the same bound holds for every $F$.

## 3. From many common neighbours to blocks

Take such a surviving subgraph $Q$, with maximum degree at most $C$. Fix any nonisolated vertex $x$. In $B=N_Q(x)$ every vertex has at least $L$ neighbours within $B$, so $|B|\ge L$ and there are at least $L^2$ ordered edges in $B$. For each such edge $ab$ count its common neighbours $z$ in $Q$. This gives at least $L^3$ ordered triples $(a,b,z)$.

Put $d_z=|B\cap N_Q(z)|$. Then $\sum_z d_z\le C^2$. Those $z$ with $d_z<L^3/(2C^2)$ contribute at most $\sum d_z^2$ over that range, hence at most $L^3/2$ triples. The remaining $z$ form a set of size at most $2C^4/L^3$. Pad the two copies of $B$ to size $C$ and the third set to size $R=\lceil2C^4/L^3\rceil$ with empty positions. The retained triple density is at least
$$
                  \rho=\frac{L^3}{2C^2 R}\ge \frac{1}{6}(L/C)^6
$$
for large $C$.

Independently sample $s$ positions with replacement on the $a$-side and $s$ on the $z$-side. The expected number of $b$ positions completing every sampled pair to a triple is at least $C\rho^{s^2}$. Indeed for fixed $b$ the relation between the two sides has some density $q_b$. The expected fraction of $z$ positions adjacent in this relation to all $s$ sampled $a$ positions is at least $q_b^s$ by convexity. Raising that random fraction to power $s$ and averaging gives at least $q_b^{s^2}$. Apply convexity again over $b$.

Repetitions within either tuple cost at most $C\binom s2(1/C+1/R)=O_s(1)$ in this expectation. A common position between the two tuples in the underlying graph would preclude even one completion, since triangles use distinct vertices. Choosing $\eta=\delta/(12s^2)$ leaves at least $6^{-s^2}C^{1-\delta/2}-O_s(1)$ completions on some distinct tuples. This exceeds $t$ for sufficiently large $C$. Thus the two small sides and $t$ completing vertices have all required edges. Each side is independent even in $G$, since an extra edge would form a four-clique with vertices on the other two sides.

Start $F$ with the original bare edges in $W$. Each time a block is found, add all $s^2$ base edges to $F$. Also add any edge reaching $t$ uses in the blocks so far. After $j$ blocks this costs at most
$$
                    j s^2+j(s^2+2st)/t
$$
additional edges. No future block can reuse a base edge already charged or exceed the load threshold. By section 2 the process continues to $\Omega(nC)$ blocks unless the initial bare bill was already $\Omega(nC)$. Charging all edges of every block instead gives the fully disjoint version.

## 4. An actual erasure restriction

Now minimize marks among graphs of the chosen order and cap. Take **any** induced block with sides $A,B,D$ of sizes $s,s,t$ and fix $a\in A$. For each $x\in D$ take any safe $(C+1)$-set $W_x$ in $G-ax$, which exists because otherwise the erasure would strictly reduce marks at the same order and cap. It contains $a,x$ and at least one common tip $z_x$. Every original conflict in $W_x$ is a triangle containing $ax$. Deleting either endpoint gives an original maximum.

Fix an integer $1\le h<t$. For any such simultaneous choices, at least one of the following holds.

1. For some $x$ the maximum $W_x-\{a\}$ supplies at least $h-s+1$ distinct points **outside the block and outside $N_G(a)$**, assigned to different missing members of $D$ by actual blockers.
2. There are at least $\lceil t/(2h-1)\rceil$ distinct $x$ with distinct tips $z_x$ outside the block. On these chosen vertices the edges between the chosen large-side vertices and the chosen tips form exactly a matching. Each tip sees at most $h$ points of $D$.

To prove this, first suppose $Y=D-W_x$ has size at least $h$. In $W_x-\{a\}$ every $y\in Y$ is blocked by a bare neighbour or a selected pair forming a triangle at $y$. Each blocker contains a point outside $N_G(a)$, since $y$ is itself in that safe neighbourhood. It avoids $x$ by independence of $D$. Project each blocker to any such point. For every subset of $Y$ the union of its projections has size at least the subset size, since removing the projections allows the subset to return together. Hall assigns distinct projected points. None lie in $B$ or $D$ and at most $s-1$ lie in $A$.

Otherwise each $W_x$ contains another member of $D$. Its chosen tip $z_x$ cannot see any such other member, since that would give a triangle through $a$ missing $x$. Hence $z_x$ is outside $B$, and also outside $A,D$ by independence of the sides. It sees at most $h$ members of $D$. Draw arcs from each $x$ to all other members of $D$ seen by $z_x$. Outdegree is at most $h-1$, so the underlying graph has average degree at most $2(h-1)$. The random-order independent-set bound gives the claimed subset. Two chosen tips cannot coincide because each sees its own vertex. The matching conclusion concerns the cross edges only.

With $h=\lceil\sqrt t\rceil$ and fixed $s$, both outcomes involve $\Omega(\sqrt t)$ distinct external points. The first uses a single maximum. The second uses the specified witnesses in the same graph, without requiring one maximum to contain all tips. Different blocks may reuse the same external points, so these bills cannot yet be summed.

[Checks](triangle_cores.py) exercise sampling costs, peeling and both local witness outcomes. They do not establish extremality of the controls or certify the asymptotic inputs. This paper proof leaves open the universal comparison.
