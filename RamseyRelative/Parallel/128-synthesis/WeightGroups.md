# Sampling overlapping safe sets by current weight

At Ramsey order, sparse bare edges force high overlap in **every** cover of triangles by safe sets. This works without a prescribed maximum, edge essentiality or previous coverage by tips. It also strengthens [tip activation](TipActivation.md) for one-sided choices. The key step makes the expected edge count inside a safe set small even when earlier steps have concentrated almost all the sampled weight on a few vertices.

## 1. Two forms of the theorem

Let $G$ be four-clique-free of safe rank $C$ and order $n\ge M(C)$. A safe set avoids all original bare edges and triangles. Let $W$ contain $o(nC)$ original bare edges. Fix $0<\epsilon,\delta<1$ and set
$$
 k=\lfloor(1-\delta)\log_2\log C\rfloor.
$$
Use any finite indexed family of originally safe sets $S_i$. Each $x\in W$ nominates at most $k$ sets containing it. Consider either rule for covering a side $xy$.

* **Both ends.** Some set is nominated by both $x$ and $y$. There is no bound on family size or overlap.
* **Either end.** Some set containing both vertices is nominated by at least one of them. Here assume $\sum_i |S_i\cap W|\le n(\log C)^A$ for any fixed $A>0$.

In either rule, all but $o(n)$ vertices in $W$ belong to at least $C^{2-\epsilon}$ triangles in $W$ with **none of the three sides covered**. This holds for every simultaneous assignment. The exceptional set may depend on it. Quantitatively if $\eta n$ vertices fail for fixed $\eta>0$, those vertices induce $\Omega_{\eta,\epsilon,\delta,A}(nC)$ original bare edges.

In particular, any family of safe sets covering at least one edge of every triangle of $W$ satisfies
$$
 \sum_i |S_i\cap W|\ \ge\ (|W|-o(n))(1-\delta)\log_2\log C. \tag{1}
$$
Indeed restrict to vertices in at most $k$ sets and nominate all memberships there. Every triangle on that restriction is covered under the first rule. For $|W|=\Omega(n)$ this forces at least $(1-o(1))|W|\log_2\log C/C$ sets, since $\delta$ is arbitrary and each set has size at most $C$.

**Tip consequence.** Take any $T$ of size at most $C$, and use the open neighbourhoods of its points. Each is safe by four-clique-freeness and has size at most $C$. Thus the total incidence is at most $C^2=O(n\log C)$ by [Ramsey growth](https://arxiv.org/abs/1302.6279). In the second rule let each $x$ nominate the neighbourhoods of any $k$ or fewer of its neighbours in $T$. Almost every $x$ retains the triangle bound even with exclusions imposed at **all three** vertices. In particular one may choose a local minimizing list at every $x$ as in [TipActivation, Section 1](TipActivation.md#1-result-at-ramsey-order). No assumption that any triangle edge has a tip in $T$ is required. The same proof allows $|T|\le C(\log C)^a$ for fixed $a$.

## 2. One conditional step

Work on $X\subseteq W$ of order $N>0$. At index $i$ update just the vertices of $X$ nominating $S_i$, called its users. They induce a triangle-free graph and number at most $C$. Weights are zero or at least one. Zero is absorbing. Fix $s\ge1$.

Group positive users by $h=\lceil\log_2 w_x\rceil\ge0$. Choose one group with probability
$$
 p_h=1/((h+1)(h+2)).
$$
These probabilities sum to one. All empty groups can be represented by a single null outcome. Zero all users outside the chosen group. Inside it, using the **old** weights, peel off the whole current open neighbourhood of any vertex whose current neighbours have total weight greater than $p_h C/s$. Each removed class is independent. The number $m_h$ of classes is at most $s2^h/p_h$ since the starting weight $Z_h$ is at most $C2^h$.

With probability $1/2$ keep the remainder and otherwise keep one uniformly chosen removed class. When no class was removed the second option keeps nobody. Zero unkept users. Divide the weight of each kept user by its total conditional probability of being kept, including $p_h$. Nonusers are unchanged. Every vertex preserves its conditional mean. A positive output satisfies
$$
             w'_x\le 4s(h+2)^4 w_x^2, \tag{2}
$$
since the multiplier is at most $2s2^h/p_h^2$ and $2^h\le2w_x$.

Only the remainder of one group can contribute edges among users. Before rescaling its ordered edge weight (each edge counted twice with weight $w_xw_y$) is at most $Z_h p_h C/s$. It survives with probability $p_h/2$ and multiplier $2/p_h$ at both ends. Thus
$$
 \mathbb E\left[2\sum_{xy\text{ user edge}} w'_x w'_y\,\middle|\,w\right]
                 \le (2C/s)\sum_h Z_h . \tag{3}
$$
The absolute degree threshold and the probability of selecting the group cancel in (3). This avoids a term quadratic in the total current mass.

## 3. Starting the process

Write $A_x$ for the nominations and $P_x$ for all memberships of $x$. In the first rule start at weight one, with $M_0=1$.

For the second rule suppose $|P_x|\le D$ on $X$, with $D\ge1$. Mark indices independently with probability $p=1/(2D)$. Give $x$ positive weight exactly when the marked indices of $P_x$ are exactly $A_x$. Use the reciprocal event probability as its weight. This gives mean one and $M_0=2(2D)^k$ bounds every initial weight since $(1-p)^D\ge1/2$. On every original bare edge the two membership lists are disjoint, so its initial expected product is one. On every covered edge with two positive weights the nomination at one end forces the identical nomination at the other. This makes (3) available for either rule.

Process all indices once in any fixed order. Define
$$
 M_{\ell+1}=4s(\lceil\log_2 M_\ell\rceil+2)^4 M_\ell^2,\qquad M=M_k.
$$
By (2) no weight exceeds $M$, regardless of the total number of indices. A vertex is updated at most $k$ times.

## 4. The finite inequality

Let $F$ count original bare edges on $X$ and $U$ count triangles on $X$ with no covered side. For $0<\rho\le 1/M$,
$$
 \boxed{\quad \rho N f\left(\frac{2\rho}{N}
     (F+CNk/s+\rho M^3 U)\right)\le C,\qquad
 f(d)=c\frac{\log(d+2)}{d+1}.\quad} \tag{4}
$$
Use the [independence estimate, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) used in [TriangleCores](TriangleCores.md#1-sampling-a-partial-cover).

Each edge whose ends nominate a common index is charged at the **last** such index. After that index at most one endpoint is updated in any step, so its expected product is preserved. At an index, (3) bounds the expected cost of all edges assigned to it by $C/s$ times the number of users since each has mean one. Summing costs at most $CNk/s$. Any other covered edge in the second rule has zero product from the start. Bare edges never share a step and retain expected product one.

Given the terminal weights select vertices independently with probabilities $\rho w_x$. Keep original bare edges and covered edges on selected points and one arbitrary side per remaining selected triangle. Expected order is $\rho N$ and expected edge count is at most $\rho^2(F+CNk/s+\rho M^3U)$. An independent set of this subgraph is originally safe. Apply the decreasing convex independence bound with outcomes weighted by selected order to obtain (4).

## 5. Ramsey order

Take $X$ from the $\eta n$ or more vertices failing the conclusion. In the second rule discard at most half to ensure $D=O_\eta((\log C)^A)$ by the incidence budget. Restrict the original nominations, keeping their indices. Then $N=\Omega_\eta(n)$ and $U\le NC^{2-\epsilon}$. Set $s=\lceil\log C\rceil$.

We have $\log M=o(\log C)$. Indeed as long as $M_\ell\le C$,
$$
 \log M_{\ell+1}\le2\log M_\ell+O(\log\log C).
$$
The bound through any first crossing up to step $k$ is therefore $O(2^k(k+1)\log\log C)=o(\log C)$, excluding that crossing. This is where the factor $1-\delta$ is used.

Take $\rho=C^{-1+\epsilon/2}$, which is admissible for large $C$. The last two terms inside parentheses in (4) are $o(NC)$. For the argument $v$ of $f$, (4) first gives $1+v\ge c\rho N\log(2)/C=\Omega(C^{\epsilon/2}/\log C)$ by Ramsey growth. Hence $\log(v+2)=\Omega_\epsilon(\log C)$ and a second substitution gives $1+v=\Omega(\rho C)$. Since $\rho C$ diverges, $F=\Omega(NC)$. This proves both forms.

The proof allows an unrestricted number of overlaps in the first rule, but pays for each nomination at a vertex. At a prescribed maximum the typical membership bound is of order $\log C$, still above the guaranteed exclusion count. Dense original bare edges also remain possible. This is a paper proof. [Exact checks](weight_groups.py) test the conditional update, repeated charges and the two initializations.
