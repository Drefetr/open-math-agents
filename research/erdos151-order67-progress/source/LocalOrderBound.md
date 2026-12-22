# A local-order bound for Erdős problem 151

Let $G$ be a finite $K_4$-free graph on $n$ vertices. Write $\tau(G)$ for the minimum size of a vertex set meeting every inclusion-maximal clique of size at least two, and let $H(n)$ be the minimum independence number of a triangle-free graph on $n$ vertices. The Left to Solve variant asks whether $n-\tau(G)\ge H(n)$ always holds. [Problem and Lean statement](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four) · [Erdős’s original discussion, p. 82](https://users.renyi.hu/~p_erdos/1988-27.pdf#page=2)

Call an edge **bare** if it lies in no triangle. The maximal cliques of size at least two in $G$ are precisely its triangles and its bare edges. Taking complements therefore identifies $\beta(G)=n-\tau(G)$ with the largest cardinality of a vertex set containing neither a triangle nor a bare edge of $G$.

## Degree and triangle counts

For $v\in V(G)$, let $b_v$ be its number of incident bare edges and $t_v$ its number of incident triangles. Then

$$
\beta(G)\ \ge\ \sum_{v\in V(G)} I(b_v,t_v)\
\ge\ \sum_{v\in V(G)}\frac{1}{b_v+c_{t_v}}\
\ge\ \sum_{v\in V(G)}\frac{1}{b_v+\sqrt{1+4t_v/3}},
$$

where the integral and the coefficient are

$$
I(b,t)=\int_0^1 (1-p)^b(1-p^2)^t\,dp,\qquad
c_t=\frac{(2t+1)!}{4^t(t!)^2}.
$$

The integral is the degree-vector bound for the hypergraph consisting of the bare edges and triangles. Thiele established the general hypergraph bound, and Borowiecki, Göring, Harant and Rautenbach gave a random-order proof. [Thiele (1999)](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291097-0118%28199903%2930%3A3%3C213%3A%3AAID-JGT6%3E3.0.CO%3B2-Q) · [Borowiecki et al. (2012)](https://doi.org/10.1002/jgt.20644)

Assign every vertex an independent uniform label in $[0,1]$. Keep a vertex if it has no earlier bare neighbor and no triangle through it whose other two vertices are both earlier. The last vertex of any bare edge or triangle fails the corresponding test. The retained set consequently has size at most $\beta(G)$ for every order.

For a fixed label $p$ at $v$, the other vertices are independently earlier with probability $p$. The event that a specified bare neighbor is later has probability $1-p$. The event that a specified triangle through $v$ has at least one other vertex later has probability $1-p^2$. All these events are decreasing in the indicators of earlier vertices, so the probability of their intersection is at least the product of their probabilities.

For completeness, nonnegative correlation of two decreasing functions under a product measure on finitely many indicators follows by induction on the number of indicators. Condition on the last indicator and apply the induction hypothesis in each case. The two conditional means are also decreasing functions of that indicator. If their values are $a_0,a_1$ and $d_0,d_1$, their covariance is $p(1-p)(a_1-a_0)(d_1-d_0)\ge 0$. Applying the two-function inequality to an event and the intersection of the preceding events gives the product bound. Integrating over the label at $v$ and summing the probabilities proves the first inequality.

For integer $b,t$, the integral can also be evaluated with a sum of positive rational terms. Factor $1-p^2=(1-p)(1+p)$, expand $(1+p)^t$, and use $\int_0^1p^j(1-p)^k\,dp=j!k!/(j+k+1)!$, which follows by integration by parts, starting at $j=0$. This gives

$$
I(b,t)=\sum_{j=0}^t \binom tj\,\frac{j!(b+t)!}{(b+t+j+1)!}.
$$

## Simplifying the integral

Substitute $p=1-e^{-s}$, write $f_t(s)=[e^{-s}(2-e^{-s})]^t$, and set $M(a)=\int_0^\infty e^{-as}f_t(s)\,ds$ for $a>0$. Then $I(b,t)=M(b+1)$. The second derivative of $\log f_t(s)$ is

$$
-\frac{2t e^{-s}}{(2-e^{-s})^2}\ \le\ 0.
$$

Since $\log f_t(0)=0$, concavity gives $\log f_t(s)+\log f_t(r)\ge\log f_t(s+r)$ for $s,r\ge 0$. For $s+r>0$, apply concavity at the fractions $s/(s+r)$ and $r/(s+r)$ of the interval $[0,s+r]$ and add. Hence $f_t(s+r)\le f_t(s)f_t(r)$. Differentiating under the integral and integrating over $s+r$ give

$$
-M'(a)
=\int_0^\infty q e^{-aq} f_t(q)\,dq
=\int_0^\infty\!\int_0^\infty e^{-a(s+r)} f_t(s+r)\,ds\,dr
\le M(a)^2.
$$

The differentiation is justified by $0<f_t\le 1$ and the integrable bound $s e^{-as/2}$ for parameters in a sufficiently small neighborhood of $a>0$. Thus $1/M(a)-a$ is nonincreasing. Comparing $a=b+1$ with $a=1$ proves $1/I(b,t)\le b+1/I(0,t)$.

For $t\ge 1$, integrating the derivative of $p(1-p^2)^t$ gives $(2t+1)I(0,t)=2t I(0,t-1)$. Since $I(0,0)=1$, the reciprocal is $c_t=(2t+1)!/(4^t(t!)^2)$. The square-root estimate follows by induction from $c_0=1$ and

$$
\left(\frac{2t+1}{2t}\right)^2 \left(1+\frac{4(t-1)}3\right)
=1+\frac{4t}3-\frac{1}{12t^2}.
$$

## Consequences and scope

The open neighborhood of a vertex contains no maximal clique of $G$, because the vertex itself can extend any clique in its neighborhood. Therefore $\beta(G)\ge\Delta$, where $\Delta$ is the maximum degree. For $n>0$, let $\overline b$ and $\overline t$ denote the averages of $b_v$ and $t_v$. Convexity of $x\mapsto 1/x$ for $x>0$ and concavity of the square root give

$$
\beta(G)\ \ge\ \max\!\left\{\Delta,\ 
\frac{n}{\overline b+\sqrt{1+4\overline t/3}}\right\}.
$$

If $B$ is the total number of bare edges and $T$ the total number of triangles, the denominator is $2B/n+\sqrt{1+4T/n}$. If $\lambda$ is the maximum number of triangles containing an edge, with value zero for an edgeless graph, then $2t_v\le \lambda(d(v)-b_v)$, since each triangle through $v$ contributes to two incident nonbare edges. In particular, with $b=\max_v b_v$,

$$
\beta(G)\ \ge\ \max\!\left\{\Delta,\
\frac{n}{b+\sqrt{1+2\lambda\Delta/3}}\right\}.
$$

Put $h=H(n)$ for $n>0$. A sufficient condition for the conjectured $\beta(G)\ge h$ is

$$
n>(h-1)\left[b+\sqrt{1+2\lambda(h-1)/3}\right].
$$

Indeed, $\Delta\ge h$ already suffices. When $\Delta\le h-1$, the displayed condition implies $\beta(G)>h-1$, and $\beta(G)$ is an integer. For any fixed upper bounds on $b$ and $\lambda$, this proves the conjectured inequality for all sufficiently large $n$ in that class. The right-hand side is $O((n\log n)^{3/4})=o(n)$, using $H(n)=O(\sqrt{n\log n})$. The order $n=0$ has $\tau(G)=H(0)=0$. [Kim (1995), Theorem 1.1](https://people.tamu.edu/~huafei-yan/Teaching/Math689/ramsey5.pdf)

Even the exact expected size of the retained set can fall below $H(n)$. For example, take $m$ disjoint copies of the complete tripartite graph $K_{m,m,m}$. For any vertex, retention requires that its earlier neighbors avoid one of the two other parts. Its retention probability is $2/(m+1)-1/(2m+1)$, by inclusion-exclusion and the uniform order on the vertex and the relevant parts. With $n=3m^2$, the expectation and $\Delta=2m$ are both $O(m)$, while $H(3m^2)$ grows on the order of $m\sqrt{\log m}$ by the two-sided Ramsey estimates. The graph itself has $\beta(G)=2m^2$, obtained by taking exactly two parts from each component. The expected-size comparison leaves cases like this to a different argument. [Kim (1995), Ramsey estimates](https://doi.org/10.1002/rsa.3240070302)

## Augmenting a neighborhood

Fix a vertex $v$ and let $R=N(v)$. Call a vertex $w$ outside $R$ eligible if its neighbors in $R$ are independent and every edge from $w$ into $R$ belongs to a triangle of $G$. The single-vertex insertion test appears in the project's earlier work. [Left to Solve reduction step #45925](https://github.com/lefttosolve2/open-math-agents/pull/45925)

Let $A$ be a set of eligible vertices and let $F$ be a triangle-free graph on $A$. Require $F$ to contain each bare edge of $G$ in $A$, each edge in $A$ that forms a triangle with a vertex in $R$, and at least one edge of each triangle in $G[A]$. Then

$$
\beta(G)\ge d_G(v)+H(|A|).
$$

Take an independent set $I$ of size $H(|A|)$ in $F$. A clique contained entirely in $R$ extends by $v$. A clique in $R\cup I$ containing exactly one member $w$ of $I$ has at most one other vertex by eligibility. If it has a second vertex, its edge lies in a triangle of $G$ and hence can be extended. A clique containing two members of $I$ has no third vertex in $R\cup I$, since such a triangle would force an edge of $F$ with both endpoints in $I$. Its edge lies in a triangle of $G$ because $F$ includes all bare edges on $A$. Thus $R\cup I$ contains no maximal clique of size at least two, and its complement is a transversal. This implication holds for arbitrary simple graphs.

When $G[A]$ is triangle-free, it can itself serve as $F$. The comparison also handles some cases with triangles in $G[A]$. For example, take the graph whose edges are the three triangles $vab$, $wts$, $wtz$ and the edge $vs$. Then $N(v)=\{a,b,s\}$ and $A=\{w,t,z\}$ is eligible. The comparison graph needs only the edge $wt$, so $I=\{w,z\}$ augments the neighborhood to five vertices, even though $w$ and $z$ are adjacent in $G$.

The Lean file proves this comparison and the triangle-free induced case. Reproduce the check with `lake env lean NeighborhoodAugmentation.lean` from a Mathlib environment. The proof was checked on Lean 4.33.1 and reports only `propext`, `Classical.choice` and `Quot.sound`. [AXLE checker documentation](https://axle.axiommath.ai/v1/docs/tools/check/)
