# Triangles surviving local choices of tips

The [endpoint contact theorem](EndpointContacts.md) leaves open extensive coverage of exterior marked edges by a single maximum $T$. Here is a restriction on **how** that coverage works. It uses the safe cap again on a correlated sample of exterior vertices.

## 1. Result at Ramsey order

Let $G$ be $K_4$-free of safe rank $C$ and order $n\ge M(C)$. Safety excludes original bare edges and triangles. Let $|T|\le C$ and let $W$ be disjoint from $T$. Assume every edge in a triangle of $G[W]$ has a common neighbour in $T$. Write $P_x=N(x)\cap T$ and let $N(A)$ denote the union of the original open neighbourhoods of $A$.

Fix an integer $k\ge1$ and $0<\epsilon<1$. If $W$ has $o(nC)$ original bare edges, then for all but $o(n)$ vertices $x\in W$,
$$
 \boxed{\quad
 \min_{A\subseteq P_x,\ |A|\le k}
 e\big(G[(W\cap N(x))-N(A)]\big)\ \ge\ C^{2-\epsilon}.
 \quad} \tag{1}
$$
Each counted edge gives a triangle at $x$ whose other two vertices both avoid every tip in $A$. Choices at different vertices can be unrelated. In particular, taking any fixed number of the highest-degree tips of the link at $x$ still leaves this many triangles. There is no assertion that $k$ can grow arbitrarily with $C$.

More quantitatively, if at least $\eta n$ vertices violate (1) for fixed $\eta>0$, their induced graph contains $\Omega_{\eta,k,\epsilon}(nC)$ original bare edges. The proof also works if coverage is assumed just on triangles induced by these vertices.

**Application.** In the edge-essential setting of [EndpointContacts](EndpointContacts.md), fix one maximum $T$. If the maximum extra-pool parameter $Q$ there is $o(C\log\log C/\log^2 C)$, its weighted cover leaves only $o(n)$ exceptional vertices. Every exterior marked edge avoiding them has a witness tip in $T$. Thus in **any** region of positive density with $o(nC)$ original bare edges, (1) holds for almost every vertex even using only triangles avoiding $T$ and the exceptional vertices. This applies in particular at $Q=O(\sqrt C)$. One small witness list alone does not give this hypothesis.

## 2. Two active tips in a triangle

Work on $X\subseteq W$ of size $N$, with $|P_x|\le D$ and prescribed $A_x\subseteq P_x$ of size at most $k$. For distinct tips put
$$
 h(t,r)=|\{x\in X:t,r\in P_x\}|.
$$
Fix $0<L<H$. Suppose every pair within every $A_x$ has $h<L$ or $h\ge H$. Section 4 obtains this gap by restriction. Call these pairs light or heavy respectively. Define
$$
 B_x=(P_x-A_x)\ \cup\
 \{r\in T-P_x:\ h(t,r)\ge H\text{ for some }t\in A_x\}.
$$
Then $|B_x|\le b=D+kCD/H$ since $|N(t)|\le C$ and $\sum_{r\ne t}h(t,r)\le CD$.

Activate each tip independently with probability $p$. A vertex qualifies if all of $A_x$ are active and all of $B_x$ inactive. Inside a qualifying triangle, call a side active if its endpoints share an active tip. Every active tip seen by a qualifying vertex belongs to its prescribed set. No tip sees all three vertices by four-clique-freeness.

* With at most one active side there is a vertex $x$ incident with none. This triangle is counted by $R=\sum_{x\in X} e(G[(X\cap N(x))-N(A_x)])$.
* Otherwise two active sides $xy,xz$ have distinct tips $t,r$ in $A_x$. The vertex $y$ sees $t$ but cannot see $r$. If the pair were heavy then $r\in B_y$, a contradiction. Thus $h(t,r)<L$.

The second type has at most $ND^3CL$ candidate triangles, **before** random sampling. Indeed $yz$ has a tip $s\in T$. Fix $y$, then $t,s\in P_y$ in at most $D^2$ ways. Choose $z$ adjacent to $s$ in at most $C$ ways, then $r\in P_z$ in at most $D$ ways, then $x$ among fewer than $L$ common users of $t,r$. This is where coverage of the third side matters, even if that side is inactive.

## 3. Finite sampling bound

Take $0<\lambda\le p^k(1-p)^b$. Thin qualifying vertices independently given the activations to make each marginal exactly $\lambda$. Set $u=(1-p)^{-b}$ and $j=\lfloor3k/2\rfloor$. If $F$ counts original bare edges in $X$, then
$$
 \lambda N f\left(\frac{2\lambda}{N}
 \left[u^2 F+\lambda u^3p^{-j}(R+ND^3CL)\right]\right)\le C,
 \qquad f(d)=c\frac{\log(d+2)}{d+1}. \tag{2}
$$
We use the same [independence input, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) as [TriangleCores](TriangleCores.md#1-sampling-a-partial-cover).

A bare pair shares no tip, so the probability both survive is at most $\lambda^2u^2$. Indeed conditional thinning cancels the product of the individual activation probabilities. Only duplicated requirements can inflate the result, with incompatible ones giving probability zero. In a triangle any required active tip occurs at most twice. Thus at most $j$ duplications are possible, giving survival probability at most $\lambda^3u^3p^{-j}$. Keep all surviving bare edges and one edge per surviving triangle. An independent set in this subgraph is originally safe. The expected order is $\lambda N$ and twice the expected edge count divided by that order is bounded by the argument of $f$ in (2). Apply the decreasing convex independence estimate with outcomes weighted by their orders.

## 4. Finding the gap

Start with $\eta n$ or more violating vertices and choose their witnessing $A_x$. Keep at least half with $|P_x|\le D=O_\eta(\log C)$, by $\sum_x|P_x|\le C^2$ and the [Ramsey growth bound](https://arxiv.org/abs/1302.6279). Call this set $X_0$. Compute $h$ **once on $X_0$**. All the estimates in Sections 2 and 3 hold on every subset using these frozen counts, since they upper-bound the number of available choices of $x$ and satisfy the same degree sum.

Take $J=2\binom k2+1$ disjoint half-open intervals
$$
 [C^{1-d_i}, C^{1-a_i}),\qquad
 d_1=\epsilon/2,\quad a_i=d_i/(16(k+1)),\quad d_{i+1}=a_i .
$$
A vertex has a prescribed pair in at most $\binom k2$ intervals. Some interval leaves at least half the vertices without such a pair in it. Use these vertices as $X$, and put $d=d_i$, $a=a_i$, $L=C^{1-d}$ and $H=C^{1-a}$. In particular $N=\Omega_\eta(n)$ and $R\le NC^{2-\epsilon}$. All exponents are bounded away from zero for fixed $k,\epsilon$.

Set $p=C^{-2a}$ and $\lambda=C^{-1+d/2}$. Then $pb=o(1)$, $u=1+o(1)$ and $\lambda\le p^k/u$ for large $C$. The triangle term in brackets in (2) is at most
$$
 O(NC^{1-d/2+2aj}D^3)=o(NC)
$$
since $2aj\le3ak<d/4$. If the argument of $f$ is $v$, (2) first gives $1+v\ge c\lambda N\log(2)/C=\Omega(C^{d/2}/\log C)$. Hence $\log(v+2)=\Omega_{k,\epsilon}(\log C)$. Substituting back yields $1+v=\Omega(\lambda C)$, so $F=\Omega(NC)$ as claimed.

## 5. Growing exclusions with fewer bare edges

If the original bare edge count in $W$ is $O(nC/(\log C)^\gamma)$ for any fixed $\gamma>0$, (1) holds even for
$$
 k=\left\lfloor c_\gamma\frac{\log\log C}{\log\log\log C}\right\rfloor
$$
with $c_\gamma>0$ sufficiently small. This uses fewer scales than counting every pair separately.

On the tips of $A_x$ join pairs of load at least $H$, then lower the threshold to $L$. Call an interval bad for $x$ if the partition into components changes. Across disjoint intervals there are at most $k-1$ bad intervals per vertex, since lowering thresholds only merges components. Take $J=2k-1$, $d_1=\epsilon/2$, $a_i=d_i/(16(k+1)^2)$ and $d_{i+1}=a_i$. As before at least half the vertices are good on one interval. For these vertices a prescribed pair of load at least $L$ is linked by a path of at most $k$ heavy pairs.

In $B_y$ forbid all tips outside $P_y$ within distance $k$ of $A_y$ in the **global** graph of heavy pairs on $T$. Its maximum degree is at most $CD/H$. Thus we may use $b=D+k(1+C^a D)^k$. If $xy,xz$ are active with tips $t,r$, a path as above at $x$ would veto $r$ at $y$. Consequently $h(t,r)<L$ again. The same finite bound (2) applies with this new veto count.

Set $\sigma=\min(1,\gamma)/2$. Choose $c_\gamma$ so that $4c_\gamma<\sigma$. Then
$$
 d\ge(\epsilon/2)(16(k+1)^2)^{-2k}\ge(\log C)^{-\sigma}
$$
eventually, by taking logarithms. Use $p=C^{-2ka}$ and the same $\lambda=C^{-1+d/2}$. We have $a\log C\gg\log D+\log k$ (the ratio tends to infinity), so $pb=o(1)$. Also $2k^2a<d/8$, ensuring $\lambda\le p^k/u$, and $2kaj<d/4$. The triangle term is $O(NCD^3 C^{-d/4})=o(dNC)$. The first pass through (2) now gives $\log(v+2)=\Omega(d\log C)$ since $d\log C\gg\log\log C$. The second gives $1+v=\Omega(d\lambda C)$ and forces $F=\Omega(dNC)$, contradicting the assumed bare count.

In either version, one can extract at least $\lfloor k/2\rfloor+1$ triangles at each good $x$ using distinct other vertices and distinct assigned tips on **all** sides incident with $x$. After each choice add its two incident tips to $A$. They are distinct by four-clique-freeness. Both prior neighbours now belong to $N(A)$ and neither tip can be used on a new incident side. This does not require distinct tips on the opposite sides.

The bound cannot dispose of the dense bare-edge alternative. Even in the sparse case the typical $O(\log C)$ tip budget can exceed the growing exclusion bound. The proof leaves this distributed coverage case open. [Finite checks](tip_activation.py) test the simultaneous restrictions, probability bounds and triangle counts. The asymptotic proof uses the cited external independence input.
