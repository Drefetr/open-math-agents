# Timing both ends of a first-omission charge

The first-appearance average can be coupled to the **first omission of the actual supporting tip**. This gives a fractional matching bound for arbitrary positive witness weights. A base point may often be missing when an extra occurs, yet be unusable as its opposite endpoint because their supporting tip disappeared too early.

## 1. Conditional bill

Use the list of actual maxima $S_j$ in [OppositeEndpoints](OppositeEndpoints.md), base $T$, omission union $D$, labels seen $U$, extras $Y$ and shared incidence term $H$. Put
$$
 L=\max\{0,(|D|-2(|U|+|Y|)-H-e_G(U,Y))/2\}.
$$
For every ordering one of the two restoration passes matches at least $L$ distinct first-omitted points $t\in D$ to distinct opposite pairs $p$ of types $Y,T$ or $Y,Y$. This follows by adding the two bills as in [PersistentOmissions](PersistentOmissions.md). In the version without labels take all entrants as extras and use the stronger one-pass $L=\max(0,|D|-|Y|)$.

Draw $S$ with any positive masses on the records, including repeated records. Race independent exponential clocks with these rates. Equal rates give a uniform permutation. The first record containing $y$ has exactly the law of $S$ conditional on $y\in S$. Hence
$$
 L\le e(G[Y])+\sum_{y\in Y}\sum_{w\in T\cap N(y)}
                    \Pr(w\notin S\mid y\in S).
$$
In particular a linear $L$ forces a linear conditional sum if $e(G[Y])=o(C)$. The square-root bound on $|Y|$ alone still permits a linear contribution from pairs of extras.

## 2. Edge capacities

Write $\mu$ for the normalized law. For each $t,p$ with $\{t\}\cup p$ a triangle, put
$$
 A_t=\{S:t\notin S\},\qquad J_p=\{S:p\subseteq S\},
 \qquad B_{ty}=\{S:t,y\in S\}\quad(y\in p\cap Y).
$$
Take only triangles with $t\in D$ and pairs occurring together. Then $J_p\subseteq A_t$. Define
$$
 c_{tp}=\mu(J_p)\sum_{F\subseteq p\cap Y}
 \frac{(-1)^{|F|}}{\mu(A_t\cup\bigcup_{y\in F} B_{ty})}. \tag{1}
$$
This is the exact probability that the first omission of $t$ contains $p$ and every extra of $p$ has already appeared. Indeed, to forbid earlier appearances of the extras in $F$, the first clock in the denominator's union must be in $J_p$. The probability of this event is its mass divided by the union mass, by integration of the exponential densities. Apply inclusion-exclusion. For one extra $y$ this reduces to
$$
 c_{tp}=\Pr(p\subseteq S\mid t\notin S)\,
         \frac{\mu(B_{ty})}{\mu(A_t)+\mu(B_{ty})}.
$$
A charged triangle requires this timing, since the tip was always present before its first omission and the restoration removed all first-time entrants. The converse is not required.

For each pair let $b_p$ be the probability that before its first joint occurrence both its extra endpoints (or its only extra) have appeared. For $p=yw$ with $w\in T$, $b_p=\Pr(w\notin S\mid y\in S)$. For two extras, writing $z=\mu(J_p)$, $u,v$ for their respective individual appearance probabilities including joint occurrences,
$$
 b_p=1-z/u-z/v+z/(u+v-z).
$$

Build a network from a source through tips, then opposite pairs, then a sink. Give tips input capacity one, arcs $tp$ capacity $c_{tp}$, and pairs output capacity $b_p$. For each ordering choose one qualifying matching, breaking ties arbitrarily. Its expected indicators define a feasible flow of value at least $L$. This statement does not assume that the eligibility events are independent. Equivalently for every set $P$ of pairs,
$$
 \boxed{\quad L\le\sum_{p\in P} b_p+
 \sum_{t\in D}\min\left(1,\sum_{p\notin P}c_{tp}\right).\quad} \tag{2}
$$
Indeed fix the pairs on the source side of a cut, then place each tip on its cheaper side. Taking all pairs in $P$ recovers the pair-only test, omitting pairs with no possible charge. Minimizing allows the two kinds of capacity to compete. In particular the bound holds for every choice of positive masses.

## 3. A consequence when the number of candidate triangles is linear

Suppose $L\ge\gamma C$ and there are at most $KC$ candidate arcs $tp$. For **every** positive weighting there is a matching of at least $\gamma C/2$ charges in one ordering with
$$
 c_{tp}\ge\gamma/(2K).
$$
Indeed lower-capacity arcs contribute at most $\gamma C/2$ in expectation. Choose a realization attaining at least the remaining mean. For each of these triangles the pair occurs in at least a $\gamma/(2K)$ fraction of the tip's omission mass. Each extra $y$ of the pair also occurs with the tip in mass at least $(\gamma/(2K))\mu(A_t)$, by the one-extra upper bound on (1). The matching can vary with the weights. Without a bound on candidate arcs, (2) still applies but this extraction need not give a constant.

## 4. Strict finite example

Use exactly the edges of triangles $twy,tvx,xyz$ on six vertices. There is also the triangle $txy$. The graph is four-clique-free, $T=\{t,w,v,z\}$ is safe and has maximum size four, since no single point hits all triangles. Take the four maxima
$$
 T-w+y,\quad T-t+y,\quad T-t+x,\quad T-v+x .
$$
In the label-free version $L=3-2=1$. No record contains both extras. Under uniform weights the four live base pairs $wy,ty,vx,tx$ contribute $1/2$ each to the pair-only test. The first omission of $t$ can pay $wy$ only when the first record in the displayed list precedes both middle records and the second precedes the third. This has probability $1/6$. The same holds for $vx$. The other two arcs have capacity $1/2$ each. Thus (2) improves the live pair bill from $2$ to $4/3$. With masses $(s,1,1,s)$ the pair-only bill stays at two while the all-arc bill $2/(s+1)+s/(s+2)$ tends to one as $s$ grows. Thus the optimized bound is sharp on this list.

[Checks](tip_timing.py) compare the formulas to exact permutation sums with equal and unequal rates and test the cuts. This is a list-level refinement. It does not prove a universal contradiction.
