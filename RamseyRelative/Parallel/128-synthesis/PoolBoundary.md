# A limit of pooling, and a test outside the pooled region

The [common price](PackedPrices.md) can survive **every** regrouping even with large repeated omissions. We construct connected triangle-free graphs of rank $C$ and order $(1-o(1))M(C)$ with a polynomially large ratio $r/a$, disjoint entrant sets and a common pool surviving arbitrary further exclusions of size much larger than $C$. Every repeatedly omitted base point can even have $\Omega(C)$ private exterior neighbours. The absolute order deficit matters. Deleting the entire region pays throughout the construction.

In a maximum-order first failure one exterior selection has to obstruct all returns from such a region. Its interactions are tested using the original frozen witnesses. Section 1 gives the positive result and its common-price strengthening.

## 1. Removing a whole region

Use the notation of PackedPrices. In $H=G-Y$ freeze bare edges and triangles. Prescribe safe $X$, charge $D$ and the common payment $Z$, and write $F_0=V(H)-(X\cup D\cup Z)$. Depth through $X$ is $t_0(S)=C-|S\cap F_0|$, with minimum $a$. For the pool $I_0\subseteq F_0$ assume
$$
 t_0(S)\ge f(q),\qquad f(q)=q+\frac{q}{2+\log(1+q/a)},\qquad
 0\le q\le\min(r-1,|S\cap I_0|).
$$
Use integral $q$ and $a>0$. Take **any** region $K\subseteq F_0$, for example all entrants and all omitted base points of a subfamily. Clear
$$
 L=Y\cup X\cup D\cup Z\cup N_H(X)\cup K\cup A
$$
for any additional exclusion $A$. In a maximum-order first failure, for $1\le d\le C$ with $|L|<n-M(C-d)$ there is a **single** intrinsically safe $O$ in $G-L$ with $|O|\ge C-d+1$. Otherwise smaller-cap comparison fails. Even $|L|<M(d)$ suffices by disjoint union. The set $O$ can take $X$ in $H$.

For every $V\subseteq K$ safe together with $X$, project each actual forbidden clique of $H$ in $X\cup O\cup V$ onto any one pair in $O\times V$. Such a pair exists by the two safety conditions. In **every** resulting bipartite graph,
$$
                 \nu\ \ge\ |V|+a-d+1.                               \tag{1}
$$
Indeed removing any vertex cover makes the union safe with $X$. Its remaining fresh size is at most $C-a$. Apply bipartite matching duality. The same $O$ works for all $V$ and projections. The matchings can differ.

There is a stronger weighted test. Designate $q<r$ members of $V\cap I_0$. For any cover costing $z$ vertices, including $u$ designated ones,
$$
             z+\tfrac32 u\ge |V|+f(q)-d+1.                          \tag{2}
$$
Apply the price to $q-u$ remaining nominations and use $f'\le3/2$. Equivalently the cover weights are $5/2$ on designated points and one elsewhere. These bounds take place outside the regrouping calculation. For each $V$ the minimum cover cost over all projections equals the true minimum cost of deleting from $O\cup V$ to restore safety, since each conflict can be projected through a deleted point.

For example if $|L|=O(Cg^B)$ for fixed $B>0$, $g=\log C/\log\log C$, one may take $d=O_B(\sqrt{Cg^B\log C})$ by [Ramsey growth](https://arxiv.org/abs/1302.6279). Every local return much larger than this requires a matching saturating all but a vanishing fraction of it. More generally $|L|=o(M(s))$ for growing $s\le C$ permits $d=o(s)$ by the same growth estimate. The condition is on **order lost**, with no assumption that the region itself has the rank of a Ramsey extremizer.

## 2. A supply of disjoint independent sets

We use triangle-free graphs $F$ on $v=\Theta(l^2/\log l)$ vertices, with independence number at most $l$, partitioned into independent sets of sizes in $[0.99l,l]$.

To obtain them start with a triangle-free extremizer at independence $b$. Repeatedly remove a maximum independent set until at least half the vertices have been removed. Before each removal the remaining independence is between $c b$ and $b$ for an absolute $c>0$ by Ramsey growth. Group the removals in consecutive geometric size intervals of ratio $0.99$. Some interval accounts for a positive fraction of the order. Use the induced graph on those removed sets and take $l$ to be the first size in that interval. Independence is nonincreasing and all these sets were still present just before the first removal. This proves the claim as $b$ grows.

## 3. A core with one common price

Take a power of two $r$ between $vl$ and $2vl$. Put
$$
 m=\lceil 1.4r/l\rceil,\qquad b_0=\lfloor2.6r\rfloor,\qquad
 a=\lfloor r^{1/40}\rfloor .
$$
Take $m$ disjoint copies of $F$ with union $I$, and an independent base $B_0$ of size $b_0$. Each base point takes one neighbour in each copy. Thus the core is triangle-free. We can arrange that every nonempty $S\subseteq I$ satisfies
$$
                   |N_{B_0}(S)|\ge\min(3|S|,0.99b_0).                \tag{3}
$$

Choose the contacts uniformly and independently. For $|S|=s$ a given base point misses $S$ with probability at most $\exp(-s/v)$ by multiplying the probabilities over copies. A violation puts all neighbours in a set of at most $3s$ points leaving at least $0.01b_0$ points outside. Counting the choices of both sets by $(1+mv)^s(1+b_0)^{3s}$, the failure probability summed over $s\ge1$ tends to zero since $b_0/v=\Omega(l)$ and $\log(mv)=O(\log l)$. We can also require connectivity. For any fixed pair of distinct copies, the bipartite graph of their paired choices need not be connected, so instead use the following direct bound. Two base points share a neighbour with probability at least $1-\exp(-m/v)$, and conditional on the choices of any two base points, a third independent point can meet the first in the first half of the copies and the second in the second half with probability bounded below by a positive constant. The probability no such third point exists is exponentially small in $b_0$. Take a union bound and use (3) for singletons.

Every independent set takes at most $ml\le1.41r$ entrants for large $l$. By (3) it loses at least as many base points, so the core has rank $b_0$. Temporarily suppose the rest of the graph has independence $C-b_0$, with an independent set $T$ of that size anticomplete to the core. Allow extra edges between the parts provided the graph stays triangle-free. Choose $X\subset T$ of size $a$, set $Y=D=Z=\varnothing$, and use base $B=B_0\cup(T-X)$. Then the full rank is $C$, the minimum depth is $a$, and $I$ avoids the seed and base.

If a selection through $X$ takes $s$ entrants, its depth is at least
$$
                     a+\min(3s,0.99b_0)-s .
$$
In the first branch this dominates $f(q)$ for $q\le s$. In the second it is at least $1.15r$ for large $l$, while $f(r)\le1.1r$ eventually. This proves the common price for every $q<r$.

Use $p=\lfloor0.01mv\rfloor$. The partition from Section 2 gives disjoint independent lists in $I$ by taking the same part in every copy. Even after **any** $p$ entrants are excluded, one list retains at least $0.99\cdot0.99ml>1.35r$ points by averaging. Take these together with $T$. The depth is at most $a+b_0-1.35r<1.3r$ for large $l$. Thus this very selection violates the unit-copy inequality on the surviving pool. The least successful nomination count $s'$ with depth below $f(s')$ is between $r$ and $\lceil1.3r\rceil$, uniformly under those exclusions. As in PackedPrices one may minimize the successful count over all avoiding sets. This proves the robust witness condition.

Without exclusions the disjoint full lists themselves give simultaneous witnesses by taking $T$ and each list, using its least successful nomination count. Each omits **all** of $B_0$. The omission multiplicity there is $\Theta(v/l)$ and the union of entrants has size $mv$. Since the price was proved for every safe set, every mixing inequality of [PackedPrices, Sections 3–4](PackedPrices.md#3-disjoint-entrants-and-collective-losses) holds, including bin-specific projections and the linear lower bound on regrouping losses. The example is in the deep regime $r/a\to\infty$.

## 4. Order, contacts and two escapes

Here $v=l^{2+o(1)}$, $r=l^{3+o(1)}$, $mv=l^{4+o(1)}$. Put $H_0=\lceil r^{11/10}\rceil$. Choose $H_0\le C\le 2H_0$ with
$$
               M(C)-M(C-b_0)=O(b_0 H_0/\log H_0).
$$
This follows by summing the differences over the interval, leaving at most $b_0$ upper boundary terms, and using Ramsey growth. Use a triangle-free extremizer of order $M(C-b_0)$ for the rest of the graph, with maximum independent set $T$. This graph is connected by the [one-vertex gluing construction](DistanceRecovery.md#2-one-operation-in-an-arbitrary-host) applied across components, which preserves triangle-freeness in this case.

Give each point of $B_0$ a separate independent set of $\lfloor\epsilon C\rfloor$ neighbours outside $T$ in the extremizer. The sets can be chosen disjointly for a sufficiently small absolute $\epsilon>0$. The total consumption $O(b_0 C)=o(M(C-b_0))$ leaves a positive fraction of that order at every step, so Ramsey growth supplies the next independent set. No crossing triangle is created. These are private contacts relative to $B_0$. For every nonempty $J\subseteq B_0$ the external neighbourhood alone has size at least $\lfloor\epsilon C\rfloor|J|$, exceeding $M(|J|)$ for large parameters since $b_0=o(C)$ and $M(j)\le j(j+1)$ by greedy independence. This checks the disjoint-union benchmark only, without claiming the full Ramsey difference screen.

The graph is connected and has order $M(C-b_0)+b_0+mv=(1-o(1))M(C)$. Here $p/C$ grows as a positive power of $C$ and $b=ml=o(C)$. For the finite sample budget (1) of PackedPrices we may lower $p$ to $\lfloor mv/(10(1+\log_2 b))\rfloor$, still polynomially larger than $C$. Indeed $k\le (C+1)a=o(mv)$ by the degree bound. This example only prescribes one pool. It does not meet the quantifier over arbitrary regions or assert that a uniformly random sample has the same obstruction.

**Whole-region deletion.** Remove $K=B_0\cup I$. The remaining graph has rank $C-b_0$. A disjoint triangle-free extremizer of cap $b_0$ gains order because $b_0+mv=o(M(b_0))$. Even clearing the seed and its neighbours costs only $O(a C)=o(M(b_0))$ more. Thus Section 1 would require an exterior selection of size $C-o(b_0)$ in a genuine maximum-order failure, impossible here. The exterior contacts alone do not provide that selection.

**Concentrated copies.** In fact for this construction one can pay $k+1$ copies from only $\lceil(k+1)/v\rceil=o(m)$ whole copies of $F$. Clear $X$ and its external neighbours. Double the sampled vertices there using independent fibres. Any independent selection in the remainder with $s$ entrants can add $X$ before the doubling. Its old deficit is at least $a+\min(3s,0.99b_0)-s$. In the first branch even $s$ copies fit. In the second the number of selected extras is at most $l\lceil(k+1)/v\rceil=o(r)$ and so also fits. This gains one vertex. It explains why the robust witness test for a large pool alone cannot stand in for testing all sub-samples.

[Checks](pool_boundary.py) exercise the exterior matching, projection choices, core counts, and both escapes. This is a barrier for rearranging one common pool. It leaves open how to exploit the compulsory exterior selection in a first failure, or force a successful choice among the sub-samples there.
