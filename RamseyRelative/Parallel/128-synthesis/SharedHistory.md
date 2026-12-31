# Reusing independent sets from earlier updates

The quadratic weight recurrence in [WeightGroups](WeightGroups.md) can be replaced by a product of polylogarithmic factors. The key is to remember which vertices received a large multiplier **together**. Those vertices form an independent set. A later update can therefore remove an entire concentration of their mass as one independent class.

## 1. Result

Use a $K_4$-free graph of safe rank $C$ and order $n\ge M(C)$, with safety excluding original bare edges and triangles. Let $W$ have $o(nC)$ original bare edges. Use natural logarithms and fix $0<\delta,\epsilon<1$. Each vertex of $W$ nominates at most $k$ members of a finite indexed family of safe sets containing that vertex.

* For **both ends**, cover an edge if both endpoints nominate a common set. For arbitrary families take
$$
 k=\left\lfloor\frac{1-\delta}{3}\frac{\log C}{\log\log C}\right\rfloor .
$$
* For **either end**, cover an edge if either endpoint nominates a set containing both. If the total incidence in $W$ is at most $O(n(\log C)^a)$ for fixed $a\ge1$, take
$$
 k=\left\lfloor\frac{1-\delta}{a+2}\frac{\log C}{\log\log C}\right\rfloor .
$$

In either case all but $o(n)$ vertices of $W$ lie in at least $C^{2-\epsilon}$ triangles in $W$ having **all three sides uncovered**, for every simultaneous assignment. Exceptions can depend on the assignment. If a fixed positive fraction of the graph fails the conclusion, these failing vertices induce $\Omega(nC)$ original bare edges.

Consequently a family covering at least one side of each triangle in $W$, where $|W|=\Omega(n)$, needs at least
$$
 \boxed{\quad (1/3-o(1))\frac{|W|\log C}{C\log\log C}\quad} \tag{1}
$$
safe sets. Restrict to vertices with at most $k$ memberships and nominate them all under the first rule. That restriction can only have order $o(n)$. Sum memberships, use the size bound $C$, and take $\delta$ arbitrarily small.

For **any** $T$ of size at most $C$, the neighbourhoods of its points are safe and have total incidence at most $C^2=O(n\log C)$ by [Ramsey growth](https://arxiv.org/abs/1302.6279). The second rule therefore allows the same $k$ as the first for local tip exclusions, even when imposed at all three vertices. This uses no prior coverage or edge essentiality.

## 2. Finite setup

Take $X\subseteq W$ of order $N>0$. At index $i$ let $A_i$ be the nominators in $X$. For the first rule take $B_i=\varnothing$. For the second take $B_i$ to be all other members in $X$. Write $V_i=A_i\cup B_i$. Thus $|V_i|\le C$, $G[V_i]$ is triangle-free, and an edge is covered precisely when some $V_i$ contains it with at least one endpoint in $A_i$. Skip indices with empty $A_i$. Each vertex occurs in at most $k$ active sets $A_i$ and at most $D$ sets $V_i$, where $D\ge k\ge1$.

Let $s\ge1$ be an integer, $C\ge2$, and set
$$
 p=1/(2D),\quad q=1-p,\quad
 L=s+1+\lceil4k\log C\rceil,\quad
 M=e(2DL)^k .
$$
Assume $M\le C$. Start all weights at one. Zero is absorbing. Keep a list of independent sets actually selected in past updates. Each vertex belongs to at most $k$ listed sets since only active vertices can join them.

## 3. One step and its cost

Use any fixed order. At index $i$ suppress subscripts and take the positive active vertices.

1. While an earlier listed set contains more than a $1/(2k)$ fraction of the remaining active weight, remove its entire intersection with the remaining active vertices as one class. Write $R$ for the active vertices left and $Z$ for their weight. These removals cost at most $1+\lceil4k\log C\rceil$ classes. Indeed initial mass is at most $C^2$ by the weight bound below, each removal reduces it by a factor less than $1-1/(2k)$, and positive mass is at least one.
2. If $Z>0$, while any vertex of $V$ sees remaining active mass greater than $Z/s$, remove its entire remaining active neighbourhood as a class. The pivot can be passive or already removed. These classes are independent by triangle-freeness and there are at most $s$ of them. Call the remaining active set $R'$. For $Z=0$ take $R'=\varnothing$.
3. With probability $q$ keep $R'$ and all of $B$. Otherwise keep just one uniformly chosen removed class and append it to the list. If no class exists this latter outcome keeps nobody. Set other weights in $V$ to zero and divide kept weights by their individual retention probabilities. Outside $V$ leave everything unchanged.

Each weight preserves its conditional mean. A class multiplier is at most $2DL$ and requires an active step. All ordinary multipliers together cost at most $q^{-D}\le e$. This proves the bound $M$ inductively, using the previous bound at the start of each step.

### Which pairs can carry large joint mass?

Call an ordered pair $(x,y)$ fresh if no listed set contains both, allowing $x=y$. At every fixed time,
$$
             \mathbb E[w_xw_y\,1_{\rm fresh}]\le q^{-D}\le e. \tag{2}
$$
At a step updating only one of two distinct vertices the conditional expectation is unchanged. At a joint step the only outcome contributing a positive fresh product is ordinary retention of both, costing at most $q^{-1}$ in expectation. Any common class selection makes the pair permanently nonfresh. The diagonal obeys the same joint-step argument. There are at most $D$ joint steps for a fixed pair.

Write $Y$ for the weight of $R\cup B$ just after the first removals, using old weights. For each $y$ in this union, its at most $k$ earlier listed sets together contain at most $Z/2$ mass of $R$. Hence, pathwise,
$$
 ZY\le 2\sum_{x\in R,\ y\in R\cup B}w_xw_y\,1_{\rm fresh}.
$$
Enlarge the right side to the deterministic sets $A,V$ before using (2). Thus $\mathbb E[ZY]\le 2e|A||V|$. No conditional independence of the random remainder is required.

### Edge cost

Only ordinary retention can leave edges in $V$. Before rescaling, each vertex of $R'\cup B$ sees at most $Z/s$ mass in $R'$. Summing against its own weight counts every surviving edge incident with an active vertex at least once. The expected sum of products on these edges immediately after the step is therefore at most
$$
               \frac{\mathbb E[ZY]}{qs}
                 \le \frac{2eC|A|}{qs}. \tag{3}
$$
Charge each covered edge at its last covering index. Subsequent updates of both ends can still occur with both passive. Each such step multiplies the expected product by at most $1/q$, and steps affecting one end preserve it. Thus terminal cost over all covered edges is at most $4e^2 CNk/s$. Bare edges share no update and retain expected product one.

For any triangle, at a step updating $r\ge2$ of its vertices, common class retention is impossible since the class is independent. The conditional product multiplier in expectation is at most $q^{1-r}$. Steps affecting one vertex preserve the mean product. Summing $r$ over the steps costs at most $3D$, so terminal expected product is at most $e^3$. This estimate avoids a loss of $M^3$ in the triangle term.

## 4. Sampling and Ramsey order

Let $F$ count original bare edges in $X$ and $U$ triangles in $X$ with all sides uncovered. For $0<\rho\le1/M$,
$$
 \rho N f\left(\frac{2\rho}{N}
    (F+4e^2 CNk/s+e^3\rho U)\right)\le C,\qquad
 f(d)=c\frac{\log(d+2)}{d+1}. \tag{4}
$$
Here we use the same [independence input, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) as [WeightGroups](WeightGroups.md). Select vertices independently given the weights with probabilities $\rho w_x$. Keep selected bare and covered edges and one edge per surviving uncovered triangle. The previous estimates bound twice the expected edge count divided by expected order by the argument in (4). Every independent set of the subgraph is originally safe. Apply the decreasing convex independence estimate with outcomes weighted by their orders.

If $\eta n$ vertices fail for fixed $\eta>0$, use them as $X$, discarding at most half in the second rule to bound $D=O_\eta((\log C)^a)$ by the incidence budget. For the first rule put $D=k$ and $a=1$. Then $U\le NC^{2-\epsilon}$ and $N=\Omega(n)$. Take $s=\lceil\log C\rceil$. Since $L=O((\log C)^2)$,
$$
 \log M\le 1+k((a+2)\log\log C+O(1))\le(1-\delta/2)\log C
$$
for large $C$. Thus $\rho=C^{-1+\min(\delta,\epsilon)/2}$ is admissible. Both terms added to $F$ in (4) are $o(NC)$. For the argument $v$ of $f$, first $1+v\ge c\rho N\log(2)/C=\Omega(\rho C/\log C)$, hence $\log(v+2)=\Omega(\log C)$. A second substitution gives $1+v=\Omega(\rho C)$, forcing $F=\Omega(NC)$.

The remaining gap includes dense bare edges and, for a prescribed maximum, membership of order $\log C$, which can exceed the exclusion scale. This is a symbolic paper argument. [Checks](shared_history.py) exercise the joint moments and the two removal stages using exact probabilities. The small controls check the local identities directly and need not meet the sufficient asymptotic weight cutoff.
