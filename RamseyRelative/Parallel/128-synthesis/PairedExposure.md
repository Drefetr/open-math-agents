# Polynomially many simultaneous comparisons at the full opening

[HeldSites](HeldSites.md) gave $\exp(\eta\sqrt{\log C})$ comparisons at zero margin. The bound here is polynomial, allows positive margins, and applies to **every** opening through $k=C$. The new steps are to grow the exposed set in pairs, then use the extra witnesses required by minimality when the private pairs form triangles. These triangles are in an auxiliary graph on sites. They need not be triangles of the original graph.

## 1. One budget for the whole family

Take a four-clique-free graph $G$ of maximum order $n=L(C)>M(C)$ at a least failure, where $M$ is triangle-free Ramsey order. Delete any $0\le k\le C$ vertices to form $H$, using its own bare edges and triangles as forbidden sets. Put
$$
                 b=\min\{s:M(s)>k\},\quad m=M(b),\quad l=\log C .
$$
There is an absolute $c>0$ such that the following holds for sufficiently large $C$. Take safe sets $B_i$ of $H$ of deficits $a_i=C-|B_i|\le C^{2/3}$ and integers $t_i\ge4$. If
$$
                     \boxed{\quad\sum_i t_i^2 l C^{-1/t_i}\le c,\quad}       \tag{1}
$$
then one inclusion-maximal safe $T$ of $H$ satisfies
$$
                C-|T|<b,\qquad |B_i\cup T|>C+t_i
                                     \quad\text{for all }i .               \tag{2}
$$

In particular at $t_i=4$ we may prescribe $\lfloor c C^{1/4}/(16l)\rfloor$ sets, with arbitrary overlaps. Iteration gives more than that many selections of deficit below $b$ having every pairwise union larger than $C+4$. At equal deficit $a$ their symmetric differences exceed $2a+8$. Alternatively with $t=\lfloor l/(6\log l)\rfloor$ we may prescribe $\lfloor l^3\rfloor$ sets, each with this larger margin. Both conclusions include exact maxima and the full opening.

We prove this by building one graph of order $n-k+m$ in case (2) fails. We use [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), so $n=\Omega(C^2/l)$, $b=O(\sqrt{Cl})$ and $m\le k+b+1\le 2C$ for large $C$ by deleting a closed neighbourhood in a Ramsey graph.

## 2. Centre supply and the price of a fixed request

A blocker of an outsider on $B$ is a bare neighbour singleton or the opposite pair of a triangle through the outsider. A request $P\subseteq B$ admits the outsider when it can safely join $B-P$, equivalently $P$ meets all its blockers.

Let $W=\bigcup B_i$ and $q$ be the number of indices. By (1), $q=O(C^{1/4}/l)$ and $t_i=O(l/\log l)$ uniformly (for $t_i>l/\log l$ even one term exceeds one). There is a common pool of $N=\Omega(n)$ centres outside $W$ such that for every $i$

* every centre needs at least $t_i+1$ omissions to join $B_i$,
* every request of size $s$ on $B_i$ admits at most
$$
            K(1+s)^3\,\frac{\log\log(10+s)}{\log^2(2+s)}            \tag{3}
$$
pool centres.

Indeed by [OmissionRecords, Section 1](OmissionRecords.md#1-a-deletion-price-for-outsiders) the first test excludes at most $4C(a_i+512t_i^2 C^{1-1/t_i})$ outsiders. For the second exclude the at most $|B_i|+4Ca_i$ exceptions of [PrivatePayments, Section 2](PrivatePayments.md#2-one-exceptional-set-for-all-request-lengths). This leaves independence less than $u=4\max(1,s)$ among centres admitted by any one request. The total excluded is $O(q C^{5/3})+O(c C^2/l)=o(n)+O(cn)$, as required.

To obtain (3), each neighbourhood among these $v$ admitted centres is triangle-free, so the maximum degree there is $O(u^2/\log u)$. For $v\ge u^{3/2}$ and large $u$ apply [MixedConflicts, Section 1](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover) in its pair-list form with all induced edges and cap $u$. It gives average degree $\Omega((v/u)\log u/\log\log u)$. Comparing gives (3). Smaller orders are immediate and bounded $u$ is covered by greedy colouring. This use of the internal mixed estimate needs no external independence preprint.

## 3. The finite search

Take a triangle-free $Q$ of order $m$ and independence $b$. First give each site an independent uniform pool centre. The row of a site is its centre's entire neighbourhood in $W$. We will forbid row intersections at adjacent sites separately.

Fix $B_i=B$, $t_i=t$ and an independent group of sites $J$. Let $\tau(J)$ be the minimum number of points meeting all blockers on $B$ of its centres. Consider a minimal **nonempty** failure
$$
                         \tau(J)<|J|+t .
$$
Write $d=|J|$. By the first pool test $d\ge2$, so deleting any site leaves a nonempty group. Thus $\tau(J)=d+t-1$ and deleting one site preserves this number. Fix a minimum payment set $P$. Every point in it has two distinct private sites, each listing a blocker meeting $P$ just at that point. Otherwise dropping one site allows the point to be dropped too.

To finish a site take its first still unhit blocker repeatedly and pay an endpoint in $P$, recording at most one bit per payment. All payments are permanent. We will leave at least a third of the sites until **all** payments are known, with a uniform strict gain for large groups.

### Reaching every site without indexing a neighbour

Finish one root. An unfinished site is touched if some blocker contains a paid point. While the set $U$ of untouched unfinished sites is nonempty, let $X$ consist of the points in $P$ appearing in their blockers. All points in $X$ are unpaid. Some touched unfinished site must have a blocker $D$ with
$$
                         \varnothing\ne D\cap P\subseteq X .
$$
Otherwise $P-X$ covers all sites outside $U$, since the finished sites are already covered. As $X$ covers $U$, minimality would give $|P|\ge d+2t$. Take the first such touched site as connector and finish it normally. Some new payment in $X$ is inevitable. Immediately finish one site from $U$ seeing such a payment as partner.

The partner was untouched before the pair. Hence the pair makes at least $t+1$ new payments between them, regardless of the distribution of the bill. With $h$ sites finished including the root we have paid at least $(t+1)(h+1)/2$. When all remaining sites are touched, write $f=d-h$ and $e$ for the number of unpaid points. Thus
$$
             e\le d-2-(t+1)(h-1)/2\le d-2-5(h-1)/2 .                \tag{4}
$$
All private sites of unpaid points are still unfinished. Draw one edge per unpaid point between two of its private sites on the remaining $f$ sites, retaining multiplicities. Any independent set of this graph can be held back while the other sites are finished, because each unpaid point is forced at a finished endpoint.

### Getting strictly beyond one third

For $d\ge1000$ we prove that at least $\beta d$ sites can be held back, where $\beta=1/3+1/2000$. In the auxiliary multigraph remove vertices of degree at least three until none remains, removing $z$ vertices. The remainder has $v=f-z$ vertices and at most $e-3z$ edges. For paths and cycles, including isolates and doubled edges, the independence number is at least $(2v-\#\text{edges})/3$ by adding the component bounds. Thus we may hold back at least
$$
           (2f-e+z)/3\ \ge\ d/3+(h-1)/6+z/3 .                     \tag{5}
$$
If $h-1\ge .004d$ or $z\ge .002d$ this suffices. For $d<1000$ we only need the $\lceil d/3\rceil$ bound from (5).

Suppose then $d\ge1000$, $h-1<.004d$ and $z<.002d$. In the remainder let $w$ count vertices outside ordinary three-cycle components. These other components have independence at least two fifths of their order. Thus if $w\ge .06d$ we obtain at least $(d-h-z)/3+w/15>\beta d$ held sites.

Otherwise more than $.93d$ sites belong to ordinary three-cycle components. Each such triangle has three corresponding unpaid points $F$. **Some site outside this triangle lists a blocker meeting $P$ only in $F$**, with nonempty intersection. Otherwise $P-F$ covers the other $d-3$ sites with $d+t-4$ points, impossible. Fix one such witness site. It cannot be among the first $h$ sites since their blockers are hit by payments outside $F$.

Finish all remaining sites outside these triangles first, including the $z$ removed vertices. Mark each triangle early independently with probability $1/2$. On early triangles finish two uniformly chosen sites each. On any late triangle whose witness has been finished, at least one point of $F$ has already been paid. The other two edges share a vertex, so finishing just one appropriate site pays the rest. On other late triangles finish two sites each. The removed edges already have a finished endpoint. Every triangle therefore saves one site, and with probability at least $(1/2)(1/2)(2/3)=1/6$ it saves another. Here a witness in a different triangle needs that triangle to be early and its particular site chosen. The expectation gives a schedule saving more than $.93d(7/6)/3>\beta d$ sites. This is a deterministic existence argument on one actual failure.

## 4. Probability of a record

Write $p=C/N$. We count possible records for a fixed group without conditioning the draws on minimality. Record the root, roles (connector, partner, final phase or held), payment counts and payment bits. Use a constant number of final phases to encode the schedule above, with index order within each phase. This costs at most $K^{d+t}$ by weak compositions. We need no description of the private graph or of its triangles.

Each connector gives a pointer to a previously paid point in its blockers. Each partner points to a payment of its own connector that it sees. An address is the paying site and the local payment number, at most $d+t$ possibilities. The partner pointers identify the pairing. Replay the first connector in index order with available pointer, then its partner. Indeed a future connector whose pointer is available is already touched. Its later qualifying blocker also qualifies now, since the untouched sets and hence their point sets $X$ only shrink. The actual next connector always has an available pointer. This proves replay in the prescribed order using only counts, roles and pointers. The bits reconstruct the paid points as sites are exposed. Inconsistent records can be ignored.

Each connector and partner must see its pointer, costing at most $(d+t)p$ including its address. Each other nonheld site except the root must see one of the at most $d+t$ payments already known at the end of the paired steps, at the same cost. The root is free. Each held site must be admitted after the specific reconstructed payments. By (3), with $s=d+t$, it costs at most
$$
                K s^3\log\log(10+s)/(N\log^2(2+s)).
$$
Use one held site to pay also for the root. Its charge is at most $K s(sp)^2$ since $N\le C(C+1)$ by greedy colouring. The factor $s$ is absorbed in $K^s$. For the other held sites we can also use the touched-site test. Thus with $H_d=\lceil d/3\rceil$ for $d<1000$ and $H_d=\lceil\beta d\rceil$ otherwise, the probability is at most
$$
 (K^s)(sp)^d
 \min\left(1,\frac{K s^2\log\log(10+s)}{C\log^2(2+s)}\right)^{H_d-1}.       \tag{6}
$$
All tests concern a fresh independent draw after the required earlier data are known.

## 5. One assignment

Use bad events for adjacent row intersections and for minimal failures on independent groups at each index. Weight an event on $d$ sites by $2^d$ times its probability. We bound the total weight through any one site, uniformly in the opening.

* Adjacent events cost at most $4b|W|p^2=O(bq l^2/C)=o(1)$ by the degree bound and $|W|\le qC$.
* For $2\le d<C^{1/8}$ use at most $(d/m)(em/d)^d$ groups through a site, where $e$ in the binomial estimate is Euler's number. The minimum in (6) is at most $C^{-2/3}$ for large $C$. Since $(1+t/d)^d\le\exp(t)$ and $K^{O(t)}=C^{o(1)}$, the weight at an index and size is at most
$$
          C^{o(1)}\, d p(Kmp)^{d-1} C^{-(2/3)(\lceil d/3\rceil-1)} .
$$
Here $p=O(l/C)$ and $mp=O(l)$. Summing in blocks of three gives $C^{-1+o(1)}$ per index. This is where local avoidance matters even for two sites.
* For $d\ge C^{1/8}$, $s\le2d$. At $k<\sqrt C$ we have $m=O(\sqrt C)$, so the crude count $(em/d)^d$ and (6) give $(O(l/\sqrt C))^d$. Otherwise use the [independent group estimate](SharedTemplate.md#2-counting-independent-site-groups) $(Km/d)^d\exp(-\gamma d^2 l/b)$. Set $y=d l/b$ and $\beta'=1/3+1/4000$. Since $b^2=O(Cl)$ and $H_d-1\ge\beta'd$, the weight at this size and index is at most
$$
       \left[K l\,e^{-\gamma y}
               \left(\frac{K y^2\log l}{l^3}\right)^{\beta'}\right]^d .
$$
The base is $o(1)$ uniformly in $y$, since $3\beta'>1$. These tails allow summation over every index.

The total weight through each site is therefore $o(1)$. The [local avoidance argument](PrivatePayments.md#4-avoiding-the-failures-simultaneously) yields one assignment with no bad events, since disjoint site sets use independent variables.

Install the rows between $H$ and $Q$. Each lies in a neighbourhood, so contains no triangle or old bare edge. Adjacent rows are disjoint. Thus the graph is four-clique-free, old bare edges persist and template edges stay bare. Each listed singleton is isolated in its row, giving a bare contact, and each listed pair forms a triangle with its site.

A safe excess would have old part $U$ and independent sites $J$ with $|J|>C-|U|$. Extend $U$ to a maximal safe $T$ of $H$. It has deficit below $b$. If (2) fails, some $i$ has $|B_i\cup T|\le C+t_i$. Then $B_i-U$ hits all blockers on $J$ and has size at most $C+t_i-|U|<|J|+t_i$. The group contains a minimal nonempty failure, impossible. The resulting order gain $m-k>0$ proves (2).

This leaves the existence of a sufficiently cheap cover unresolved. In particular, polynomially many pairwise escaping selections may coexist at Ramsey order. The argument gives no upper bound contradicting that possibility. [Finite controls](paired_exposure.py) check forced connectors, payment replay and the external witnesses for auxiliary triangles.
