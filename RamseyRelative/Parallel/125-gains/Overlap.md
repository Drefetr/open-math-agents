# Singleton traces and the anchors they force

Continue with **one** extremizer $J$ from [the main proof](README.md), $m=M(q)$, $M(q-1)=m-5$ and failure of nine at $q$. All neighbourhoods below are in $J$ unless subscripted. An anchor for $dz$ means an independent $(q-1)$-set outside $N[d]\cup N[z]$.

## 1. A third test for repeated traces

For $z\in N(d)$ put
$$
 U_z=\{a\notin N[d]:N(a)\cap N(d)=\{z\}\}.
$$
The main proof bounds the multiplicity of each two- and three-element trace by one. Here is a restriction on the potentially large singleton classes.

**Theorem.** Take any distinct $a,b,c\in U_z$, in any order. There is an anchor $I$ for $dz$ satisfying
$$
 \varnothing\ne I\cap N(a)\subseteq N(b)\cap N(c). \tag{2}
$$
In particular the three have a common neighbour other than $z$. Failure of (2) pays nine, even on a triangle-free input of cap $q$ below maximum order.

**Construction.** Delete $z,d,a,b,c$. The four leaves form an independent set. On the retained exterior write $Z,D,A,B,C$ for the five respective open neighbourhoods. All are independent, $Z$ misses the other four by triangle freedom, and $D$ misses $A,B,C$ by the singleton assumption. The last three may overlap arbitrarily. Install these sites, with a dot for the empty row.

~~~text
site  0 1 2 3 4 5 6   7   8 9 A B C D
row   Z Z D D D A A-B A-C B B C C . .
edges 02 03 05 08 0A 0C 12 14 16 19 1A 27 2B 36 39 3D
      4C 4D 5D 68 6C 7A 7C 7D 8D BC BD
~~~

Here subtraction means set difference. The site graph is triangle-free and adjacent rows are disjoint. For an independent site selection $P$ and compatible old selection $I$, let $r$ be the larger of the number of missed leaf rows and the indicator of missing $Z$. One may restore $r$ old vertices in the original graph. The finite implication is
$$
 |P|>2+r\quad\Longrightarrow\quad
 P=\{0,4,6,7\},\quad I\text{ misses exactly }Z,D,\quad I\cap A\cap B\cap C\ne\varnothing.
$$
Here the missed rows refer to the five full rows. For verification enumerate the independent subsets of the table. Each retained vertex can touch none of the deleted points, just $z$, just $d$, or any nonempty subset of $a,b,c$. For each of the nine nonempty types check that the sites seeing it are independent. For each $P$ enumerate all subsets of the types not blocked by $P$, marking exactly the full rows touched. Multiplicities and compatibility of different types can be ignored since this only enlarges the test.

The new graph has order $|J|+9$. If its cap exceeds $q+2$, the exceptional four sites must occur. They require $|I|\ge q-1$, and restoring $d$ gives equality. Sites 0 and 4 make this an anchor. Sites 6 and 7 force (2). This proves the theorem. It extends the unique-common-neighbour star forest of [93 §2](https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/README.md) inside an individual star.

## 2. Overlapping neighbourhoods

Fix $a\in U_z$ with $s=|U_z|\ge3$. For $b\in U_z-\{a\}$ put
$$
 E_b=N(a)\cap N(b)-\{z\}.
$$
These sets lie in $F_d=J-N[d]$ since a common neighbour of $a,d$ other than $z$ is impossible. They also miss $N(z)$ by triangle freedom. They are pairwise intersecting by (2), with an anchor whose entire nonempty trace on $N(a)$ is in each specified intersection. Furthermore **sets of size one or two cannot repeat**, by the two matching restrictions at $a$ applied to $\{z\}\cup E_b$. This yields the following alternatives.

* If any $E_b=\{w\}$, then $w$ sees **all** of $U_z$. For each $c\ne a,b$ there is an anchor with trace exactly $\{w\}$ on $N(a)$. The same holds on $N(b)$ by reversing the roles. If a second pair anywhere in $U_z$ has codegree two, it has the same second witness, so all such pairs form one matching.
* The two-element $E_b$ form a star or a triangle, ignoring isolated vertices. Indeed after two intersecting edges any edge avoiding their common end must join the two other ends, and only these three edges can then appear. In the star case with $t$ edges, every $E_c$ omitting the centre must contain all $t$ other ends. In the triangle case every $E_c$ contains at least two of the three vertices. Both assertions use pairwise intersection.
* If no vertex other than $z$ sees all of $U_z$, every pair in $U_z$ has codegree at least three. If all pairs have codegree three and $s\ge5$, the $s-1$ distinct two-element sets at $a$ force a star, giving a universal second witness after all. Thus in the absence of a universal second witness, **each** $a$ has a partner of codegree at least four when $s\ge5$.

The anchor information can also be tested against proposed independent endpoint hits. For the edge $dz$, let $H$ hit either endpoint family in the common exterior. It must meet every anchor. For each $b,c$ as in (2), some $w\in E_b\cap E_c$ satisfies
$$
 H-(N(a)\cup N(w))\ne\varnothing
 \quad\text{or}\quad H\cap E_b\cap E_c\ne\varnothing .
$$
Indeed take $w$ from the forced trace. Any member of $I\cap H$ outside that trace misses both $a$ and $w$. In particular when the intersection is a singleton $w$, a hit contained in $N(a)\cup N(w)$ must include $w$.

## 3. Counting all stars at the same vertex

Let $k=d_J(d)$, $s_z=|U_z|$ and $f=|F_d|=M(q-1)-(k-4)$. The order term uses the preceding gain five. As in the main proof,
$$
 \sum_{z\sim d}s_z\ge 2f-k(q-1),\qquad s_z\le q-k+1. \tag{3}
$$
For $w\in F_d$ set $t_{zw}=|N(w)\cap U_z|$. Every triple counted below needs a witness in this same $F_d$ by (2). Consequently
$$
 \sum_z\binom{s_z}3\le\sum_{z,w}\binom{t_{zw}}3,\qquad
 \sum_z t_{zw}\le d_J(w)-|N(w)\cap N(d)|. \tag{4}
$$
The second inequality uses disjointness of the singleton classes. For each $z$ separately, if $t_{zw}\le h$ for all $w$ with $h\ge2$, then
$$
 (s_z-1)(s_z-2)\le (q-1)(h-1)(h-2)\qquad (s_z\ge3). \tag{5}
$$
Indeed $\sum_w t_{zw}\le s_z(q-1)$ since $z$ is already a neighbour of each member. Apply $6\binom t3\le t(h-1)(h-2)$ to that row of (4).

For example, at $q=13$ and degree seven the order bound $m\ge73$ of the main proof gives $M(12)\ge68$, hence $f\ge65$. The seven classes have total size at least 46 and each has size at most seven. **At least four** have size seven. In each such class some $w\in F_d$ sees at least four members, since $30>12\cdot2$ in (5). A single $w$ can serve at most three such classes by (4). This is a conditional local restriction, with no enumeration of orders. The exact gap gives the order accounting in (3). The construction itself uses only failure of nine.

## 4. Testing hits from different edges at rank $q-1$

There is a joint test at the lower rank even if no two hits are for opposite ends of one edge. Fix $d$ as in �3. Take $k-3$ independent rows $H_i$ in $F_d$ hitting all its $(q-1)$-sets. They may come from different exposures $dz_i$, with $H_i$ outside $N[z_i]$ in that case. Each must pass �2 for **every** $U_z$ at $d$, since the anchors for all those edges are among the sets hit.

Partition the rows into two lists with every row disjoint from every row in the other list. Then on at least one list there is a sublist $B$ of size at least two such that
$$
 \alpha\left(F_d-\bigcup_{i\in B}H_i\right)\ge q-|B|.
$$
Indeed attach one site per row, complete bipartite between the lists. This graph is triangle-free, and its order is
$$
 M(q-1)-(k-4)+(k-3)=M(q-1)+1.
$$
An independent $q$-set uses at least two sites by the cap on $F_d$ and the individual hits. All selected sites belong to the same list. This proves the test without any assumption on how the hits were found.

In particular at degree seven, for any two pairs of hits disjoint across pairs, one pair leaves a $(q-2)$-set avoiding both rows. This bound is exact for the residual cap by either individual hit. Thus if both pairs hit all $(q-2)$-sets by their respective unions, they already contradict the lower-rank order. The extra point in the order calculation is essential for that inference. Neither the existence of four such hits nor their cross-disjointness follows from the matching tests.

## 5. A stronger test after one endpoint hit

Use [README §4](README.md) for an oriented edge $cd$, a hit $H\subseteq T$ of the $d$ family and $K=T-H$. Thus
$$
 |K|=M(q-1)+5-d_J(c)-d_J(d)-|H|.
$$
Recall the three independent additions on rows $N(c),N(d),H\cup\{c\}$ from [108, Endpoints §1](https://github.com/Drefetr/open-math-agents/blob/b21e31e471d1c687c4cdd3a1b88537fe13abcd0d/RamseyRelative/Parallel/108-nine/Endpoints.md). Their addition raises the cap by at most one. Their combined rows have complement $K$.

**Claim.** For every edge $xy$ in $K$, any two distinct vertices $u,v$ in
$$
 (N_K(x)-y)\cup(N_K(y)-x)
$$
have a common neighbour outside $N[x]\cup N[y]$. If they lie on the same side, this neighbour lies outside $K$.

Indeed if their outer rows off $N[x]\cup N[y]$ were disjoint, use them for the six-site expansion of [108, README §§1–2](https://github.com/Drefetr/open-math-agents/blob/b21e31e471d1c687c4cdd3a1b88537fe13abcd0d/RamseyRelative/Parallel/108-nine/README.md) at $xy$. Each row hits the anchors since otherwise its centre and the opposite endpoint could be added. This works with both witnesses on one side too. The identical expansion works after the three additions since $x,y,u,v$ all miss the added triple. Explicitly the endpoint and outer rows are unchanged, and a missed outer row still permits the same two restorations. The expanded graphs have caps $q+1,q+2$ respectively. In the first, deleting the four sites $r,s,u_0,v_0$ of 108 recovers $J$. Join two independent new points each to the three additions and to one respective shore of this square. Taking either excludes the additions and taking both also excludes the square. No triangle is created and the cap is $q+2$ at order $m+9$. Finally any common neighbour in the stated exterior inside $K$ gives a square for same-side witnesses.

For opposite-side witnesses the common neighbour may lie inside $K$ on a pentagon. Thus each three-edge path in $K$ lies on a pentagon in $J$, and needs an outside witness if there is no such pentagon in $K$.

For $x\in K$, let $Y=N_K(x)$ with $r=|Y|\ge3$. For each fixed $u\in Y$ the sets
$$
 B_v=N(u)\cap N(v)-\{x\},\quad v\in Y-\{u\},
$$
form an **antichain** of nonempty subsets of $N(u)-K$. Indeed for each third $y\in Y$ the same-side claim supplies a point of $B_v$ missing $y$. This strengthens the small-trace matching test to all multiplicities on $Y$. In particular if $b=|N(u)-K|$ then
$$
 r-1\le\binom b{\lfloor b/2\rfloor}.
$$
For a direct proof order the $b$ points uniformly. At most one of these sets is an initial segment and each has probability $1/\binom b{|B_v|}$ of being one. Moreover if $B_v=\{p\}$ then $N(p)\cap Y=\{u,v\}$. Thus the codegree-two pairs in $Y$ need distinct external witnesses even across disjoint pairs.

The first unresolved step is to force a failure of (2) or an endpoint hit violating these tests. The common witnesses in §2 may be numerous, and (3) alone need not even force a singleton class of size three at high degree. The full window remains open.

## Verification

The deductions are paper proofs. The new table was found by exploratory SAT search. Only the independent finite verification below enters the proof. No exhaustive search failure or new Lean compilation is claimed. From the repository root run

~~~text
python -B RamseyRelative/Parallel/125-gains/singleton.py
independent [1, 14, 64, 128, 127, 64, 13, 0, 0, 0, 0, 0, 0, 0, 0]
exceptions [('0467', 'dz', True)]
~~~
