# Exact deletion and witness neighbourhoods

Use the notation and order assumptions of [the report](README.md). No edge optimisation is needed in this file.

## 1. The minimum loss

Let $D$ be a nonempty safe set of size $j$. For $\Gamma(D)$ we minimise $|X|$ over exterior deletions such that **every intrinsically safe set** of $G[R]$, $R=V\setminus(D\cup X)$, extends by $D$ in $G$.

1. Put in $F$ all exterior bare contacts of $D$ and all exterior tips of edges in $G[D]$. Set $P=V\setminus(D\cup F)$.
2. On $P$ form the union $E$ of the links of the members of $D$. For $e=uv\in E$ put $W_e=P\cap N(u)\cap N(v)$. Require a hit on $\{u,v,w\}$ for each $w\in W_e$.

**Exact criterion.** $X$ works if and only if $F\subseteq X$ and all these triples are hit. The singletons of $R$ force the first condition. For an intact triple the pair $u,v$ is intrinsically safe in $G[R]$ because $w$ witnesses the edge there. Its return fails. Conversely, an intrinsic safe set lifts to the host. A new conflict using two points of $D$ or a bare contact was excluded by $F$. The remaining possibility uses one returned point and a selected edge. That edge would have a witness in $R$, contrary to the triple hits.

This proves necessity as well as the sufficient cover from [37 §6][37]. It gives the following alternative minimisation. For $B\subseteq E$ let $W(B)=\bigcup_{e\in B}W_e$. With $\tau$ denoting vertex cover number,
$$
 \boxed{\Gamma(D)=|F|+\min_{B\subseteq E}
 \big\{|W(B)|+\tau((E\setminus B)[P\setminus W(B)])\big\}.} \tag{3}
$$
Indeed delete the indicated witnesses and the residual cover. Conversely take $B$ to consist of the link edges whose endpoints both survive. All their witnesses are gone. The other erasures outside $F\cup W(B)$ cover the displayed graph. Formula (3) handles an empty witness set for free, shares witnesses across links and lets a deleted witness pay for unrelated edges incident to it. Equivalently use one binary variable per vertex of $P$ and impose $x_u+x_v+x_w\ge1$ on the triples. Any nonnegative weights on triples with load at most one per vertex give a lower bound by their sum plus $|F|$.

For instance in $K_{3,t,t}$ with $t\ge3$, return $j$ points of the first part. There are no forced points and all edges of the other two parts have the same $3-j$ surviving tips. Thus $\Gamma=3-j$ versus $t$ for covering endpoints alone. Keeping any one tip forces the deletion of a whole opposite part. Returning one point in each of two different parts instead forces out the entire third part and that suffices. These are signable controls with safe cap $2t$. The distance in order from $M(2t)+1$ is $M(2t)-2t-2\ge2t-2$ by disjoint edges. The direct checks in [check.py](check.py) test both kinds of return.

For any valid deletion, $S(G[R])\le C-j$. Thus $|G|\le M(C-j)+j+|X|$ and $j+\Gamma(D)\le\Delta_j(C)$ suffices for comparison. At a failure the minimum loss is at least $\Delta_j(C)+1$. The extra one matters throughout.

## 2. Returns in every unsignable domain

Let $G[A]$ have ambient rank at most $r\le C$ and no good signing. Work inside $A$, preserving the original bare labels for ambient returns. Write $d_A(x)=|N(x)\cap A|\le r$ by safety of a neighbourhood. For a marked pair $xy$ in $A$ put
$$
 m_{xy}=|N(x)\cap N(y)\cap A|,\qquad
 F_{x|y}=(N_{\rm marked}(x)\cap A)\setminus N[y],\qquad
 a_{x|y}=\alpha(G[F_{x|y}]).
$$
Membership in $N_{\rm marked}$ uses the ambient host.

Take an edge-minimal unsignable subgraph $Q$ of $G[A]$ with isolates discarded. Put $q=|V(Q)|$, $h_x=d_Q(x)$ and $c_{xy}=|N_Q(x)\cap N_Q(y)|$. The following facts apply without any minimality of $G$.

* Every $c_{xy}\ge2$ on $E(Q)$ since a signing off one edge extends over at most one triangle. Thus $Q$ uses only marked edges. By [77 §1][77] the existing intrinsic theorem gives $\sum_x(h_x-8)\ge16$. In particular there is a vertex with $h_x\ge9$. Also $h_x\ge8$ for every supported vertex by [61 §1][61].
* The incidence matrix of triangles against edges of $Q$ has full column rank. A nonzero real kernel vector would split each touched triangle by its signs. The zero edges form a proper signable subgraph by minimality, providing a completion. Consequently $\sum_{xy\in E(Q)}c_{xy}\ge3|E(Q)|$. This is the rank argument of [37, Incidence][inc] applied directly to $Q$.
* For each ordered $Q$-edge $xy$ there are at least three vertices in $N_Q(x)\setminus N_G[y]$, and $a_{x|y}\ge2$. Indeed in the $Q$-link at $x$ partition the vertices into the neighbours of $y$ in $G$ and the rest. The first class is independent by $K_4$-freeness. The second consists of $y$ and the indicated exterior vertices, with $y$ isolated there. If this class had at most one link edge, sign $Q-x$ by minimality and give the spokes opposite signs on the two classes. Choose the flip to split the exceptional triangle if present. Thus at least two edges are needed on the exterior vertices. They are in a triangle-free host link and include a nonadjacent pair.

**The pair.** Return the endpoints of $xy\in E(Q)$. Delete the endpoints and all their contacts in $A$ except an independent set attaining $a_{x|y}$ and one attaining $a_{y|x}$. This deletes all common tips and all bare contacts. Any ambient-safe set remaining can take both endpoints. The loss is
$$
                d_A(x)+d_A(y)-m_{xy}-a_{x|y}-a_{y|x}. \tag{4}
$$
If some $m_{xy}\ge4$, this is at most $2r-8$. Otherwise $c_{xy}\le m_{xy}\le3$ on every $Q$-edge. The incidence inequality gives $c_{xy}=m_{xy}=3$ everywhere on $Q$. All $Q$-links are cubic and their orders are even. By excess there is an $x$ with $h_x\ge10$. At any of its $Q$-neighbours $y$, at least six of the $Q$-neighbours of $x$ are outside $N_G[y]$. These contain an independent triple, so (4) again costs at most $2r-8$.

**The stars.** Take $I,J$ disjoint with $I\cup J$ independent in $G[N_Q(x)]$. Return $D=\{x\}\cup I$. Delete $(N[x]\cap A)\setminus J$, then for each $i\in I$ take a set $Z_i$ of all its bare neighbours in $A\setminus N[x]$ and a minimum cover on $F_{i|x}$. No $i$ sees $J$. All tips over two returned vertices are already inside the deleted neighbourhood. This leaves an ambient return with loss
$$
 d_A(x)+1-|J|+\left|\bigcup_{i\in I}Z_i\right|
 \ \le\ d_A(x)+1-|J|+\sum_{i\in I}(d_A(i)-1-m_{xi}-a_{i|x}). \tag{5}
$$
The union is the relevant charge even if several leaves force identical deletions. This extends [64, Degrees §1][64] to $Q$ inside any domain, including hosts with weak edges.

If some $m_{xy}\ge4$ on $Q$, use that leaf $y$ and two nonadjacent exterior $Q$-neighbours from the third bullet. For $j=3$ keep one exterior vertex as $J$ and return the other with $x,y$. For $j=4$ return both. The three leaf costs are at most $r-7,r-5,r-5$, giving $3r-12$ and $4r-16$. Otherwise all $Q$-edges have three tips in $A$ as above.

Whenever $m_{xy}\ge3$ on all $Q$-edges, take a vertex with $h_x\ge9$. Nine points in its triangle-free host link contain four independent points by [77 §1][77]. Use $j-1$ as leaves and keep the other $5-j$ as $J$. Each leaf costs at most $r-6$. This gives $3r-13$ and $4r-18$.

All these returns work on **ambient** safe sets of the remainder, so its rank is at most $r-j$. Its intrinsically safe sets still lift there. Smaller-cap comparison on its order proves Theorem A. In particular the argument does not require the edges of $G[A]$ to retain their ambient multiplicities after restriction.

## 3. Moving to larger sets and sharing the covers

For a safe $D$ and $F,P,E$ from §1, choose $B\subseteq E$ once for the whole set. On $P\setminus W(B)$ let $H_i$ consist of the remaining link edges at $i\in D$ outside $B$, with isolated vertices dropped. Choose any maximum independent set of each $H_i$ and let $Z_i$ be its complement there. Write $\eta=\sum_i|Z_i|-|\bigcup_i Z_i|$. At a failure
$$
 |F|+|W(B)|+\sum_{i\in D}(|V(H_i)|-\alpha(H_i))-\eta
                 \ge\Delta_j(C)+1-j. \tag{6}
$$
This follows from (3) for **every simultaneous choice**. One may also optimise the single residual union graph directly. The graphs $H_i$ are triangle-free. In particular a nonnegative margin computed before subtracting $\eta$ is an upper bound for every achievable overlap. These tests apply on the original host even if no side can be signed.

* Take any subset of a neighbourhood, including a common neighbourhood. It is safe because the centre witnesses every internal edge. For common neighbours of an adjacent pair it is independent, so there are no two-point tips. For a subset of $N(x)$ spanning an edge, $x$ itself is a forced tip. Count it just once.
* For a union of stars, first check that their union is safe. In addition to each internal tip set include **all** tips on edges between the stars, even if the stars are vertex-disjoint. Now (6) uses the same $P$ and $W(B)$ across all of them. For the ordered case [Packing §1](Packing.md) gives another construction without testing all the pairs of stars.
* For $D=N_Q(x)$ use the witness of §2 in the whole host. Its size is $h_x$. Write $K_x$ for the left side of (6) with any of these choices. When $h_x\le C/2$, the two-block gain gives $K_x\ge M(h_x)+2\ge37+4(h_x-8)$ by [59][59] and $h_x\ge8$. Thus if all $h_x\le C/2$,
  $$
                       \sum_{x\in Q} K_x\ge37q+64.
  $$
  Each summand uses its own order test. There is no assertion of disjointness across centres. Inside each summand all overlaps are credited. Without the half-cap restriction use (6) itself or any applicable lower bound in [60 §1][60].

[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md
[inc]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md
[59]: https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md
[60]: ../60-synthesis/Bridge.md
[61]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md
[64]: https://github.com/Drefetr/open-math-agents/blob/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick/Degrees.md
[77]: ../77-synthesis/Bridge.md
