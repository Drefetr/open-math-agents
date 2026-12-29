# 61 · Critical edges at a first failure with minimum bare count

**The unrestricted bridge holds through cap 10.** More generally [Rank](Rank.md) bounds the order of every noncolourable restriction of ambient rank 8, 9 or 10 by 25, 35, 42 respectively. In the minimum host below, **at least 14 vertices** are needed to separate two marked components by deleting vertices incident only with bare edges. Section 4 gives additional restrictions at equality.

[Operation at a double edge](Double.md) gives a joint smaller-cap inequality for a connected family of compulsory double spokes. Two sharing a centre and a tip need total cost at least 13, and equality forces many tops in a single intrinsic remainder. [Obstruction](Obstruction.md) shows that all-edge criticality still permits any prescribed number of compulsory tips, even with a sharp two-insertion obstruction under any fixed positive budget of marked erasures. Those examples are below first-failure order.

The general comparison is open. The proofs here are on paper. Section 5 separates the finite checks and previous Lean inputs.

## 1. Optimization and witnesses

For a finite $K_4$-free host, a bare edge is in no triangle and every other edge is marked. Safety forbids bare pairs and triangles. Write $S(G)$ for maximum safe size and $M(C)$ for maximum triangle-free order of independence at most $C$, with $M(0)=0$. For a domain $A$ write $\rho(A)$ for maximum size using safety in **the original host**. Intrinsic safety in $G[A]$ implies ambient safety, since any edge in the set retains its triangle witness in the larger graph. The converse fails on two points of a triangle.

Take the least failing cap $C$, then order $n=M(C)+1$ by restriction. Minimize marked count among all such hosts of cap at most $C$, then **minimize bare count**. There is no further optimization. The cap equals $C$ by smaller-cap comparison. A signing splitting every triangle gives a triangle-free graph by keeping one sign and the bare edges. Its independent sets are safe, so the host cannot be signed. [Rank](Rank.md) gives $C\ge11$. No diameter condition, cut or signing distance is imposed.

For any edge $uv$, erase just that edge and recompute. For a marked edge the first objective falls, even if other edges become bare. A bare erasure changes no triangle and improves the second objective. Hence there is an intrinsically safe $(C+1)$-set $W$ after the erasure. It contains both ends since every lost prohibition contains them. Deleting either end from $W$ leaves an ambient safe $C$-set, also proving that the edited cap is exactly $C+1$.

Put $T=W-\{u,v\}$ and $E(T)=\{x\notin T:T+x\text{ is ambient safe}\}$. The set $T$ is intrinsically safe even in $G-\{u,v\}$, since a support of an edge of $T$ in the edited graph cannot be in $W$. Both endpoints belong to $E(T)$. Two nonadjacent members could be added together, so $E(T)$ is a clique of size at most three. For a bare pair it is exactly $\{u,v\}$. For a marked pair there must be a tip in $T$. More precisely for any safe $(C-1)$-set $T$ and any marked pair $ij$ in $E(T)$, put
$$
 P_{ij}=T\cap N(i)\cap N(j).
$$
Then $P_{ij}$ is nonempty and $T+i+j$ survives erasing $ij$ exactly when both spokes at **every** point of $P_{ij}$ were in at least two triangles. These are all possible new bare pairs in the set.

For three extensions $i,j,k$ the three tip sets are pairwise disjoint by $K_4$-freeness. None can use the third extension. Upon erasing $ij$, $T+k$ survives, $T+i+k$ and $T+j+k$ still contain their old tip triangles, and $T+i$ survives exactly when none of its spokes to $P_{ij}$ turns bare, likewise for $j$. The pair test above therefore applies independently to all three erasures **on the same $T$**. In particular a third extension is impossible for a deletion requiring all tips, since it too would have to be a tip already in $T$.

## 2. Coupling different edges

Call a safe $C$-set a top. On a fixed top $U$ draw a bipartite graph of exchanges from $i\in U$ to $x\notin U$ when $U-i+x$ is a top. Every arc is an original edge, since the obstruction in $U+x$ must contain both $i,x$. The two degrees are at most two for different reasons.

* At $i$ use the clique $E(U-i)$.
* At $x$ each successful removal must be in **every** obstruction in $U+x$. Even one such obstruction gives at most two choices.

The two tops of any deletion witness realize this exchange in opposite directions. For a bare edge or a marked deletion with multiple tips all compulsory, the corresponding arc is isolated at both ends. On the inside use §1, and on the outside use the bare pair or the intersection of the distinct tip triangles. Moreover any matching of arcs with independent outside ends can be performed in every subcombination. A new forbidden set could contain at most one outside end and was excluded by that exchange alone.

Let $p_2(v)$ count incident bare edges and incident marked edges with at least two tips all compulsory. Put $p_1(v)=p_2(v)+t(v)$ where $t(v)$ counts incident edges in exactly one triangle. Counting realized arcs gives at least
$$
 p_i(v)+\left\lceil (d(v)-p_i(v))/2\right\rceil
$$
different tops containing $v$ for $i=1$, and that many missing $v$ for $i=2$. For a singleton-tip edge the witness arc is isolated on the inside by §1. The unique obstruction alone gives only the degree-two bound at its outside end.

When choosing one $T$ for each edge, a repeated $T$ can cover only a subset of a single triangle, and then each of its pairs needs a separate tip in $T$. Thus if $p$ counts all bare and all-tip compulsory edges including singletons, at least $p+\lceil(|E(G)|-p)/3\rceil$ distinct traces are necessary. At a triangle with all three pairs using one trace there are three disjoint nonempty tip sets with all six or more spokes thick. A private witness for one triangle (a bare-free $(C+1)$-set with that sole triangle) is a different condition. [Double §1](Double.md) constrains the entire graph of nonprivate triangles joined along double edges.

## 3. Replacing a vertex with two neighbours simultaneously

For any triple $D$ meeting a marked edge, use $H=G-D$ with intrinsic markings. In this section a top and a near are intrinsically safe in $H$ of sizes $C$ and $C-1$ respectively. A **row** is independent in all of $H$. Call a row a hit if it meets every top of $H$.

The following path replacement is exact for its site graph, by [38 §1][38]. Take two end rows $A,B$ and centre row $X$. Require all three to be hits, $X\cap(A\cup B)=\varnothing$, and $A\cup B$ to meet every near. All new edges are bare. No lost support is reintroduced on $H$ since each row is independent. A safe set can take one site or the two ends, and these are exactly the stated tests. Thus passing them would reduce marks, regardless of the increase in bare edges.

In particular for **any** pair of end hits meeting the near test and **any** hit $X$, one of the following must occur.

* A top meets $A$ only in $X$ or meets $B$ only in $X$.
* A near meets $A\cup B$ only in $X$.

The indicated intersection is nonempty. Otherwise trim both end rows by $X$ and use the path. In the first case the forced intersection is independent, as is the joint intersection in the second. This tests arbitrary overlaps of all three rows.

For a marked $u$ with two neighbours $v,w$ incident only with bare edges, use $D=\{u,v,w\}$ and $A=N_H(v),B=N_H(w)$, meaning the original contacts restricted to $H$. They are hits since either leaf returns on avoidance, and jointly meet the nears since both return together. The bare witnesses at $uv,uw$ already yield two distinct intrinsic nears missing $A,B$ respectively. For example the $uv$ witness excludes $w$ by the bare edge $uw$, and $w$ cannot be the last support of any edge. The test above applies additionally to **every** hit $X$, with no requirement that it come from the old link at $u$. When $A,B$ are disjoint, every hit $X$ disjoint from $A$ must also miss some near jointly with $B$, by using $A$ as centre.

For a marked triangle, the same path test uses its three-point deletion. In testing arbitrary rows with new triangles there is a further exact precaution. Form the proposed graph, reject any $K_4$, and list all its bare pairs and triangles. On the exterior keep as forbidden pairs the edges of $H$ that are bare there **and** are in no proposed row together. For each of the eight choices of selected sites, project each forbidden set whose site part is selected onto its exterior part, including empty projections. The maximum admissible exterior size plus the selected count must be at most $C$ in all eight tests. This follows directly by splitting a candidate set by its site part. It accounts for old pairs losing their last support and for pairs becoming usable again through the new sites. The criterion supplies no unconditional choice of rows.

## 4. Separating marked components

Partition $V(G)=A\sqcup X\sqcup B$ with no $A$–$B$ edge and both $G[A],G[B]$ noncolourable. This includes a separator consisting of vertices incident only with bare edges and leaving marked edges on both sides. In that case a signing on either side would split every triangle touched by its marked edges, a forbidden nonempty partial signing by [37][37]. Write $a=\rho(A)$, $b=\rho(B)$, $m=\min(a,b)$, $j=C-a-b\ge0$, $e_A=M(a)-|A|$ and likewise for $B$. Both ranks are at least eight, and both deficits are nonnegative by smaller-cap comparison. By [60 §1](../60-synthesis/Bridge.md),
$$
 |X|\ge m+2+4j+\lfloor j/3\rfloor+e_A+e_B. \tag{6}
$$
If $j=0$, at each $x\in X$ at least one of $A+x,B+x$ has unchanged ambient rank, since two increases would unite through $x$. Thus $e_A+e_B\ge1$. The set $X$ is nonempty by (6). Combining this with [Rank](Rank.md) gives

| $m$ | 8 | 9 | 10 | at least 11 |
|---:|---:|---:|---:|---:|
| minimum $|X|$ | 20 | 15 | 15 | $m+3$ |

In particular a bare cut vertex between marked components is excluded. At 14 we must have $m=11$, $j=0$, exactly one unit of total deficit and equality in the two-block merge. Name the sides so $e_A=1,e_B=0$, independently of their rank order.

**Tight traces for a bare separator of size 14.** Suppose every incidence at $X$ is bare. Each $A+x$ must have rank $a$, since $B+x$ exceeds $M(b)$ in order. Every row $N_A(x)$ hits all ambient $A$-tops. The set $X$ is independent, since a bare pair $x,y$ would give $A+x+y$ of rank at most $a$ and order $M(a)+1$. Indeed every two $A$-rows meet, since otherwise one could install just that bare pair on $G[A+x+y]$ and use the same bound. Each pair of rows jointly misses an ambient $(a-1)$-set on $A$ since $A+x+y$ must have larger rank. Thus each pair of $B$-rows hits every $B$-top, while a single row misses one.

For $Y\subseteq X$ set
$$
 f_A(Y)=a-\rho(A-N_A(Y)),\qquad f_B(Y)=b-\rho(B-N_B(Y)).
$$
Then $f_A(Y)+f_B(Y)\ge |Y|$ by returning $Y$. For every edge $xu$ to $u\in B$ take a bare deletion witness and let $Y$ be its intersection with $X$. Necessarily $x\in Y$ and $u$ sees no other member of $Y$. Dropping $u$ realizes equality, and dropping $x$ shows
$$
 f_A(Y-x)=f_A(Y),\qquad f_B(Y-x)=f_B(Y)-1.
$$
Indeed the smaller $Y$ frees at least one point on $B$, and the sum can drop by at most one. In particular **every** such witness uses at least two separator points since $f_B(\{x\})=0$. The reversed equalities hold for edges to $A$.

One also needs $\rho(B\cup X)\ge b+2$. Otherwise replace $A$ by an extremal triangle-free graph at rank $a$ minus one vertex, attaching each $x$ to a copy of that deleted vertex's row on this same graph. There is no new triangle. With nonempty selection in $X$ the new $A$ part has size at most $a-1$, and without it the two ranks add to $C$. This reduces marks. Thus some $Y$ of size at least three has $f_B(Y)\le |Y|-2$ and $f_A(Y)\ge2$. For each $x\in Y$ the union $N_A(Y-x)$ must contain an edge. Otherwise it is an independent hit of all intrinsic $a$-sets of $G[A+x]$. Those missing $x$ meet any one row, and those using $x$ miss its row on their $A$ part, so avoiding the union would contradict $f_A(Y)\ge2$. Installing one vertex on that independent row contradicts smaller-cap comparison.

## 5. Handoff, scope and checks

The first unexcluded cap **by this argument** is 11. In [Rank](Rank.md) keep the repeated-contact term in (2) and (3) and bound the simultaneous extensions of an eight-point neighbourhood at slack three. A promising missing estimate is a bound on the number of extensions with very few contacts into that neighbourhood when it also has two or three bare neighbours. In the separator case at 14, use the *same* deficient rank-$a$ block and the critical equalities for all its opposite contacts, together with the three-or-more rows just forced. For double edges use [Double §3](Double.md) before replacing the small remainder by a triangle-free comparison. The first unresolved local step is to exclude the compulsory double at first-failure order or to use these lifts to pay another vertex. The examples do not exclude unrestricted rewiring.

All new theorems in the notes have paper proofs. No Lean modules or endpoint data were changed. The four-point and two-block bounds and the 35-vertex input are used as recorded in [60](../60-synthesis/README.md), including the paper three-step improvement where cited. This work makes no new Lean claim.

The sole finite control is [check.mjs](check.mjs). It checks the explicit cyclic input in [Rank §3](Rank.md) by sum and triple tests for triangles and by independent candidate and ordered-gap enumerations for independent sets. Both root at zero by translation. The arithmetic table in Rank §2 has a separate check by maximizing a relaxed sum over all contact sizes under the local budget. Neither proof uses a search cutoff. I ran the script body in the available JavaScript runtime. With Node, from repository root run

```sh
node RamseyRelative/Parallel/61-critical/check.mjs
```

The independent-set counts at sizes 1 through 11 are `1 34 436 2800 10021 20838 25102 16528 4983 342 0`. The six relaxed error maxima in table order are `0 2 4 2 4 8`. The symbolic family in [Obstruction](Obstruction.md) is proved for all parameters without a finite inference.

**Provenance.** The refreshed source `research/rr-60-synthesis` was `ec36dac83749dea747cebcba658966d24645b8a3`, identical to the reference. The assigned branch did not exist. The executor failed to start, so I used the GitHub connector to create the isolated branch `research/rr-61-critical` directly at that commit. Only `RamseyRelative/Parallel/61-critical/` is added. The pinned earlier inputs are [37, report](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md), [Incidence][37], [old obstruction](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Obstruction.md), [38, report][38] and [Rigidity](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Rigidity.md). With the branch fetched, verify using

```sh
base=ec36dac83749dea747cebcba658966d24645b8a3
tip=origin/research/rr-61-critical
git log --format='%H %P' "$base..$tip"
git diff --check "$base" "$tip"
git diff --name-status "$base" "$tip"
git diff "$base" "$tip"
```

[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md
[38]: https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/README.md
