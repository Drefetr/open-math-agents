# 89 · Unequal Ramsey merges with fewer anchors

**At rank 11 the extra point holds for all sufficiently large partners, without a gap hypothesis.** Here is an explicit sufficient test. Write $M(r)$ for the maximum order of a finite simple triangle-free graph of independence at most $r$, with $M(0)=0$, and $\Delta_j(r)=M(r)-M(r-j)$, $\Delta=\Delta_1$.

For $11\le b$, put $N=M(b)-40(b+1)$. Then

$$
 \boxed{\quad N\ge13(b+1),\quad N^3>160 b^4(b+1)
 \quad\Longrightarrow\quad M(11+b)\ge M(11)+M(b)+13.\quad} \tag{1}
$$

In particular $b\ge 2^{104}$ suffices. This deliberately coarse explicit cutoff comes from the proof of supply in §6. The graph condition in §4 can also be tested directly. The key is to charge each exposed edge twice. A graph of cap 11 on 47 points gives a credit of 67. If that is insufficient, the order of a rank-11 extremizer itself forces the required extra credit.

Two other tests apply at smaller $b$. The last item gives a general restriction.

* At $a=11$, $\Delta(11)=4$ suffices for **every $b\ge13$**. For $b\ge128$, even $\Delta_2(11)\le9$ suffices. This includes the case $\Delta(11)=5,\ \Delta(10)=4$.
* At $11\le a\le b$, equality in the old merge forces $\Delta_t(a)+\Delta_t(b)\ge9t$ for $1\le t\le a-3$. It forces $\Delta_t(a)\ge5t$ when a specified exposure on the larger input exists. See §2 for the swapped condition and §3 for supply.
* Under the supply test of §6, equality also requires
  $5a\le M(a)\le\lfloor(a^2+3a+\lfloor a/2\rfloor+5)/3\rfloor$
  and every rank-$a$ extremizer has dissociation number at most $a+1$, with equality for a least-edge choice. The numerical interval is empty at 11.

All these are statements about triangle-free graphs alone. The least-failure application is in §7. The strict inequality for every $11\le a\le b$ remains open here.

## 1. One edge gives many exposed edges

Use the following notation. A graph has an $(h,k)$ exposure if some induced subgraph is $hK_2\sqcup kK_1$. Call the isolated vertices anchors. A **row** is the neighbourhood a site has in the retained graph. A witness for an edge $cd$ will use four distinct points $c,d,z,w$ as follows.

In a triangle-free graph $J$ of cap $q$, put $E=J-\{c,d\}$, $L=N(c)-\{d\}$, $D=N(d)-\{c\}$ and $T=V(E)\setminus(L\cup D)$. Require $z,w\in L\cup D$ with disjoint rows $R=N(z)\cap T$, $S=N(w)\cap T$. If an independent selection in $E$ avoids $L,D,R$, insert $z$ and the endpoint of $cd$ not adjacent to $z$. This gains two in $J$. Use $w$ for $S$.

As in [39 §§1–3][39] and [59][59], for $q\ge3$ one may take a least-edge extremizer at cap $q$. Its independence is exactly $q$, since otherwise one could add an isolate. Every edge is critical. Erasing it supplies an independent set of size $q+1$ containing both ends, and thus $q-1$ independent anchors in $T$. Use one edge of a four-cycle and its other two points as witnesses. In the absence of four-cycles choose $c$ of degree at least three and three distinct neighbours $d,z,w$. This degree exists since $M(q)\ge4q-4>5q/2$ by 59, while triangle-free paths and cycles have independence at least two fifths of their order.

**Expansion lemma.** Given any such witnessed edge, for each $t\ge1$ there is a triangle-free $J_t$ of order $|J|+4t$ and cap $q+t$. It replaces $cd$ by $t+1$ exposed edges, preserving any other edges and anchors in an exposure that included $cd$.

Keep $E$ and add $t$ disjoint auxiliary edges $r_j s_j$, $1\le j\le t$, with rows $R,S$. Add $t+1$ disjoint edges $u_i v_i$, $0\le i\le t$. Give $u_i$ row $L_i$ consisting of $L$ and one vertex from each auxiliary edge, namely $s_j$ for $i=j$ and $r_j$ otherwise. Give $v_i$ row $D_i$ consisting of $D$ and the opposite choices. No other edges are added. Rows are independent and adjacent rows are disjoint. The new exposed ends have no contacts into $T$. The auxiliary vertices are outside the claimed exposure.

Consider an independent selection of old points, $s$ auxiliary vertices and $m$ of the new exposed ends. To prove the cap, recover $s+m-t$ points in $J$ whenever positive.

* If $s=0$, at most one is needed and any selected endpoint gives it.
* If $s=1$, a gain of two requires $m=t+1$. The selected auxiliary vertex forces one endpoint orientation at its own index and the opposite at index zero. Thus $L,D$ and at least one of $R,S$ were avoided. Otherwise at most one is needed and $m>0$ if so.
* If $s\ge2$ and all chosen letters are the same (all $r$ or all $s$), no end is available at their indices, so $m\le t+1-s$. If both letters occur, an available end must be at the index of the unique occurrence of one letter. For $s\ge3$ this gives $m\le1$, and for $s=2$ it gives $m\le2$. Again a gain of one when needed comes from a selected end. The only outstanding case is $t=s=m=2$ with mixed letters. Here both orientations occur and both witness rows were avoided.

This proves the lemma. The case $t=1$ is the expansion in [65 §2][65].

## 2. Coupling arbitrarily many copies with partial matching

**Lemma for reuse.** Let $P$ be triangle-free of cap $p$ with a $(t+1,k)$ exposure. Let $J$ be triangle-free of cap $q$ with a witnessed edge and $k$ independent anchors in $T$. For $t\ge1$ there is a triangle-free graph of cap $p+q+t$ and order

$$
 |P|+|J|+k+6t+2. \tag{2}
$$

In particular for $t=1$, any $q\ge3$ and $0\le k\le q-1$ give the requested $|P|+M(q)+k+8$ at cap $p+q+1$. No edge of $P$ need be critical.

Remove the $t+1$ exposed edges with their ends in $P$ and the $u_i,v_i$ in $J_t$. Write $A_i,B_i$ for the endpoint rows on the retained left graph. The right retained graph includes **all** auxiliary edges. Match the $k$ anchors $x_\ell,y_\ell$ in the retained graphs. Join each pair and introduce independent points $f_\ell$ with rows $N(x_\ell)\cup N(y_\ell)$ taken before the joining. In particular these rows include the contacts of $y_\ell$ with the auxiliary vertices. Only matched indices enter $X_W=\{x_\ell:y_\ell\in W\}$. Unused anchors stay as ordinary old vertices, with no new matching edge, refill point or redirect.

For every $i$ install the six sites of [65 §3][65] with the following rows. The last column lists neighbours in the same copy. No site meets a refill point.

| Site | Left | Right | Neighbours |
|---|---|---|---|
| 0 | $A_i$ | $R$ | 125 |
| 1 | $B_i$ | $S$ | 034 |
| 2 | $X_S$ | $L_i$ | 03 |
| 3 | $X_R$ | $D_i$ | 12 |
| 4 | $A_i$ | $L_i$ | 15 |
| 5 | $B_i$ | $D_i$ | 04 |

For **every** $i<j$, add the following four edges, with the first end in copy $i$ and the second in $j$.

$$
 (0,3),\quad(1,2),\quad(2,0),\quad(3,1).
$$

The matching and the refill points are triangle-free by anchor independence. Each site row is independent since on at least one side it contains no matched anchor. Adjacent rows in a copy are disjoint by $A_i\cap B_i=L_i\cap D_i=R\cap S=\varnothing$, the separation of $R,S$ from $L_i,D_i$, and anchor avoidance of endpoint rows. Across copies the left test is always an endpoint row against anchors, the right test a witness row against an endpoint row. Within each copy the sites are bipartite. Two copies have only a matching between them. A triangle on three copies would use only cross edges, which run between types $\{0,1\}$ and $\{2,3\}$.

**Counting in $P\sqcup J_t$.** Set the selected sites aside. Replace each selected $f_\ell$ by $x_\ell$ if absent and by $y_\ell$ otherwise, forgetting the matching. At least one is absent. Their original neighbours were excluded and simultaneous replacements are independent. No missed endpoint row becomes occupied.

A singleton site allows one endpoint to be restored. An independent pair allows one on each side, since the sites with no left endpoint entry are adjacent and the same holds on the right. The only independent triples are $034,125$ and there is no larger selection in a copy, by the six-cycle. The cross matching rules out all four combinations of triples in two copies. With no triple, restore the endpoints just counted in each copy independently.

For $034$ at $i$, the old selection avoided $A_i,L_i,D_i,R,X_R$. In particular **no** auxiliary vertex was selected. A matched $y_\ell\in R$ cannot be reintroduced, since $X_R$ was excluded by site 3 and the refill uses $x_\ell$. Unmatched points of $R$ were excluded by site 0 and never refilled. Restore the left endpoint with row $A_i$, and on the right take $r_1$ and one compatible end of **every** $u_j v_j$. This covers the extra unit and all possible right requests since $L,D$ were missed. Restore any left requests in other copies. For $125$ use $B_i,S,X_S,s_1$ instead. This proves the cap. Relative to $P\sqcup J_t$ we lose four and add six vertices per copy, and add $k$ refill points, giving (2).

### Consequences at old equality

Let $11\le a\le b$ and assume $M(a+b)=M(a)+M(b)+a+1$. The lower bound in this equality is [59's two-block theorem][59].

1. For $1\le t\le a-3$ take $P$ to be the expansion of a least-edge extremizer at rank $b-t$ and $J$ a least-edge extremizer at $a-t$ with edge and witnesses chosen as in §1, using $k=a-t-1$. Then
   $$
   M(a+b)\ge M(a-t)+M(b-t)+a+9t+1,
   \qquad \Delta_t(a)+\Delta_t(b)\ge9t.
   $$
2. If a rank-$b$ extremizer already has a $(t+1,a-t-1)$ exposure, use it directly for $P$. This gives
   $$
   M(a+b)\ge M(b)+M(a-t)+a+5t+1,
   \qquad \Delta_t(a)\ge5t.
   $$
3. If a rank-$a$ extremizer has the same exposure, use $q=b-t$ and the same $k$. Thus $\Delta_t(b)\ge5t$. In particular either gap four pays when the **other** extremizer has two exposed edges and $a-2$ clear anchors. The proof for a gap of four at the larger rank still needs the exposure at the smaller one.

The last two thresholds can also be used without the equality assumption. A shortfall of one in either displayed necessary gap already gives the strict merge.

## 3. Finding the exposure

Take a least-edge rank-$b$ extremizer, of order $n=M(b)$. For any edge $xy$, write $D=d(x)+d(y)$ and take $b-1$ critical anchors $I$ from §1. There are $D-2$ other points in the two endpoint rows and $n+1-b-D$ further points outside $I$ and the ends. All those points see $I$, since each misses at least one endpoint that can be taken with $I$. Put $m=b-k\ge2$. If one of the further points sees at most $m-1$ anchors, match it to one of them and retain at least $(b-1)-(m-1)=k$ unaffected anchors. For $k=a-2$ the cutoff is exactly $b-a+1$.

If this fails, summing contacts with $I$ and using neighbourhood independence gives
$$
 (D-2)+m(n+1-b-D)\le b(b-1).
$$
The left side is minimized at $D=2b$ in the allowed degree interval. Therefore
$$
 \boxed{(M(b)-3b+1)(b-a+2)>(b-1)(b-2)} \tag{3}
$$
suffices at **every** critical edge. For $a=11$, [59's credit][credit] gives $M(16)\ge35+44=79$ and hence $M(b)\ge4b+15$ for $b\ge16$. The margin in (3) is at least $(b+16)(b-9)-(b-1)(b-2)=10b-146$.

**A stronger test somewhere in the graph.** Suppose there is no $(2,k)$ exposure anywhere. In the row $N(x)-\{y\}$ put $U_z=N(z)\cap I$. For any subfamily of row vertices the union of their $U_z$ has size at least the subfamily size. Otherwise take those vertices, $y$ and the untouched anchors. Let $s=\lfloor m/2\rfloor$. The sets $U_z$ of size at most $s$ are nested. Indeed two incomparable such sets have two exclusive representatives, giving disjoint induced edges since the row is independent. Take $y$ and the anchors outside their union as at least $b-2s\ge k$ clear anchors.

Consequently for $j\le s$ at most $j$ row vertices have $|U_z|\le j$, by applying the union bound to the largest such set and its subfamily. A row of length $l$ contributes at least $(s+1)l-s(s+1)/2$. Apply this to both rows. Since $s+1\le m$, substitution of $D=2b$ again minimizes the lower bound. We have proved sufficiency of
$$
 m(n+1-3b)+2s(b-1)-s(s+1)>(b-1)(b-2). \tag{4}
$$

For $k=9$ this reaches $b=13$. Use the circulant on $\mathbb Z/63$ with steps $\pm1,\pm3,\pm9,\pm15,\pm20,\pm22$. The steps are sum-free and the independence number is 13 by the two finite checks in §8. Thus $M(b)\ge63+4(b-13)$ for $b\ge13$. At $b=13,14,15$ the margins in (4) are respectively $10,20,52$. For all larger $b$ use (3).

**Several edges.** For $k\ge1$ the simple sufficient condition $M(b)>2hb+M(k-1)$ supplies an $(h,k)$ exposure. Delete the closed neighbourhoods of an edge at each step. Each costs at most $2b$ by triangle freedom, and just before each choice more than $b$ points remain, so an edge exists. After the last deletion use the defining property of $M(k-1)$.

For example $h=3,k=8$ works for $b\ge128$. Repeated doubling in 59 gives lower bounds $79,175,383,831$ at $16,32,64,128$. Write $b=128+16u+8v+w$ with $0\le v\le1,\ 0\le w<8$. Additional merges give
$$
 M(b)\ge831+96u+44v+4w\ge6b+45.
$$
Here $M(7)\le35$ follows by deleting a closed neighbourhood at each rank, costing at most $r+1$ at rank $r$. Now use §2 with $t=2$.

## 4. Simultaneous restoration without a rank increase

Write $\psi(Q)$ for the dissociation number, the largest size of a vertex set inducing maximum degree at most one.

**Lemma for reuse.** Let $Q,P$ be triangle-free of caps $a,b$. Suppose $Q$ has an $(h,k)$ exposure. In $P$ suppose there are $h$ pairwise disjoint, mutually anticomplete four-point sets, each giving a witnessed edge as in §1, and $k$ independent points outside and anticomplete to all these sets. Test each witness on the **whole** graph $P$. Then
$$
 M(a+b)\ge |P|+|Q|+2h+k. \tag{5}
$$

Remove the exposed ends in $Q$ and the $h$ witnessed edge ends in $P$, retaining the witnesses. Match the two anchor lists as in §2, taking $Q$ on the left. For each edge install one six-site copy, with its own $L_i,D_i,R_i,S_i$ from $P$ restricted to the retained graph. The $X$ rows are empty, since the right anchors miss both witnesses. Use **no** cross edges between copies.

Triangle freedom and the single and pair restorations are as in §2. For each triple take its left endpoint, and on the right use the witness and the endpoint not adjacent to it, as in §1. The witness is itself excluded by the missed endpoint rows and has no old selected neighbour, even after refill. Different restorations are compatible by the induced matching on the left and mutual anticompleteness on the right. Thus all triples can be paid simultaneously. Each copy nets two vertices and each match one. This proves (5), including the cases of an empty matching or no edges.

## 5. Why rank 11 works

**Dissociation bound.** Let $Q$ be triangle-free of order $n$ and independence number $a\ge3$. If $\psi(Q)\le a+1$, then
$$
 3n\le a^2+3a+\lfloor a/2\rfloor+5. \tag{6}
$$

Fix a maximum independent set $I$. Every outsider has a nonempty support in $I$, its set of neighbours there. Let $c_j$ count outsiders of support size $j$. Outsiders with singleton supports have distinct neighbours, since two sharing a neighbour would be independent and could replace it. They form a clique, since two nonadjacent ones together with $I$ would give a dissociation set of size $a+2$. Thus $c_1\le2$.

Use the size-two supports as edges of a multigraph on $I$.

* The underlying simple graph has maximum degree two. Three different pairs at $p$ give three outsiders all adjacent to $p$, hence independent. Delete $p$ from $I$ and insert all three, leaving maximum degree one on $a+2$ points.
* Multiplicity is at most two, since three copies would replace two points by three independent ones. Doubled pairs form a matching, since two meeting pairs with multiplicity two give four independent outsiders replacing three points.
* At a singleton contact $p$, at most one size-two support uses $p$, counting multiplicity. Two different such pairs and the singleton again permit three insertions after deleting $p$. Two equal pairs and the singleton replace two points by three independent ones.

For $s=c_1$, the simple edge count is therefore at most $\lfloor(2a-s)/2\rfloor$, and at most $\lfloor(a-s)/2\rfloor$ can be doubled. In all three cases
$$
 2c_1+c_2\le a+\lfloor a/2\rfloor+2.
$$
Thus the degree sum over $I$ is at least $3(n-a)-a-\lfloor a/2\rfloor-2$. If every degree is at most $a-1$, comparison with $a(a-1)$ gives (6) with 2 in place of 5. Otherwise a vertex $v$ has degree $a$ by neighbourhood independence. Take $I=N(v)$. The contribution of $v$ improves the lower bound by $a-3$, and the upper bound is $a^2$. This proves (6).

**The other input when the order is small.** In the [35-vertex rank-eight circulant of 59][credit], use differences $\pm8,\pm12,\pm14,\pm17$. The following seven edges induce a matching, directly by differences.
$$
 (0,14),\ (34,20),\ (4,25),\ (5,19),\ (9,30),\ (24,10),\ (29,15).
$$
On $cd=(0,14)$ take $z=8,w=22$. These complete a four-cycle $0,8,22,14,0$, so their outer rows are disjoint in the original graph. Apply §1 with $t=a-8$ for $a>8$, using the original graph at $a=8$. The new exposed edges avoid the twelve old ends that were kept. This gives a graph of order $35+4(a-8)$ and cap $a$ with an $(a-1,0)$ exposure. At $a=11$ it has 47 points and ten exposed edges.

Suppose $P$ is an extremizer of rank $b$ with $a-1$ witnessed edges and $a+2$ spare anchors as in §4. Any subset of the edges and any subset of the anchors still suffice for the corresponding application of (5). We obtain
$$
 M(a+b)\ge M(b)+6a+1\qquad(a\ge8). \tag{7}
$$
If some rank-$a$ extremizer has $\psi\ge a+2$, take exactly $a+2$ points inducing maximum degree at most one. They give $2h+k=a+2$, $h\le a-1$. Applying (5) to this extremizer gives the desired strict merge directly. If all have $\psi\le a+1$, (6) applies. For a least-edge extremizer the opposite bound $\psi\ge a+1$ follows from the endpoints of any critical edge together with the $a-1$ anchors of §1.

At $a=11$, (6) gives $3M(11)\le164$, hence $M(11)\le54$. Then (7) gives $M(b)+67\ge M(b)+M(11)+13$. This dichotomy does not assume an externally tabulated Ramsey value.

## 6. Supply in a sufficiently large extremizer

Take $a\ge8,\ b\ge a,\ H=a-1$ and $N=M(b)-4H(b+1)$. It suffices that
$$
 N\ge(a+2)(b+1),\qquad N^3>16H b^4(b+1). \tag{8}
$$

Let $P$ be any extremizer at rank $b$. Every degree is at most $b$. Repeatedly choose a witnessed edge with its two witnesses among the still available vertices and discard all four closed neighbourhoods from availability. At most $4H(b+1)$ vertices are discarded in total. These discards are for **choosing** the sets only. In (5) the graph used is still $P$.

Write $F$ for the graph on the available vertices, $n=|F|\ge N$, and $X$ for the discarded vertices. A four-cycle in $F$ immediately works since adjacent witnesses have no common neighbour anywhere in $P$. Otherwise pairs of neighbours of a common centre in $F$ occur at only one centre in $F$. Count these unordered pairs at centres of degree at least three. The average degree $\bar d$ of $F$ is at least $n/b-1$, by taking vertices earlier than all their neighbours in a random ordering and using $\sum_v 1/(1+d_v)\ge n/(1+\bar d)$. The pair count is at least
$$
 \tfrac12\sum_v (d_v-2)_+^2\ge n(\bar d-2)^2/2\ge n^3/(8b^2),
$$
since $n\ge6b$. At most $|X|\binom b2\le2H(b+1)b^2$ pairs can have a common neighbour in $X$. By (8) there is a pair $z,w$ with no common neighbour in $P$ other than its centre $c$. Choose a third available neighbour $d$ of $c$. This gives exactly the disjoint outer rows required in §1, even after reinstating every discarded vertex. After $H$ choices at least $N$ points remain, so greedy selection gives $a+2$ independent anchors there. This proves the supply assertion and hence (1).

### An explicit asymptotic estimate

Here is a self-contained local lemma argument so that eventual supply does not depend on an asymptotic Ramsey citation. Let $b\ge4$, $m=\lfloor b/(128\log b)\rfloor$ with natural logarithm, and suppose $m^2\ge b$. In the independent-edge random graph on $m^2$ points put $p=1/(8m)$. Use bad events for triangles and independent $b$-sets, with weights
$$
 x=2p^3=1/(256m^3),\qquad y=\exp(-b^2/(32m)).
$$
Declare events neighbours when their edge-variable sets intersect. An event is independent of the entire collection of its non-neighbours. The sum of the weights of **all** independent-set events is at most
$$
 \exp(2b\log m-b^2/(32m))\le b^{-2b}\le1/16.
$$
Each triangle has at most $3m^2$ triangle neighbours. The product of one minus the neighbouring weights is at least $1-3/(256m)-1/16\ge1/2$, enough for probability $x/2$. An independent-set event has at most $b^2m^2/2$ triangle neighbours. Using $\log(1-u)\ge-2u$ for $0\le u\le1/2$, the product is at least $\exp(-b^2/(256m)-1/8)$. The event probability is at most
$$
 \exp(-b(b-1)/(16m))\le y\exp(-b^2/(256m)-1/8),
$$
using $b\ge4$ and $b^2/m\ge32$.

For completeness, whenever each event has probability at most its weight times the corresponding product, its probability conditioned on avoiding any collection of other events is at most its weight. Induct on the size of the conditioning collection. First condition on avoidance of the non-neighbours, leaving the event probability unchanged. Conditioning further on avoidance of the neighbours increases the bound by at most the reciprocal of their product, by the chain rule and the induction hypothesis. The same chain rule ensures positive probability for the conditioning at every step, since weights are below one. Thus all events can be avoided together and $M(b)\ge m^2$.

This proves (8) eventually for every fixed $a$. Explicitly at $a=11$, for $b\ge2^{104}$ the increasing function $b/(256\log b)^6$ exceeds $2^{14}$, by $256\log(2^{104})<2^{15}$. In particular $m\ge b/(256\log b)$ and $m^2\ge 1000b$. Then $N\ge m^2/2\ge13(b+1)$ and $N^3\ge b^6/(8(256\log b)^6)>160b^4(b+1)$.

## 7. Consequence for the fourteen-cut and hand-off to 94

Here alone assume the setting of [77, Bridge §4](../77-synthesis/Bridge.md). The host is finite and $K_4$-free, at least failing cap $C$ and order $M(C)+1$. Safety excludes bare edges and triangles, shore ranks use ambient markings, and all smaller caps have the order comparison. Take two anticomplete unsignable shores separated by fourteen vertices with bare incidences. Use the deductions there, including the small-rank work of [61][61]. Preserve the names $A,B$ for the deficient and full shore. Sort only their ranks for the merge, writing $11$ and $b\ge11$. Then
$$
 C=11+b,\qquad M(C)=M(11)+M(b)+12.
$$
Indeed the two shore orders sum to $M(11)+M(b)-1$. Every strict gain proved here contradicts this equality. No particular signing, edge or top of a shore is transferred to a Ramsey graph.

**Additional host restriction.** [Shore.md](Shore.md) proves that an unsignable domain of ambient rank at most 11 has order at most 54. Apply it to the rank-11 shore if full, or to that shore enlarged by one separator point if deficient, as permitted by 77 §4. In either case $M(11)\le54$. Thus for this cut one needs only the ten-edge alternative of §5. This argument is independent of the order inequality (1).

**For 94.** Exclude the cut under (1), in particular at $b\ge2^{104}$. In the remainder impose the §2 tests for $1\le t\le8$, including $\Delta(11)\ge5$ if $b\ge13$ and $\Delta_2(11)\ge10$ if $b\ge128$. A gap four at $b$ rules out any $(2,9)$ exposure in a rank-11 extremizer. The row-conflict bound in 77 still refers to the deficient shore in its original orientation. The new comparisons use no hypothesis about whether that shore has the smaller rank.

**First open implication.** For smaller $b$, can an extremizer at $b$ supply just the restorations of §4 for the relevant case of §5 in the pure Ramsey problem? For $M(11)\le54$ it suffices to supply ten witnessed edges with no anchors, and for $M(11)\ge55$ at most six edges and the remaining singletons of a 13-point set suffice. The pair count in §6 may lose too much to previously discarded neighbourhoods. A failure of that sufficient test gives no upper bound on $M$. Above rank 11 the interval after (6) and (7) can also be nonempty. Neither the general strict inequality nor the unrestricted host comparison follows here.

## 8. Proof status and reproduction

**Paper proofs.** Sections 1–7 are graph arguments, with the 63-point finite input used only to extend the four-gap range below 16. The rank-11 threshold proof uses [59's checked 35-point graph][credit] and the explicit seven-edge list. In particular it does not need the 63-point test, a five-point consecutive gap or a host hypothesis.

**Finite controls.** [check.py](check.py) constructs the three specified graphs, checks triangle freedom and the induced matchings, and verifies the independence caps by two methods. One branches on including or excluding the largest vertex with memoized bit masks. The other extends increasing lists using sets, fixing zero by translation only for the two circulants. It also checks all two-copy subsets, triangles across three copies, the auxiliary choices up to $t=9$ and five actual coupled graphs. For these examples start with two eight-cycles with antipodal chords, use $cd=01,z=4,w=5$, expand the left input first, and use the indicated subsets of anchors $3,6$. The one-match case pairs $3$ with $6$. One more control checks simultaneous triples for §4 with two octagons with antipodal chords, linked through an anchor. The script also recomputes the integer table in [Shore.md](Shore.md).

**Lean.** [Exposure.lean](Exposure.lean) imports the pinned 59 development through `Strengthened`. In `Erdos151.RamseyRelative.Gap`, `no_exposure89` proves the degree-dependent incidence bound. `second_edge89` proves the sufficient criterion for a specified edge with critical anchors. `exposed_maximum89` produces a critical extremizer satisfying the exposure, and `nine_anchors89` gives `16 ≤ b → exposedMaximum89 b 9`. These quantify over actual graphs. The new coupled merge, stronger nested-row test, dissociation lemma and large-rank result are outside this Lean endpoint.

Run from the repository root with Python 3, Git, Bash, GNU patch and coreutils, and native Lean 4.33.1 (release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) including leanchecker. The script uses the five historical commit objects named at its top. Fetch missing ones first if needed.

~~~bash
d=RamseyRelative/Parallel/89-unequal
python3 -B "$d/check.py"
bash "$d/replay.sh"
~~~

Expected finite output follows.

~~~text
two checks each: (63,13), (35,8), (47,11), induced edges 7 -> 10
exposure 13 margin 10
exposure 14 margin 20
exposure 15 margin 52
two copies [1, 12, 48, 80, 56, 12]
auxiliary choices t=1..9 OK
shore table verified, maximum 326
simultaneous triples, order 27 alpha 10
coupled 1 0 order 28 alpha 8
coupled 1 1 order 29 alpha 8
coupled 1 2 order 30 alpha 8
coupled 2 1 order 39 alpha 10
coupled 3 0 order 48 alpha 12
~~~

[replay.sh](replay.sh) reconstructs the inputs in a temporary directory, verifies 37 credit source hashes, compiles 38 modules with warnings as errors, audits all four theorem signatures and dependencies and checks the new module with both ordinary and fresh kernel replay. The clean run passed. The four dependency lists contain only `propext`, `Classical.choice` and `Quot.sound`.

**Provenance.** Source `research/rr-77-synthesis` refreshed at [2769369847204c86047042aa5c5c99864268f210](https://github.com/Drefetr/open-math-agents/commit/2769369847204c86047042aa5c5c99864268f210), identical to the requested base. No later source changes were incorporated. The GitHub connector verified the published reference and absence of `research/rr-89-unequal`. An isolated sparse checkout at that commit used cached Git objects. Earlier papers and 65's control were read at the following pins.

[39]: https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md
[59]: https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Merge.md
[credit]: https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md
[61]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md
[65]: https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md

[39 Balanced][39] · [59 Merge][59] · [59 Credit][credit] · [61 Rank][61] · [65 paper][65] · [65 control](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/check.js)
