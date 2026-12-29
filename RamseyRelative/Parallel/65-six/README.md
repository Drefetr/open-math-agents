# 65 · Six crossing constraints without a signing assumption

**The comparison holds throughout the $\delta=4$ case.** The proof improves the order of the balanced merge by one at exactly the rank where it is needed. It also resolves part of $\delta>4$. Independently, **two or more listed triangles suffice**, as does a single triangle doubled on the cost-four side. The unrestricted six-constraint theorem remains open.

## 1. Statement and reduction

Let $G$ be a finite simple $K_4$-free graph. A bare edge is in no triangle. A safe set contains neither a bare edge nor a triangle. Let $S$ denote maximum safe size, and $M(r)$ the maximum triangle-free order at independence at most $r$. Assume $S(G)\le C$ and the order comparison $|H|\le M(t)$ for every $K_4$-free $H$ with $S(H)\le t<C$. Partition $G$ into $U,V$ and $s$ other vertices. Assume the following.

* The ambient safe ranks of $U,V$ are $a,b\ge2$, with $a+b=C+1$ and $s\le\min(a,b)-2$.
* Six listed bare pairs or triangles in $U\cup V$ each meet both blocks. Every union of a maximum from each block contains at least one listed constraint. There may be other constraints.

**Theorem.** If $|G|>M(C)$, interchange the blocks if necessary. Put $p=a-1$, $m=M(p)$. All the following are necessary.

1. $a=b\ge8$, $C=2p+1$, $|U|=m+3$, $|V|=m+4=M(p+1)$, $s=p-1$ and
   $$
   |G|=2m+p+6=M(2p+1)+1,\qquad M(2p)=2m+p+1.
   $$
2. $\delta=M(p)-M(p-1)\ge5$. In **every** triangle-free extremizer at $p$, for **every** maximum independent set, at most two outside vertices have exactly one neighbour in the set. If two, they are adjacent.
3. In every triangle-free extremizer at $p$, on every edge admitting $p-1$ independent anchors outside the two endpoint neighbourhoods, the four witnesses in §4 are impossible. In particular **every triangle-free extremizer at $p$ contains a four-cycle**. Also any two of those anchors have a common neighbour (§5).
4. All six parts in $V$ are singletons. At most one part in $U$ has size two. The seven-vertex case has just the two forms in §6.

Here an extremizer at $p$ has order $M(p)$ and independence at most $p$, hence exactly $p$ by adding an isolate otherwise. No edge optimization on $G$ or either block is assumed. All changes of vertices and edges are allowed.

**Inputs.** Use [52 §§1–4](https://github.com/Drefetr/open-math-agents/blob/3f8d148c3f4202e87a932a8b3094289f618b26af/RamseyRelative/Parallel/52-six/README.md) and [60, Bridge §5](../60-synthesis/Bridge.md) for item 1 and the trace reduction. In brief, on each side put $c=|\text{block}|-M(\text{rank}-1)$. Deleting a hit of all maxima bounds $c$ by the vertex hitting number, in turn at most the index hitting number of the traces of **whole** parts. The two index hitting numbers sum to at most seven by cross-intersection. The [two-block bound of 59](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Merge.md) forces equality throughout in a failure. The two costs are three on $U$ and four on $V$. The six constraints are vertex-disjoint. Every $U$ maximum uses at least four parts and every $V$ maximum at least three, with every minimum trace occurring. The independent triple attachment on $U$ in 52 forces equal ranks. The merge at $(p,p)$ followed by the four-point step reaches $|G|-1$, so **both** intervening order bounds are equalities. The merge at $(p,p+1)$ forces $M(p+1)=m+4$.

By 52 neither block can have a good signing even after one deletion. The small-rank signing lemma of [39, Interface §2](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Interface.md) applies to either induced block of intrinsic rank at most seven. This gives $a\ge8$. Intrinsic safety on restrictions implies ambient safety because a selected edge retains a triangle witness in the ambient graph. The reverse implication is never needed.

Sections 2–5 use only triangle-free graphs chosen afresh. Section 6 returns to actual blocks, recomputing markings. The proofs do not transfer traces through the smaller-cap order comparison.

## 2. Edge exposure and a six-vertex replacement

We recall the ingredients of [39, Balanced §§1–3](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md). A row means the neighbours specified in the retained graph.

In a triangle-free graph $J$ of cap $q$, expose an edge $cd$. In $E=J-\{c,d\}$ write $L=N_J(c)-\{d\}$, $D=N_J(d)-\{c\}$ and $T=V(E)\setminus(L\cup D)$. For $z\in L\cup D$ put $R(z)=N_E(z)\cap T$. If an independent old selection avoids $L,D,R(z)$, add $z$ and the endpoint not adjacent to $z$. This gains two in $J$.

For $q\ge3$, take a **least-edge** triangle-free extremizer at $q$. Every edge has $q-1$ independent anchors in $T$, since erasing it gives an independent $(q+1)$-set containing both ends. Some edge has two witnesses $z,w\in L\cup D$ with $R=R(z)$ and $S=R(w)$ disjoint. Use the other two vertices on a four-cycle, or in its absence choose $c$ of degree at least three and two other neighbours. Such a degree exists by $M(q)\ge4q-4>5q/2$ and the path and cycle bound. The lower estimate follows from the eight-cycle with antipodes joined and the four-point step.

Form $J^+$ by retaining $E$ and adding adjacent $r,s$ with rows $R,S$. Add two disjoint edges $u_0v_0,u_1v_1$ with these rows on $E+r+s$.

| $i$ | $u_i$ row $L_i$ | $v_i$ row $D_i$ |
|---|---|---|
| 0 | $L\cup\{r\}$ | $D\cup\{s\}$ |
| 1 | $L\cup\{s\}$ | $D\cup\{r\}$ |

There are no other new edges. Each row is independent and adjacent rows are disjoint, so the output is triangle-free. Among the six sites one can select at most three. Any two selected sites miss at least one endpoint row in $E$, hence recover one endpoint. Three require $r,v_0,u_1$ or $s,u_0,v_1$ and recover two by the preceding witness rule. Thus $|J^+|=|J|+4$ and $\alpha(J^+)\le q+1$. The two disjoint edges are induced together and every old anchor misses all four ends.

**Matching rule.** For independent anchor lists $x_i,y_i$ in disjoint triangle-free graphs, join $x_i y_i$ and add independent $f_i$ with rows $N(x_i)\cup N(y_i)$ taken before joining. No anchor is in any such row. This is triangle-free. When counting in the original disjoint union, replace each selected $f_i$ with either unused mate, forgetting the matching. The two mates cannot both be selected, and all replacements are compatible with the old selections and each other. Additional sites below never see an $f_i$ and are set aside during this operation.

## 3. Using two induced edges in the first input

**Lemma.** Let $P$ be triangle-free of cap $p\ge2$. Suppose it has two edges $a_0b_0,a_1b_1$ inducing just those two edges, and $p-2$ independent anchors adjacent to none of their four ends, outside the edges. Then for $q\ge3$, $q\ge p-1$,
$$
\boxed{M(p+q+1)\ \ge\ |P|+M(q)+p+6.} \tag{1}
$$

Choose $J$ of order $M(q)$ as in §2 and use $J^+$ for counting. Remove all four specified ends in $P$ and all four $u_i,v_i$ in $J^+$. Denote the rows of $a_i,b_i$ on the retained part of $P$ by $A_i,B_i$. Match the $p-2$ anchors $x_j$ there to $p-2$ old anchors $y_j$ in $T$. In particular the neighbourhoods used for $f_j$ include the contacts to $r,s$. Put $X_W=\{x_j:y_j\in W\}$.

Install **two** copies of the following six sites, indexed by $i=0,1$. Each copy has its own subscripted rows. The redirects $X_R,X_S$ are shared.

| Site | Row on the left | Row on the right | Neighbours in its copy |
|---|---|---|---|
| 0 | $A_i$ | $R$ | 125 |
| 1 | $B_i$ | $S$ | 034 |
| 2 | $X_S$ | $L_i$ | 03 |
| 3 | $X_R$ | $D_i$ | 12 |
| 4 | $A_i$ | $L_i$ | 15 |
| 5 | $B_i$ | $D_i$ | 04 |

Across the copies add exactly this matching, writing the site in copy 0 first.

$$
(0,3),\quad (1,2),\quad (2,0),\quad (3,1). \tag{2}
$$

Every row is independent, since a row containing anchors on one side avoids them on the other. Within a copy, adjacent rows are disjoint by $A_i\cap B_i=L_i\cap D_i=R\cap S=\varnothing$, with the anchors avoiding endpoint rows and $R,S$ avoiding $L_i,D_i$. For (2), on the left it is always an endpoint row against anchors and on the right an outer row against an endpoint row. The sites in a copy induce a six-cycle with one chord, with independent shores $034,125$. The matching cannot make a triangle across copies. This proves triangle freedom.

**Restoration.** In either copy an independent singleton can recover an endpoint in at least one of $P,J^+$. An independent pair can recover one in each, since sites missing a left endpoint row are $2,3$ and sites missing a right endpoint row are $0,1$, both adjacent pairs. A triple must be $034$ or $125$. The four edges (2) forbid the ordered triple choices $(034,034),(125,125),(125,034),(034,125)$ respectively. This permits one common choice of the replacements for the $f_j$.

* With no triple, refill arbitrarily. The endpoint rows remain missed wherever required. Restore the requested endpoints, at most one on each edge, independently for the two copies.
* With $034$ in copy $i$, the old selections avoid $A_i,L,D,r,s,R,X_R$. For $y_j\in R$ refill a selected $f_j$ by $x_j$, which was excluded. Use any unused mate otherwise. The right selection still misses $R$. Restore $a_i$ in $P$. On the right insert **all three** $r,v_0,u_1$ if the other copy needs a right endpoint, and otherwise just $r$ and the member of $\{v_0,u_1\}$ indexed by $i$. This is legal since $L,D,r,s$ were all missed. The other copy may take a left endpoint as usual.
* With $125$, use $B_i,S,X_S$, restore $b_i$ and use $s,u_0,v_1$ by the same rule.

Thus $P\sqcup J^+$ accommodates at least the original selection size. The cap is $p+q+1$ and the order is $(|P|-4)+M(q)+(p-2)+12$, giving (1). No assumption on criticality of the edges in $P$ enters this lemma.

**Consequences.** Apply (1) with $P$ the six-site expansion of a least-edge extremizer of rank $t$. Its two edges and $t-1$ anchors are supplied by §2. With $p=t+1$ this proves the unconditional inequality
$$
\boxed{M(t+q+2)\ \ge\ M(t)+M(q)+t+11 \qquad(3\le t\le q).} \tag{3}
$$
At $t=q=p-1$ in the separator notation, $\delta=4$ would give $M(2p)\ge2(m-4)+(p-1)+11=2m+p+2$, contradicting item 1. This bypasses the need to force a fourth witness at either starting rank of the tight thirteen-point intervals in [60, Bridge §5](../60-synthesis/Bridge.md). It uses two exposed edges on a newly constructed input, outside the single-edge rule of [60, Ports](../60-synthesis/Ports.md).

For arbitrary $\delta$, take $q=p$ in (1). Any $P$ of order $m$ as in the lemma pays $2m+p+6$. Given a maximum independent set in an extremizer, two outside vertices each seeing just one member cannot have the same unique neighbour. They would be nonadjacent by triangle freedom and could both replace it. Two nonadjacent such vertices with distinct neighbours give exactly the two edges required by (1), with the rest of the maximum as anchors. This proves item 2. For a least-edge extremizer every edge is a swap between two maxima by criticality. The graph on maxima joined by single swaps therefore has maximum degree at most two in the residual case.

## 4. A second construction with eleven sites

Here the four witnesses are in the rank-$p$ input itself. Unlike the sufficient test in [54 §7](https://github.com/Drefetr/open-math-agents/blob/f14928a36691260d92e7a5718dacfa33156f2ea3/RamseyRelative/Parallel/54-joint/README.md), they may lie on **either** side of the edge. We will never require two witnesses to be added to the same copy.

**Lemma.** In a triangle-free graph $J$ of cap $p$, expose $cd$ with the notation of §2. Let $I$ be $p-1$ independent anchors in $T$. Suppose four distinct vertices $z_i\in L\cup D$ have rows $R_i=R(z_i)$ satisfying
$$
 R_i\cap R_j=\varnothing\quad(ij=12,13,24,34),\qquad
 I\cap R_i\cap R_j=\varnothing\quad(ij=14,23). \tag{4}
$$
Then $M(2p+1)\ge 2|J|+p+6$. Pairwise disjoint rows suffice.

Take two copies of $E$, matching the corresponding copies of every element of $I$ by §2. Add the following sites, with A denoting site ten. A row entry $c,d$ means $L,D$ respectively. A digit in a row column means $R_i$ on that side.

| Site | Left | Right | Adjacent sites |
|---|---|---|---|
| 0 | 3 | d | 478 |
| 1 | 3 | 2 | 3489A |
| 2 | c | 3 | 489 |
| 3 | c | 1 | 167 |
| 4 | d | 4 | 0126 |
| 5 | d | d | 6A |
| 6 | 2 | c | 3459 |
| 7 | d | 2 | 039 |
| 8 | 4 | c | 012 |
| 9 | 1 | d | 1267 |
| A | c | c | 15 |

The site graph is triangle-free by inspection of the neighbourhoods. The only site capable of seeing anchors on both sides is 1, and its two rows do not share an anchor index by (4). At adjacent sites the two entries in each column are different. Two numeric entries there are one of $12,13,24,34$ in either order. Thus adjacent rows are disjoint and the output is triangle-free. Its order is $2(|J|-2)+(p-1)+11$.

Let $F$ be the selected sites of an independent set. Allow
$$
 h=1+\#\{\text{columns of }F\text{ containing at least one of }c,d\}.
$$
The one is the increase in cap. Each counted column lets us restore one endpoint in that copy of $J$ after the matching refill. When $|F|>h$, use the following list. A direction and index mean that the indicated column contains both $c,d$ and **both** columns contain the indicated index. It therefore supplies one additional vertex in that copy.

| Additional vertex | All site sets assigned to it |
|---|---|
| Left 1 | 0359, 3459, 3489, 3589, 349A |
| Left 2 | 1267, 267A, 678A |
| Left 3 | 0125, 0235, 127, 1257 |
| Left 4 | 3458, 348A, 478A, 489A |
| Right 1 | 039A, 389A |
| Right 2 | 016, 0126 |
| Right 3 | 023A, 026A |
| Right 4 | 4578, 4589 |
| Left 1 and right 4 | 34589, 3489A |

For completeness, the finite case split can be reproduced by starting with the empty set and successively adjoining each larger label outside the union of the current neighbourhoods. The counts from sizes zero through five are $1,11,37,48,22,2$, with no larger set. At size two a violation would require two copies of site 1, the only site lacking endpoint entries. At size three the triples with one column lacking an endpoint are 016 and 127. All four-sets and both five-sets occur in the table. The first eight lines have $|F|=h+1$, the last has $|F|=h+2$.

For a left request $i$, redirect every selected $f$ matched on $I\cap R_i$ to the **right** copy of its anchor. Both copies of that anchor were excluded by the site entries. Reverse the direction for a right request. In the last line the two redirect sets are disjoint by (4). Use any unused mate elsewhere. The requested column still avoids $R_i,L,D$, so restore $z_i$ and the nonadjacent endpoint by §2. Any other counted column recovers one endpoint. This proves the claimed cap.

In particular, on setting $|J|=m$, (4) is impossible in a failure. To obtain the four-cycle assertion, take a least-edge extremizer. Its maximum degree is at least five. Indeed for a maximum independent $p$-set at most two outside vertices have only one neighbour in it by §3, and none has zero. Maximum degree four would give $2(m-p)-2\le4p$, or $m\le3p+1$. But $M(4)\ge13$ by [59, Credit](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md), so $m\ge4p-3>3p+1$ for $p\ge7$.

Every vertex of degree at least five in this minimizer must lie on a four-cycle. Otherwise use four neighbours apart from the exposed mate. Their outer rows are pairwise disjoint, and criticality supplies the anchors. More precisely, among **any four** neighbours of such a vertex some two share a second neighbour, by exposing a fifth. Starting from an arbitrary extremizer we may erase edges until inclusion-minimal at the same cap. The same argument uses only edge criticality and the preserved order there. A four-cycle in that subgraph also exists in the original.

## 5. A distance test at the balanced order

If a triangle-free graph $H$ of cap $k$ has three vertices $x,y,z$ with pairwise disjoint closed neighbourhoods, then $M(k+1)\ge |H|+5$. Add $K_{2,3}$ with the following rows, open neighbourhoods taken in $H$.

* On the two-vertex shore use $\{x\},N(x)$.
* On the other use $N(y)\cup\{z\}, N(z), \{y,z\}$.

The rows are independent and disjoint across the shores. Any two selected sites exclude one entire closed neighbourhood, permitting one restoration. Three exclude both $N[y]$ and $N[z]$, permitting two. This proves the test.

In a failure let $P$ be **any** rank-$p$ extremizer with an exposed edge and $p-1$ anchors as above. Use it on the left of a single [39 balanced merge](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md), with a least-edge extremizer on the right. Use the table of §3 once, with the original endpoint rows on each side and $R,S$ from the right. Its order is $2m+p+1=M(2p)$ by item 1. Thus the distance test would contradict the tight next step.

Both $R$ and $S$ meet the right anchor set, since otherwise §2 would add two to $p-1$. If two left anchors have no common neighbour, match them to a right anchor in $R$ and one in $S$. Their closed neighbourhoods in the merge remain disjoint. They see distinct mates, distinct redirect sites 3 and 2, and no $f_j$. A third right anchor sees on the left only its own mate, on the sites at most 0 or 1, and no $f_j$. Its closed neighbourhood misses both of the first two by independence of both anchor lists. This gives the forbidden three vertices.

## 6. Removing incidence patterns on the actual blocks

Let $F_U,F_V$ be the induced graphs on the unions of all six parts in the corresponding blocks. They are triangle-free, since any three whole parts occur together inside an ambient maximum. A double part consists of two adjacent vertices, so an independent set uses distinct indices.

On an induced block, or a further restriction, attach one site with a host-independent neighbourhood meeting every surviving ambient maximum of the original rank. This preserves that rank bound. Two sites with disjoint such rows can be joined by a bare edge. All new edges are bare, no new triangle occurs, and the intrinsic old markings stay unchanged. The old selection in any new safe set is ambient-safe. These are genuine $K_4$-free hosts, so smaller-cap comparison applies.

**The cost-four block.** We have $\alpha(F_V)\le3$, since an independent four-set hits every maximum and would allow one more site at order $M(a)$. Suppose some part is an edge $xy$. Restrict $F_V$ to seven vertices including $x,y$. We claim there are disjoint independent triples, one through $x$ and one through $y$.

All degrees on the seven vertices lie between one and three by neighbourhood independence and the independent triple on any six triangle-free vertices. For the latter, use three neighbours if available, otherwise two nonadjacent non-neighbours of a vertex with at least three non-neighbours.

* If $y$ has degree three, take $x$ with the other two neighbours of $y$. The remaining three besides $y$ contain a nonadjacent pair for $y$.
* If $x$ has degree one, among the other five besides $x,y$ at least three avoid $y$. Choose a nonadjacent pair there for $y$, then another among the remaining three for $x$. Both cases allow interchanging $x,y$.
* Otherwise both have degree two. Write $u,v$ for the other neighbours of $x,y$ respectively and $T'$ for the last three points. There is an edge in $T'$ since $x$ misses it. For a single edge choose an endpoint $w$ missed by $u$. For a two-edge path, $u$ sees a leaf since otherwise $y,u$ and the leaves are independent. Hence $u$ misses the middle vertex $w$. Use $y,u,w$ and $x$ with the other two points of $T'$.

The six vertices of these triples use **at most five** indices since $x,y$ are in the same part. Delete a point of an omitted part from $V$. A surviving maximum of size $a$ uses at least three of the remaining five indices, so each triple meets it. Attach two adjacent sites with these rows. The resulting order $|V|-1+2=M(a)+1$ is impossible.

**The cost-three block.** Two disjoint independent triples anywhere in $F_U$ meet every maximum separately, since each uses three indices and each maximum uses at least four. Two adjacent sites would give $|U|+2=M(a)+1$.

Every triangle-free graph on eight vertices contains such a packing. Take an independent triple $x,y,z$. In the absence of a packing the remaining five induce a pentagon, since a triangle-free five-vertex graph of independence at most two has all degrees two. The cycle neighbours of each of $x,y,z$ are independent and number at most two. Choose any cycle vertex $w$ missed by $y,z$. The four other cycle vertices together with $x$ must again induce a pentagon, since $y,z,w$ form an independent triple. Thus $x$ sees exactly the two cycle neighbours of $w$, the endpoints of the remaining path. This identifies $w$ uniquely. Consequently $y,z$ have disjoint two-element neighbourhoods on the cycle. Cycling $x,y,z$ forces three pairwise disjoint two-sets on five points. This proves $|F_U|\le7$.

**If $|F_U|=7$.** Its independence is four or five. At most three is excluded by the preceding seven-vertex proof at the double edge, and six would give two triples. Take a maximum independent set $A$.

* For $|A|=5$, each of the two outsiders sees at least four of $A$, else use two missed points with that outsider. The outsiders are nonadjacent by their overlapping neighbourhoods and together see all of $A$ by the packing prohibition. The graph is $K_{2,5}$ with a matching of size zero, one or two removed.
* For $|A|=4$ the remaining $x,y,z$ contain an edge $xy$. Any nonadjacent pair of outsiders together sees all of $A$, else use a missed point with the pair and the remaining three on their own. The $A$-neighbourhoods of $x,y$ are disjoint and nonempty. Unless one has size at least three, distribute $A$ into two missed points for each, using the disjointness. Thus up to exchange $y$ sees just $w\in A$ and $x$ sees $A-\{w\}$. If $yz$ is an edge, $x,z$ are independent and both miss $w$, a contradiction. Thus $z$ sees $A-\{w\}$ by applying the pair rule to $y,z$. This makes $x,z$ nonadjacent, so $z$ sees $w$ too. The graph is a pentagon with one vertex replaced by three independent twins.

These are necessary forms only. A further local test applies in **both** blocks. Retain any minimum trace of indices and delete one vertex of every omitted part, leaving order $m+1$. Every ambient maximum of size $a$ there contains every retained part. If $xy$ is an edge among their vertices, the component of $y$ in the surviving link of $x$ must be nonbipartite. Otherwise keep the contacts of $x$ to the shore containing $y$, drop those to the opposite shore in that component and leave all other edges unchanged. Old bare contacts are retained. Every lost triangle has a retained spoke now bare, so any intrinsically safe set projects to an ambient-safe set. The new bare edge $xy$ forbids all maxima, contradicting comparison at rank $p$. This uses no minimality of the block.

## 7. Hand-off, scope and verification

**For synthesis.** Add (3) to the uniform two-block lower bounds. With $3\le t\le q$ and $j\ge0$, iteration gives
$$
 M(t+q+2+j)\ge M(t)+M(q)+t+11+4j+\lfloor j/3\rfloor.
$$
Here each complete group of three steps uses the thirteen-point paper bound of [54 §§1–2](https://github.com/Drefetr/open-math-agents/blob/f14928a36691260d92e7a5718dacfa33156f2ea3/RamseyRelative/Parallel/54-joint/README.md) on an extremizer, and the other steps use 59. In the six-constraint argument replace the $\delta=4$ branch of [60, Bridge §5](../60-synthesis/Bridge.md) by exclusion. For $\delta\ge5$ retain the restrictions of §§3–6 together with $9-\delta\le M(a+1)-M(a)\le\delta+1$. No bound on signing distance is needed for these deductions.

**First open implication.** In the remaining all-bare or one-$U$-double case, does equality at $M(2p)=2m+p+1$ and $M(2p+1)=2m+p+5$ force some rank-$p$ extremizer to admit the two edges of §3 or the exposure of §4? At a critical edge, one can look for four neighbours of one end with only two potentially overlapping pairs of outer rows and then vary the critical anchor set to avoid the two intersections in (4). The mere existence of a four-cycle gives only two disjoint outer rows. The argument does not establish that implication, the general comparison, or any statement for hosts containing $K_4$.

**Evidence.** These are paper proofs, with an explicit finite site check in §4. The earlier Lean merge and four-point iteration are inputs. There is no new Lean result. No numerical Ramsey table, price search, preserved boundary or claim about failed searches is used.

[check.js](check.js) contains the complete finite inputs. It tests all $2^{12}$ and $2^{11}$ site subsets, the cross matching, row compatibility and the extra refill rule, then independently extends ordered independent lists to check the literal assignment table in §4. There is a separate include/exclude recursion for the eleven-site histogram. The same recursion counts independent sets on two complete examples. For §3 use the eight-cycle with antipodes joined, edge $01$, witnesses $4,5$, anchors $3,6$, expanding one input first. For §4 use two copies of the tree with edges $cd,cz_i,z_i t_i$ for $1\le i\le4$, with anchors $t_i$. These examples test the constructions without claiming extremality.

Run from the repository root with a modern Node.js, no dependencies or input files. The recorded run used the same source in V8 directly.

~~~sh
node RamseyRelative/Parallel/65-six/check.js
~~~

Expected output

~~~text
two gadgets 1 12 48 80 56 12
eleven sites 1 11 37 48 22 2
extra refills 0125 0235 016 0126 127 1257 1267 3458 4578 0359 3459 3489 3589 4589 34589 023A 026A 267A 348A 478A 678A 039A 349A 389A 489A 3489A
recursive eleven 1 11 37 48 22 2
two expanded inputs n 24 alpha 8 independent sets 16129
double example n 30 alpha 8 independent sets 21873
eleven example n 31 alpha 11 independent sets 317266
~~~

**Provenance.** Refreshed `research/rr-60-synthesis` at [ec36dac83749dea747cebcba658966d24645b8a3](https://github.com/Drefetr/open-math-agents/commit/ec36dac83749dea747cebcba658966d24645b8a3), identical to the supplied reference. The executor failed at startup. Used the GitHub connector with an isolated `research/rr-65-six` branch created at that exact commit after checking it was absent. Historical sources were read at the linked 39, 52, 54 and 59 pins. All work is under `RamseyRelative/Parallel/65-six/`.
