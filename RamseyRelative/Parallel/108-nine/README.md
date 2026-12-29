# 108 · Two consecutive four-point gains

**The nine-point bound holds for $7\le q\le10$. At any remaining failure, every rank-$q$ extremizer is edge-critical, has diameter two, and contains every nonedge in a maximum independent set.** This holds simultaneously for every return from a four-point hit, with the actual surviving rows. In particular the distance premise of 93 §4 is empty on every old $T$. Changing the hits alone cannot make it true.

The general inequality is open. The proof below also gives three sufficient tests for nine, using an independent addition, a cycle of three replacements or hits on the two endpoint families. The order comparison for hosts is in §7. No equality at $2q+1$ is used.

**Continuation at rank 11.** [Endpoints.md](Endpoints.md) proves nine whenever an independent triple in a rank-$q$ extremizer has two common neighbours and at most three vertices seeing at least two of its members. It gives a second replacement using seven old vertices, even when both exposed degrees are $q$. On a single edge-critical rank-11 control no independent endpoint hit exists at any edge, yet both replacements apply. This control has order 52 and does not satisfy the diameter restriction. At a rank-11 failure the reproduced arithmetic gives $58\le M(11)\le59$ and forces an edge with two full degrees. The general rank-11 case remains open. The supplementary proofs, Python controls and Lean replay instructions are in [Endpoints §§3–6](Endpoints.md).

Write $M(k)=R(3,k+1)-1$ and $M(0)=0$. All graphs through §6 are finite, simple and triangle-free. A graph at cap $k$ has independence number at most $k$. An extremizer has order $M(k)$ and a top is a maximum independent set. A row of a new vertex is its neighbourhood on the retained graph. A hit meets every member of the specified family. All deletions below are induced unless an edge is explicitly erased.

## 1. Numerical inputs and the common exterior

Fix $q\ge7$. Put $m=M(q)$. The four-point step of [59](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Merge.md) makes failure of $M(q+2)\ge m+9$ equivalent to

$$
 M(q+1)=m+4,\qquad M(q+2)=m+8. \tag{1}
$$

Under (1) the three- and four-step gains 13 and 18 give $m-M(q-1)\ge5$ and $m-M(q-2)\ge10$. Indeed subtract the last eight from the gains ending at $q+2$. See [69](https://github.com/Drefetr/open-math-agents/blob/e4864bf5430e5c46b351187b459ea82e0151e535/RamseyRelative/Parallel/69-return/README.md) and [59, Credit](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md). In a rank-$q$ extremizer deletion of a closed neighbourhood leaves cap $q-1$, so every degree is at least four. No four points hit all its tops. At either rank $q,q+1$ no independent hit of all tops exists, since a vertex added on it would preserve the cap and triangle freedom.

We use the following inputs of [93 §§1–5](https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/README.md).

* Under (1), in **every** rank-$q$ extremizer, join pairs in $N(v)$ for which $v$ is the unique common neighbour. This gives a star forest. A triangle pays nine by the shared-contact construction, a three-edge path by the fourteen sites.
* $M(7)\ge27$, $M(8)\ge35$. Thus $2m\ge9q-9$. For $q=8+4a+b$ with $0\le b<4$, the four-step and one-step gains give $m\ge35+18a+4b$. The inputs at seven and eight are sufficient even without §6.

Start with one least-edge extremizer $J$ at $q$. Erasing **any** edge $cd$ produces an independent $(q+1)$-set using both ends. In

$$
 E=J-\{c,d\},\quad L=N(c)-\{d\},\quad B=N(d)-\{c\},\quad T=E-(L\cup B)
$$

this gives $q-1$ independent anchors in $T$. The sets $L,B$ are disjoint independent hits of the $q$-sets in $E$. Also $\alpha(T)=q-1$ by restoring $c$. We identify domains with their vertex sets.

For **any** disjoint independent hits $R,S\subseteq T$ of the $(q-1)$-sets in $T$, keep $E$ and use the following six sites. Outside the listed edges there are no site edges.

| Sites | $r$ | $s$ | $u_0$ | $v_0$ | $u_1$ | $v_1$ |
|---|---|---|---|---|---|---|
| Old row | $R$ | $S$ | $L$ | $B$ | $L$ | $B$ |

$$
 rs,\quad ru_0,\quad rv_1,\quad sv_0,\quad su_1,\quad u_0v_0,\quad u_1v_1 .
$$

Each site row is independent and adjacent rows are disjoint. Any independent pair of sites misses an endpoint row, allowing restoration of one endpoint. A triple is $r,v_0,u_1$ or $s,u_0,v_1$. The old selection then lies in $T$ missing a hit, so has size at most $q-2$. Thus the expansion $J^+$ has order $m+4$ and cap $q+1$ and is extremal under (1). Each set $\{r,s,u_i,v_i\}$ is a four-point hit since its complement is the other copy of $J$. With the edges displayed here those four sites induce a square.

For a square $cdwzc$, use $R=N(z)\cap T$, $S=N(w)\cap T$. They are disjoint by $zw$. An independent set in $T$ missing the first can add $z,d$, and one missing the second can add $w,c$. This proves the hit property. The same expansion works on a nonextremal cap-$q$ input with these witnesses. Only the critical anchors require the least-edge choice so far. This is the exposure of [65 §2](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md).

## 2. A square outside three rows

**Lemma (independent addition).** Let $J$ have cap $q$. Add three independent vertices on independent rows $H_1,H_2,H_3$ in $J$ and suppose the result has cap $q+1$. Equivalently every pair of rows together hits all $q$-sets and their union hits all $(q-1)$-sets. If a square lies outside the union, then $M(q+2)\ge |J|+9$.

**Proof.** Expand along that square as in §1, both before and after the addition. Its four vertices avoid the new triple $D$. The six sites and all their rows are consequently identical in both expansions and no site sees $D$. Without $D$ the cap is $q+1$, and with $D$ it is $q+2$. Add two nonadjacent points, each complete to $D$ and each seeing one of the two shores of the four-point hit $\{r,s,u_0,v_0\}$. These shores are $\{r,v_0\}$ and $\{s,u_0\}$. No triangle is created. Taking one point excludes $D$. Taking both also removes the four-point hit, leaving $J$. In all cases the cap is $q+2$. The increment is $4+3+2=9$. $\square$

The following two violations both supply such a triple with union $N[x]\cup N[y]$, for nonadjacent distinct $x,y$.

1. If their closed neighbourhoods are disjoint use $N(x)\cup\{y\},N(y),\{x,y\}$.
2. If no $q$-set contains both, use $N(x),N(y),\{x,y\}$.

Indeed a $q$-set missing an open neighbourhood must contain its centre. This proves the pair tests, and missing all three lets one restore both $x,y$. The first row in case 1 is independent by the distance hypothesis.

## 3. Three vertices of the square suffice

**Rigidity theorem.** Under (1) every nonedge of every rank-$q$ extremizer has a common neighbour and is contained in a top. Every edge of every such extremizer is critical for the independence number.

**Proof.** Use an arbitrary extremizer, with no thinning. Suppose $x,y$ violate either condition. Put $W=J-(N[x]\cup N[y])$. A square in $W$ pays nine by §2. We will also rule out any square with exactly three vertices in $W$.

Write that square $cdwzc$, with $c,d,w\in W$ and $z\notin W$. The fourth vertex cannot be $x$ or $y$ since it sees $c$. Exchange $x,y$ so that $xz$ is an edge. Delete $x,y,c,d$ and keep the entire rest $F$, **including** $w,z$. The independent rows on $F$ are

$$
 X=N(x)\cap F,\quad Y=N(y)\cap F,\quad L=N(c)\cap F,\quad B=N(d)\cap F,
$$
$$
 R=(N(z)\cap F)-(L\cup B),\qquad S=(N(w)\cap F)-(L\cup B).
$$

Install thirteen sites in hexadecimal order. A dot means the empty row.

~~~text
site    0 1 2 3 4 5 6 7 8 9 A B C
row     X X Y Y L L B B R S . . .
edges   08 0B 1A 1C 2A 2C 3B 46 48 4A 57 59 5B 69 6C 78 89 8C 9A AB BC
~~~

| Case | Extra edge | Reason |
|---|---|---|
| $N[x],N[y]$ disjoint | 13 | $X,Y$ disjoint and $yz$ absent |
| No common top, $yz$ absent | none | $X,Y$ may overlap |
| No common top, $yz$ present | 38 | $Y,R$ disjoint |

Use the first case whenever it applies. The edge 08 is legal because $xz$ gives $X\cap R=\varnothing$. The remaining disjointness comes from $cd,zw$ and the subtraction in $R,S$. In each list adjacent sites have no common site neighbour. These are precisely the mixed and internal triangle tests.

Here is the finite inequality, with its entire verification rule. For an independent selection $I$ of sites, use the row names as zero-one indicators of **occurrence** in $I$, and let $e_{ij}$ indicate that both sites occur. Put

$$
 t=X+Y+[L\lor B]+[L\land B\land (S\lor(R\land\neg X\land(\neg Y\lor e_{38})))].
$$

On the common edge list alone,

$$
                 |I|\le 2+t+e_{13}. \tag{2}
$$

For reproduction, take each of the $8192$ subsets, skip it if it contains both ends of a listed edge, form each row indicator by OR on the columns above, and test (2). The common list gives counts $1,13,57,114,115,58,13,1$ by size. The kernel proof is §8's `square_profile`. The independent verification in [check.py](check.py) instead maximizes over actual restorable sets on the six old labels for each variant.

To see why (2) pays, restore $x,y$ when their rows occur and one endpoint whenever $L$ or $B$ occurs. For the last term both endpoint rows are missed by the old part, so $z,w$ are absent. If $S$ occurs use $w,c$, compatible with both $x,y$. Otherwise use $z,d$. Then $x$ is not being restored. If $y$ is restored we have $e_{38}=1$, so the case with $yz$ present was excluded by its extra edge. These choices give $t$ real vertices in $J$. If $e_{13}=1$, we are outside the first case and both $x,y$ have been restored. The resulting set is short of a top by at least one. Thus the old part has size at most $q-t-e_{13}$. The output has cap $q+2$ and order $m-4+13=m+9$, impossible.

Consequently $J[W]$ has maximum degree at most two. Indeed any three neighbours there of a vertex in $W$ include a pair with a second common neighbour by the star-forest condition. This gives exactly one of the two forbidden square cases. A triangle-free union of paths and cycles has independence at least $2|W|/5$ by taking alternate points in each component, dropping the last point on an odd cycle.

* For disjoint closed neighbourhoods both degrees are at most $q-1$, since each open neighbourhood can take the other point. Thus $m\le |W|+2q$, and $\alpha(W)\le q-2$.
* With no common top, $m\le |W|+2q+2$, and $\alpha(W)\le q-3$ since one can add both points.

In either case $2m\le9q-10$, contradicting §1. This proves the two assertions about nonedges. If any edge could be erased preserving cap, the result would be another extremizer. The erased pair could have no common neighbour by triangle freedom before erasure. This contradicts the first assertion. $\square$

This proof recovers the indicated rigidity of [92 §3](https://github.com/Drefetr/open-math-agents/blob/82742033da2a8bb0d360d04cbb9acf8998986f48/RamseyRelative/Parallel/92-equality/README.md) at a different equality. It does not assume the blanket prohibition on three independent additions from that paper.

## 4. All four-point returns on the same old labels

Fix one expansion from §1. Any four-point hit of its tops leaves an actual rank-$q$ extremizer by (1). Here is a classification by old supports. It is an exact test even for mixed hits, without requiring the returned graph to be least-edge.

Let $Y$ be the deleted old vertices, $F=E-Y$, and $K$ the retained sites, so $|K|=2+|Y|$. Intersect every old row with $F$. For each nonempty independent $I\subseteq K$ require

$$
 \bigcup_{i\in I}\mathrm{row}(i)\quad\text{hits all independent }(q+1-|I|)\text{-sets of }F. \tag{3}
$$

Only singletons, nonedges and the two displayed triples in §1 occur. This is necessary and sufficient, by adjoining $I$ to an old selection. There is no condition with $I$ empty since $\alpha(E)\le q$. In particular this tests all $15,20,15,6,1$ site patterns at $|Y|=0,1,2,3,4$, respectively, for **each** choice of $Y$. It leaves all original edges on $F$ in place.

### Pure site hits

For $Y=\varnothing$ the complete list is as follows. A condition on a row refers to the $q$-sets of $E$, in addition to the original hit condition on $T$.

| Surviving sites | Additional condition |
|---|---|
| $u_0,v_0$ or $u_1,v_1$ | Always |
| $r,u_0$ or $r,v_1$ | $R$ hits |
| $s,u_1$ or $s,v_0$ | $S$ hits |
| $r,s$ | Both hit |

Adjacent survivors need just their singleton tests. Two nonadjacent ordinary endpoints are excluded by any $q-1$ anchors in $T$. For a nonadjacent special and ordinary endpoint, say $r,u_1$, (3) would say that $R$ hits the $q$-sets of $E$ and the $(q-1)$-sets of $E-L$. Thus $R\cup\{d\}$ is an independent hit of all tops in $J$, impossible. The other cases exchange the names.

In particular if $R\subseteq N(z)\cap T$ for $z\in L$, **it never passes the additional test**. Erase the edge $cz$ in the critical graph. Its anchors miss $d$ since $d$ sees $c$. They form with $z$ a $q$-set of $E$ missing $R$. The same holds across the square and for all permitted shrinkings. New site-only inputs require a genuinely different hit. New inputs here are labelled row replacements, with no claim about isomorphism.

### The cycle and a common fourth row

If $R$ does pass, we now have all three actual inputs on $E$ with adjacent endpoint rows $(L,B),(B,R),(R,L)$. Re-expose each new edge. The omitted row hits the $(q-1)$-sets outside the other two, since $L\cup B\cup R$ hits every $(q-1)$-set in $E$. To expand again one needs a disjoint partner there. A common choice for the three exposures is impossible under (1).

**Lemma (three pairings).** Suppose $L,B,R,S$ are disjoint independent subsets of a cap-$q$ graph $E$, the first three individually hit its $q$-sets, and each three together hit its $(q-1)$-sets. Then
$$
 M(q+2)\ge |E|+11.
$$

Install the following sites.
~~~text
site    0 1 2 3 4 5 6 7 8 9 A
row     . L L B B B R R R S S
edges   03 06 09 0A 14 17 1A 25 28 29 37 38 46 48 49 56 57 5A 79 8A
~~~
This is triangle-free, with disjoint rows on edges. Each independent triple uses at least one of $L,B,R$, and each independent four uses at least three different nonempty rows. There is no independent five. These statements follow by the same subset test as (2), with counts $1,11,35,39,12$. The two hit hypotheses pay one and two respectively. This proves the lemma.

In particular, with the original $S$, there must be a $(q-1)$-set of $E$ avoiding $R,S$ and one of $L,B$. It meets the other. This holds for **every** possible partner $S$, even though the missed set may depend on $S$. Equivalently, among the three exposures the common exterior $E-(L\cup B\cup R)$ contains no independent set hitting all three families of anchors. No assertion that the three families are identical was used.

Several further tests apply on these same labels.

* For any one of the three rows $P$, its points each have a private $q$-set of $E$ meeting $P$ only there, by criticality of the corresponding spoke. Every $v\in E-P$ lies in a $(q-1)$-set of $E-P$ by a common top with the endpoint on $P$. Also $P$ dominates $E-P$. To see this choose the partner row among the other two to avoid $v$ and apply diameter two to that same endpoint and $v$.
* Thus no smaller $E$-hit can be obtained by thinning $P$. If the initial $J$ was least-edge, edge counts give $|R|\ge\max(|L|,|B|)$. Only equality of the appropriate counts permits passing least-edge minimality to a replacement.
* Any independent $(q-2)$-set in $E$ outside the three rows has at most two points of their union anticomplete to it, adjacent if two. Otherwise an independent pair would extend it to a $q$-set of $E$ missing one of the three hits. And for each pair of rows some $(q-1)$-set avoids the pair by criticality of that exposed edge.
* In every pairing the shared-contact, three-edge-path and separated-edge tests of 93 apply anew. For example, use $P$ as the exact neighbourhood in $E$ of the new endpoint, with partner $Q$. Among $a,b\in P$ the unique-common-neighbour graph there joins precisely the pairs with $N_E(a)\cap N_E(b)=\varnothing$. Its extra vertex, the partner endpoint, is joined in this test to $a$ exactly when $N_E(a)\cap Q=\varnothing$. Both choices of partner must give star forests. For an independent set $I\subseteq E$, its count of vertices with at least two contacts in $I$ is the count in $E$ plus $[|P\cap I|\ge2]+[|Q\cap I|\ge2]$. For $|I|=3,4$ all three counts must exceed 1, 3 respectively, and for $|I|\ge5$ they must exceed $2|I|-6$, by 93 §1. The separated-edge test is already impossible by §3.

### Mixed hits

There are useful reductions to (3) before testing any large family.

1. If both copies of the $L$ endpoint survive, every top through $c$ must meet $Y$. Otherwise replace $c$ by both copies. Similarly for $B,d$. In fact $Y-N[c]$ cannot be contained in a single open neighbourhood $N(z)$. If it were, use a top through $c,z$ when nonadjacent, or the $c$-top obtained from criticality of $cz$ when adjacent. Either avoids $N(z)-\{c\}$ and avoids $Y$. An empty set is immediate. Any two **nonadjacent** points have a common neighbour. Thus with $|Y|=2$ a duplicate forces $Y$ to be an edge outside the corresponding closed neighbourhood.
2. If two cross endpoints $u_i,v_{1-i}$ survive, then $T-Y$ has cap $q-2$. Otherwise append them to the surviving anchors. If a matched edge also survives the cap is attained. The matched edge’s critical anchors avoid all old $L,B$ and both special sites, and can use at most one endpoint of the opposite edge. In particular the equality holds when $|Y|\ge3$, since at least five sites survive. Each surviving triple in §1 then forces its special row to hit all these surviving $(q-2)$-sets.
3. A single old deletion cannot allow duplicates by item 1, since every vertex has a neighbour. A mixed return keeping $u_i,v_i$ and one special site is precisely a single-vertex replacement. For example keeping $u_0,v_0,r$ and deleting old $x$ replaces $x$ by the independent row $H=(R-\{x\})\cup\{c\}$ on $J-x$. The exact test is that $H$ hit its $q$-sets. Two disjoint admissible rows for the same deleted vertex are impossible, since adjacent points on them would increase the order at cap $q$. Hence $H$ intersects $N_J(x)$, and $|H|\ge d_J(x)$ on the least-edge input. If $H\ne N_J(x)$ the two are incomparable by criticality of both inputs. In particular a contained row just recovers the original.
4. For every mixed return use (3) on $F$, including the pair and triple tests even if the individual rows hit. Every nonadjacent pair in $F$ lacking a common neighbour there must occur together in a surviving row. For any two nonadjacent sites without a common surviving site neighbour their restricted rows must intersect. Both statements follow from §3. For an independent set $I$ of old points the contact count in the previous bullet list now adds one per surviving site with at least two contacts in $I$. The unique-common-neighbour test uses the same restricted rows and surviving site edges. These are tests on the actual induced graph. They do not prove that every mixed return fails.

The next table counts site patterns before the old incidence tests. Write $u_0,v_0,u_1,v_1$ as the two ordinary edges. Cross pairs $u_0,v_1$ require $r$ to survive, and $u_1,v_0$ require $s$, by disjoint rows. More generally, two nonadjacent sites on different rows need a common surviving site neighbour.

| Old deletions | Remaining possibilities for $K$ | Count |
|---|---|---:|
| 1 | One ordinary endpoint and both specials, a matched pair and either special, or a cross pair with its required special | 10 |
| 2 | Two ordinary endpoints and both specials, or three ordinary endpoints and the special required by their cross pair | 10 |
| 3 | Three ordinary endpoints and both specials | 4 |
| 4 | All six sites | 1 |

The count uses only the indicated site tests. Apply (3) for sufficiency. For example in the last line it reduces exactly to the following simultaneous conditions on $F=E-Y$.

* Both $R-Y,S-Y$ hit all $q$-sets of $F$.
* Both $L-Y,B-Y$ hit all $(q-1)$-sets of $F$, by the duplicate pairs.
* Both $R-Y,S-Y$ hit all $(q-2)$-sets of $T-Y$.

Every nonedge of sites involves an ordinary endpoint, so the second condition pays all the remaining pair tests. Here $\alpha(F)=q$, since $J-Y$ still has a top by §1 and neither original endpoint can occur in one. Also $\alpha(T-Y)=q-2$ by item 2. This is an actual second exposure on a smaller common exterior, with both full rows and both anchor hits still required.

## 5. Dense neighbourhoods and varying the hits

The forced intersection in 93 §4 holds vacuously for **all** choices under (1). Two points of $T$ cannot have disjoint closed neighbourhoods in $E$. If nonadjacent their common neighbour in $J$ cannot be $c$ or $d$. In particular even shrinking both hits on the same exterior cannot supply the distant pair. This conclusion does not assert that a failure exists.

For any vertex $v$ of a returned or original extremizer, put $k_a=|N(a)\cap N(v)|$ for $a\notin N[v]$. All $k_a\ge1$. In the dense case where each pair in $N(v)$ has another common neighbour, the cliques on the $k_a$ neighbours cover **every** pair there. In particular
$$
 \sum_a \binom{k_a}2\ge\binom{d(v)}2,
 \qquad
 \sum_a(k_a-1)\ge d(v)-1.
$$
The second inequality counts how far joining the cliques can decrease the number of components. If $D$ is maximum degree, then $\sum_a k_a\le d(v)(D-1)$, giving $m\le d(v)(D-1)+2$. If the dense condition holds at **all** vertices, every nonedge has at least two common neighbours. Indeed take any one of its common neighbours as centre. Hence also $2(m-1-d(v))\le d(v)(D-1)$. Neither count supplies a distant pair.

### A test on the two original endpoint families

For the original $cd$ put
$$
 \mathcal C=\{I\subseteq E-L:\ I\text{ independent},\ |I|=q-1\},\qquad
 \mathcal D=\{I\subseteq E-B:\ I\text{ independent},\ |I|=q-1\}.
$$
These are exactly the old parts of tops through $c$ and $d$ respectively. Both include every anchor set in $T$.

**Lemma (overlapping hits).** Suppose $W,U,P,Q,V$ are independent subsets of $T$, disjoint on consecutive pairs of the cycle $WUPQVW$. Suppose $U,W\cup Q$ each hit $\mathcal D$ and $V,W\cup P$ each hit $\mathcal C$. Then $M(q+2)\ge|J|+9$. In particular disjoint independent hits $U,V$ of the respective families suffice, by $W=\varnothing$, $P=V$, $Q=U$.

**Proof.** On $E$ install cycles $w\,a\,A\,b\,B'\,c'\,C'\,w$ and $w\,1\,2\,3\,4\,w$ sharing just $w$. Lowercase letters other than $w$ use $L$, uppercase letters use $B$, and $w,1,2,3,4$ use $W,U,P,Q,V$ respectively. The cross edges are
$$
 1b,\ 1c',\ 4B',\ 4A,\ 2a,\ 2B',\ 3C',\ 3b.
$$
Each digit sees two nonadjacent letters, consecutive digits have disjoint letter contacts, and $w$ has independent neighbours. This proves triangle freedom on sites. Old rows are independent and disjoint on edges, including with overlapping hits.

Any independent triple includes a letter by the five-cycle. Thus an endpoint can be restored. Every independent four includes a lowercase letter with $4$ or with both $w,2$, or an uppercase letter with $1$ or with both $w,3$. Indeed with $w$ the only possible digits are $2,3$, at most one, and a digit is needed by the seven-cycle. Together $w$ and $2$ block $a,B',C'$. Of the uppercase letters only $A$ remains. Digit $3$ is symmetric. Without $w$, if $1$ is selected and no uppercase letter is taken, only $a$ and at most one more digit are available. Reflect for $4$. With neither $1$ nor $4$, one digit is needed, but $2$ leaves just the matched pairs $bA,c'C'$ and $3$ gives the reflection. A five-set is impossible with $w$ by the two cycle bounds. Without it, three letters and two digits would be needed. Digit pairs $13,14,24$ each leave at most two independent letters by the cross edges.

The lowercase alternatives miss $L$ and a hit of $\mathcal C$, the uppercase alternatives miss $B$ and a hit of $\mathcal D$. Either limits the old part to $q-2$. The total cap is $q+2$ on $|E|+11$ vertices. $\square$

This tests more than the two original hits of the anchors. For example $N(z)\cap T$ for $z\in L$ misses a member of $\mathcal D$ by the common top through $d,z$. Indeed every member it misses must contain $z$, since one avoiding $z$ could add it to the top through $d$. Thus the square witnesses by themselves do not settle the new test.

### A quantitative alternative for three independent additions

For any triple as in §2 let $K$ be the graph off its combined rows, $k=|K|$. Under (1), $K$ has no square and $\alpha(K)\le q-2$. For $k\ge3(q-2)$,
$$
 k\left(\frac{k}{q-2}-2\right)\left(\frac{k}{q-2}-3\right)
       \le (m-k)q(q-1). \tag{4}
$$

Indeed, at a centre in $K$ of internal degree $d>0$, at least $(d-1)(d-2)/2$ pairs of its internal neighbours must share an additional neighbour by the star forest. Each pair is counted at only one internal centre and that additional neighbour is outside $K$. Each outside point counts at most $\binom q2$ pairs. The average degree $\bar d$ in $K$ is at least $k/(q-2)-1$ since taking vertices preceding all their neighbours in a random order gives independence at least $\sum_v 1/(1+d_v)\ge k/(1+\bar d)$. Use convexity of $(d-1)_+(d-2)_+$, which counts zero at degree zero, and monotonicity from two onwards. This gives (4).

In particular one may test (4) at $k=m-3q$ if this is at least $3(q-2)$. Its violation there rules out **every** independent triple addition of cost one. This holds at all sufficiently large starting ranks under (1). Otherwise (4) and $m-k\le3q$ imply $m=O(q^{5/3})$ along those failures, contrary to [Kim's lower bound](https://doi.org/10.1002/rsa.3240070302) $M(q)=\Omega(q^2/\log q)$. This last asymptotic corollary is the only use of that external theorem.

Where the prohibition applies, each four-point hit in a rank-$(q+1)$ extremizer induces $2K_2,P_4$ or $C_4$. An independent triple in the hit would give exactly that addition to its rank-$q$ complement. A triangle-free four-vertex graph with no independent triple has maximum degree at most two and no isolate, giving the list. Also every independent row $H$ meeting $N(v)$ but omitting $v$ misses some top through $v$. Otherwise for $w\in H\cap N(v)$ take $N(v),N(w),H$. Each pair hits the tops, and a set missing all three can add $v$, so it cannot have size $q-1$ since the resulting top through $v$ would miss $H$. This recovers the stronger row test only in the stated range.

## 6. Unconditional starting ranks 7 through 10

These bounds are independent of the structural proof. The upper bounds are intentionally elementary, so that they can be checked without any imported exhaustive classification.

| $q$ | Upper bound on $M(q)$ | Lower bound on $M(q+2)$ | Guaranteed gain |
|---|---:|---:|---:|
| 7 | 29 | 39 | 10 |
| 8 | 36 | 45 | 9 |
| 9 | 43 | 52 | 9 |
| 10 | 51 | 60 | 9 |

**Degree calculation.** Bound the minimum edge count at rank at most $k$ and order $n$ from below by $f_k(n)$, starting with $f_0(0)=0$. Set $f_k(0)=0$. If $b$ is the preceding order ceiling, possible degrees are in $[\max(0,n-1-b),\min(n-1,k)]$. Off $N[v]$ we have cap $k-1$ and exactly $e-\sum_{u\sim v}d_u$ edges, since $N(v)$ is independent. Summing gives
$$
 \sum_v F(d_v)\ge0,\qquad
 F(d)=nd-2d^2-2 f_{k-1}(n-1-d).
$$
Minimize the average degree over probability weights on the degree interval with average $F$ nonnegative. A minimum occurs at a feasible point mass or where the line of height zero meets a segment between two points $(d,F(d))$, by taking the convex hull. Only a negative left endpoint and nonnegative right endpoint need be added to the point masses. For minimum average $b'$ put $f_k(n)=\lceil nb'/2\rceil$. Stop at infeasibility or when the floor on edges exceeds the maximum allowed by the degrees. Larger orders are then impossible by restriction.

**One elementary improvement.** At $k=5,n=14$ the calculation first gives 19. At 19 edges, degrees zero and one are impossible from $f_4(13)=26,f_4(12)=20$. Every degree-two vertex has two degree-two neighbours since $f_4(11)=15$. There must be such vertices by the degree sum. Here $F(2),F(3),F(4),F(5)=-10,4,10,12$. If there are $a$ twos then $\sum F\le -10a+4(14-a)+6(a-4)$, since the total excess above three on the other vertices is $a-4$. Thus $a\le4$, and these vertices form a four-cycle component. Its complement in the vertex set would have order ten and cap three, impossible. Use $f_5(14)=20$.

The successive ceilings are $2,5,8,13,18,23,29,36,43,51$. The independent integer calculation keeps, for each number of vertices and total degree, the maximum possible sum of $F$ by appending every allowed degree. It uses its own previous floors, requires even total degree and uses the same proved improvement. Both computations are in [check.py](check.py), use exact arithmetic and stop at the first excluded order at each rank.

**Lower bounds.** The order-35 circulant of 59 with steps $\pm8,\pm12,\pm14,\pm17$ has cap eight. Apply the four-point step for 39. At 45 take steps $\pm1,\pm3,\pm5,\pm12,\pm19$. At 52 use [Kolodyazhny's graph in 84](https://github.com/Drefetr/open-math-agents/blob/96bbc2fa43f0dc7b7ca443b39daf380518e9a474/RamseyRelative/Parallel/84-rows/kolodyazhny52.g6). At 60 use the graph of [Nagda, Raghavan and Thakurta](https://arxiv.org/abs/2603.09172), encoded from [the adjacency matrix of 3-13-60-1](https://www.ramseygraphs.org/graph/3-13-60-1). Both graph6 strings are embedded in the checker. It checks the actual graphs for simplicity, symmetry, triangle freedom and the independence numbers. It uses include/exclude branching and an independent increasing-selection enumeration. Translation permits fixing zero for the circulants. At 52 and 60 the second check also decodes in reverse order. There are 11,303 tops at 52 and 106,246 at 60. These positive examples supply no upper bound.

## 7. Application to an actual two-centre return

Use the notation of [94 §§4–5](../94-synthesis/Bridge.md). At a least failing cap $C$ for the $K_4$-free comparison, take order $n=M(C)+1$. Let $A$ be an actual induced remainder of intrinsic safe cap at most $q=C-2$, and let $L_{\rm loss}=n-|A|$ include both centres and the union of **all** other deletions. The rank comparison at the smaller cap gives
$$
 L_{\rm loss}\ge1+M(C)-M(q).
$$
Thus any nine-point theorem on an actual triangle-free rank-$q$ extremizer excludes $L_{\rm loss}\le9$, without requiring a signing of $A$. In particular this holds through $C=12$ in the range $q\ge3$ using 93 and §6. At $q=7$ the lower bound on loss is eleven. A local sum of charges, such as the quantity bounding the loss minus one in 93 §6, must first be converted to a bound on this actual loss.

At loss nine both gains must be four and $|A|=M(q)$. Only **if $A$ admits a good signing** do we now have two particular extremizers on its labels. Recompute the bare edges in $A$ and keep them with either sign of marked edges. Every triangle is split, so both graphs are triangle-free and their independent sets are intrinsically safe. Each therefore satisfies §§3–5 separately at the same order.

In particular every good signing of such a full-order remainder has the following restrictions.

* Every marked edge must be the only edge of its sign on some triangle. Otherwise erase it from the side retaining it. That side still hits every triangle and retains all bare edges, contradicting criticality. More strongly, **every** critical anchor set for that edge on its side contains the tip of such a triangle. Indeed the two ends and those anchors would otherwise be a safe $(q+1)$-set, since the only possible side edge on them is the erased edge.
* In the link at each vertex, restrict to its marked neighbours. Colour these neighbours by their spoke sign. From each neighbour $a$ there is an arc to an opposite-coloured $b$ whose link edge $ab$ has the colour of $b$, by the preceding property. The two directions on an edge are incompatible. Following arcs in any nonempty such link gives an even cycle of length at least four. Thus marked degree one, two or three excludes a signable return at loss nine.
* Every nonedge on either side lies in a safe $q$-set of $A$, by §3 on that side. This includes each marked pair on the side omitting it.

No such signed structure follows from equality of orders alone. Nothing here forces a return of loss at most nine.

## 8. Scope, checks and hand-off to 111

**Paper results.** The graph constructions, the induction with $F$, the projection and support arguments, (4) and the host deductions are paper proofs. The finite site inequalities and the degree recursion have the reproducible checks below. The conditional alternatives of §4 test specific induced graphs, not a classification of all extremizers.

**Lean.** [Nine.lean](Nine.lean) imports only Init. In the namespace `Erdos151.RamseyRelative.Gap.Nine108`, `square_profile`, `cycle_profile` and `pentagon_profile` prove the three Boolean site inequalities by kernel reduction with no axioms. The `square_cap` and `cycle_cap` implications consume the stated restoration or hit bounds. The other three theorems prove the final addition count, the exterior order contradiction and the loss implication. These five reports use only a subset of `propext`, `Classical.choice`, `Quot.sound`. Compilation with warnings as errors, module replay and fresh replay with imports passed. The Lean file does not construct the input graphs or prove the full rigidity or Ramsey theorems.

**Reproduction.** Python 3.10+ with assertions on, Bash, and Lean 4.33.1 (release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). Run from the repository root.

~~~bash
set -eu
d=RamseyRelative/Parallel/108-nine
python3 -B "$d/check.py"
tmp=$(mktemp -d)
cp "$d/Nine.lean" "$tmp/"
(
  cd "$tmp"
  export LEAN_PATH="$PWD"
  lean -j2 -DwarningAsError=true -o Nine.olean Nine.lean
  leanchecker -v Nine
  leanchecker -v --fresh Nine
)
~~~

The Python program compares the edge lists with the Lean clauses, tests triangles and the permitted row disjointness, enumerates every site subset and separately branches on a maximum-degree vertex for every subset of available rows. For §3 it enumerates the actual old restorations instead of assuming (2). It also checks (3)'s pattern enumeration, the two degree calculations and the four finite witnesses. The independent-site histograms include the empty set.

| Sites | Counts in ascending size |
|---|---|
| §3, edge 13 | 1 13 56 106 95 37 4 |
| §3, neither optional edge | 1 13 57 114 115 58 13 1 |
| §3, edge 38 | 1 13 56 109 107 53 12 1 |
| §4, three pairings | 1 11 35 39 12 |
| §5, endpoint hits | 1 11 35 39 13 |

**Provenance.** The refreshed source `research/rr-94-synthesis` matched [87c8681278f2e15bf684953322c1deff75651eba](https://github.com/Drefetr/open-math-agents/commit/87c8681278f2e15bf684953322c1deff75651eba). The destination was absent. The isolated sparse checkout is based on that exact commit. A separate pre-publication refresh showed no source movement. The 59, 65, 69, [86](https://github.com/Drefetr/open-math-agents/blob/e08a0340ed6071ec9c944cd95fa985c14a8252fe/RamseyRelative/Parallel/86-forest/Merge.md), 92 and 93 readings used their immutable assignment pins. In particular the prepared merge of 86 needs the actual output data and is not invoked on an arbitrary return.

**First unresolved implication for 111.** The first starting rank left here is 11. Under (1) the old distance test is exhausted. On one fixed critical graph, combine the common-neighbour counts (10)–(11) of [Endpoints.md](Endpoints.md) with its matching test and the critical anchors forced by varying the seventh row. At an edge with two full degrees neither endpoint family can be hit inside $T$. For a special row passing the extra $E$ test in §4, retain all three pairings and the forced $(q-1)$-sets missing one pair and each proposed fourth row. A square-supported row never reaches that step, so a proof that assumes such an extra hit still needs an existence argument. On the host side carry the signed link-cycle obstruction only with an actual good signing. The general two-rank inequality and the unrestricted comparison remain open.
