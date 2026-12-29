# Erdős 151 · 54 · Thirteen points for three units of independence

**Full comparison at common-link cost ten, for all four types.** The extra point comes from a triangle-free construction. Write $M(k)$ for the largest order of a triangle-free graph with independence number at most $k$. Then

$$
\boxed{M(k+3)\ \ge\ M(k)+13\qquad(k\ge3).} \tag{1}
$$

In particular the three consecutive gaps ending at $C\ge6$ cannot all be four. This three-step bound uses no improved one-step hypothesis.

**Host theorem.** Let $G$ be a finite $K_4$-free graph of order $n$ with safe cap $C\ge6$. Let $D$ be three independent roots and $F=V(G)\setminus D$. Use a good signing on $F$ with ambient markings and take either side $H$. Suppose $X\subseteq F$ contains every bare neighbour of the roots and meets every edge of every root link omitted from $H$. Then

$$
n\le M(C)-10+|X|.
$$

In particular $|X|\le10$ gives a triangle-free comparison of the full order. For three identical full minimal ten-clause links take $X=B\cup A$, with $B$ the bare union and $A$ any minimum opposite cover. **Every** side and cover works at cost ten, with arbitrary overlap in $B$. At $n=M(C)+1$ this excludes the proposed host.

Sections 1–2 prove the comparison. Sections 3–5 give the requested local tests at the old equality and transfer them to cost eleven. Section 6 gives a sufficient test that keeps an old side. Section 7 gives a conditional gain of fourteen.

## 1. A fifteen-vertex graph with four attachment classes

Use seven vertices $W=\{0,\ldots,6\}$ inducing the pentagon $0,5,2,3,6,0$ and the disjoint edge $14$. Add independent groups $P=\{p_0,\ldots,p_3\}$ and $Q=\{q_0,\ldots,q_3\}$. Strings denote sets of digits. Use the following neighbours in $W$.

| Index $i$ | $p_i$ | $q_i$ |
|---|---|---|
| 0 | 01 | 012 |
| 1 | 024 | 34 |
| 2 | 345 | 135 |
| 3 | 156 | 246 |

The only cross edges $p_i q_j$ have $ij$ in $01,03,12,20,31$. This finishes the graph $L$. Each displayed neighbourhood is independent and the two entries at any cross edge are disjoint, so $L$ is triangle-free. Put $R_0=\{0,1,2\}$ and $S_0=\{3,4,5\}$. The four disjoint groups $P,Q,R_0,S_0$ are each independent.

The needed bounds are

$$
\alpha(W)\le3,\quad
\alpha(L-P),\ \alpha(L-Q),\ \alpha(L-(R_0\cup S_0))\le4,\quad
\alpha(L)\le5. \tag{2}
$$

A vertex set inside $\alpha$ denotes its induced graph. The pentagon and edge give the first bound. For the others the following table lists the vertices of $W$ left available after taking a pair or triple in one group.

| Indices | 01 | 02 | 03 | 12 | 13 | 23 | 012 | 013 | 023 | 123 |
|---|---|---|---|---|---|---|---|---|---|---|
| $P$ | 356 | 26 | 234 | 16 | 3 | 02 | 6 | 3 | 2 | $\varnothing$ |
| $Q$ | 56 | 46 | 35 | 026 | 015 | 0 | 6 | 5 | $\varnothing$ | 0 |

Each pair leaves independence at most two, each triple at most one, and all four leave nothing. This proves the two single-group deletion bounds. The cross edges $03,12,20,31$ match the eight group vertices, so at most four of them are selectable. If vertex 6 is selected, indices 3 in both groups are blocked and $01,12,20$ match the other six. This proves the bound after deleting $R_0\cup S_0$.

For the full graph, taking up to two group vertices allows at most three more in $W$. Taking three includes a same-group pair and allows at most two more. Taking four including a same-group triple allows at most one more. With two from each group the only compatible choices of index pairs $(P,Q)$ are $(03,02),(12,13),(13,03),(23,23)$, leaving respectively $4,1,3,0$ as single available vertices of $W$. This proves (2).

## 2. Replacing an edge and applying the gain

Use the two witnesses of [48, Gap](../48-synthesis/Gap.md) in a triangle-free graph $J$. Take an edge $cd$, let $K=J-\{c,d\}$ and put $U=N_J(c)-\{d\}$, $V=N_J(d)-\{c\}$. Choose distinct $z,w\in U\cup V$ such that

$$
R=N_K(z)\setminus(U\cup V),\qquad S=N_K(w)\setminus(U\cup V),\qquad R\cap S=\varnothing .
$$

A four-cycle supplies $cd$ and its other two vertices, which are adjacent. In the absence of four-cycles, a vertex $c$ of degree at least three supplies distinct neighbours $d,z,w$. A common neighbour of $z,w$ in $K$ would give a four-cycle.

Keep $K$ and attach $L$ by giving all vertices of $P,Q,R_0,S_0$ respectively the rows $U,V,R,S$ in $K$. Vertex 6 has empty row. The rows are independent, distinct classes have disjoint rows, and each class is independent. Thus the output is triangle-free.

Let $I$ be the $K$ part of an independent set. Compare what can be taken in $L$ with what can be appended to $I$ in the original $J$.

| Behaviour of $I$ | Available bound in $L$ | Gain in $J$ |
|---|---:|---:|
| Meets both $U,V$ | 3 | 0 |
| Meets exactly one of $U,V$ | 4 | 1 |
| Misses both and meets both $R,S$ | 4 | 1 |
| Misses both and misses at least one of $R,S$ | 5 | 2 |

The two middle cases allow the endpoint whose row is missed. In the last row, if $I$ misses $R$, it excludes $z$ and all neighbours of $z$ in $K$. Add $z$ and the endpoint of $cd$ not adjacent to it. Use $w$ for a miss of $S$. By (2) the new independence number is at most $\alpha(J)+3$, and the order is $|J|-2+15=|J|+13$.

For $k\ge3$ an extremizer $J$ of order $M(k)$ has the required witnesses. Indeed $M(k)\ge8+4(k-3)>5k/2$ by the eight-cycle with antipodes joined and the proved four-point step of [Gap](../48-synthesis/Gap.md). The eight-cycle graph has no independent four since the only possibilities on the cycle take alternating vertices. A triangle-free graph of maximum degree at most two has independence at least two fifths of its order by its path and cycle components. This proves (1). For a smaller input lacking the witnesses one can always use an extremizer at the same cap and trim the output. In the proposed cost-ten equality, the input $T$ itself would be extremal, so the replacement applies directly to $T$.

For the host theorem, a bare edge is in no triangle, a marked edge is in a triangle, and a safe set avoids bare edges and triangles. Each triangle in $F$ sees both signs. Hence $H$, which includes every surviving bare edge and one sign of the marks, is triangle-free and every independent set in it is ambient-safe. An independent set in $T=H-X$ can take **all three** roots safely. No bare contact remains, a triangle at one root would require a link edge missed by the cover and absent from $H$, and no triangle uses two roots. Therefore

$$
n-3-|X|=|T|\le M(C-3)\le M(C)-13.
$$

This is the only step of the main argument needing host structure. No smaller-cap host comparison, minimality, pair premise, or first-failure order is required. The comparison permits arbitrary reconstruction. It places no bound on changes to a prescribed side.

## 3. The simultaneous cover choices at either equality

In §§3–5 assume $n=M(C)+1$, $C\ge8$, and three identical full balanced minimal inconsistent links as in the question. Put $|B|+q=10+\epsilon$ where $\epsilon=0$ or $1$.

* At $\epsilon=0$ set aside (1) and use only the older bounds. These are conditional deductions for the original equality test, which §2 rules out.
* At $\epsilon=1$ use (1). This gives the same restrictions, with the indicated changes, at the first cost still open.

Write $k=C-3$, $B_r$ for each bare neighbourhood, $B=\bigcup_{r\in D} B_r$, $Y$ for the common marked support, and $E,O$ for the retained and opposite rim edges on $Y$ in a chosen orientation. Every marked spoke participates since no triangle uses two roots. The full link is $G[Y]$ and $B$ is disjoint from and anticomplete to $Y$ since a bare spoke cannot occur in a triangle. Put $Z=F\setminus(B\cup Y)$.

By [48, Bridge §§1,5](../48-synthesis/Bridge.md) and for $\epsilon=1$ also (1), we have $M(C)-M(k)\ge12+\epsilon$ and $M(C)-M(k-1)\ge18$. Every $T=H-(B\cup A)$ has order $n-13-\epsilon$ and independence at most $k$ by the host argument in §2. Consequently

$$
 |T|=M(k),\qquad \alpha(T)=k,\qquad M(C)-M(k)=12+\epsilon,\qquad M(k)-M(k-1)\ge6-\epsilon .
$$

The last three single steps are each at least four, so their multiset is $4,4,4+\epsilon$. Every vertex in $T$ has degree at least $5-\epsilon$ by removing its closed neighbourhood.

For each minimum cover $A$ of $O$, write $D_A=Y\setminus A$. The choices of $D_A$ are the products of maximum independent sets in the following path factors, with $P_j$ a path on $j$ vertices. These follow from [44, Links §1](https://github.com/Drefetr/open-math-agents/blob/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links/Links.md) or the explicit table in §5.

| Type | $O$ | $q$ | Choices per side | Single exchanges per side |
|---|---|---:|---:|---:|
| Two pentagons | $P_3+3P_2$ | 4 | 8 | 12 |
| Four paths | $2P_3+P_2$ | 3 | 2 | 1 |
| Short matching | $2P_3+P_2$ | 3 | 2 | 1 |
| Long matching | $P_4+2P_2$ | 4 | 12 | 20 |

A $P_3$ keeps its ends, a $P_2$ keeps either end, and a $P_4$ in path order keeps $13,14,24$, with exchanges only between successive entries. Thus the swaps form respectively a cube, a single edge, a single edge and three squares in a path with corresponding vertices joined. In the last case there are $3\cdot4+2\cdot4=20$ edges. An exchange always uses an edge of $O$. In particular there is no exchange at the middle edge of the $P_4$.

## 4. Shared centres and every missed near

Fix an exchange, writing the two kept sets as $D_0+x,D_0+y$ and $U=H[Z\cup D_0]$. The two completions are $U+x,U+y$ of order $M(k)$ with rows $X_x,X_y$ into $U$. A top in $U$ is an independent $k$-set and a near is an independent $(k-1)$-set, whether extendible or not. Tops exist since $|U|=M(k)-1>M(k-1)$. Both rows are independent and hit every top. In fact **any two** independent top transversals in $U$ intersect and together miss a near. Otherwise join two new vertices on disjoint rows, or leave them nonadjacent if together they hit every near. Either gives $M(k)+1$ vertices at cap $k$. This argument includes all subrows that remain transversals. It does not imply uniqueness.

In particular $P_{xy}=X_x\cap X_y$ is nonempty. It consists exactly of the common $H$-neighbours of $x,y$ in $F$. Such a neighbour lies outside $B$ by anticompleteness and outside $Y$ by $K_4$ exclusion with a root. Hence $P_{xy}\subseteq Z$ is fixed through all swaps of that edge. Its members are pairwise nonadjacent even in $G$, again by $K_4$ exclusion.

The following describes the entire family of missed nears on the **same** exterior $H[Z]$. For every independent $D'\subseteq D_0$ in $H$ avoiding $X_x\cup X_y$, put

$$
Z'=Z\setminus N_H(D'\cup\{x,y\}).
$$

Then $\alpha(H[Z'])\le k-1-|D'|$ by appending $D'$ and $x$ in the first completion. Equality holds for at least one such $D'$ for each swap. All missed nears are exactly $I=D'\cup I'$ for those equality choices and **all** maximum independent sets $I'$ of $H[Z']$. Indeed a missed near splits this way and the converse is direct. Equivalently $I+x+y$ ranges over the independent $(k+1)$-sets of $H[U\cup\{x,y\}]$ (using $U$ also for its vertex set). Each has just $xy$ as a rim edge, since each completion omits every opposite edge on its kept labels.

There are two further host restrictions.

* For every such $I$ and every $z\in P_{xy}$, either $z$ has an $H$-neighbour in $I$, or $I$ contains distinct $u,v$ with $xu,zu,yv,zv$ all opposite marks. Indeed if $I+z$ is independent, then $I+x$ and $I+z$ are separately safe with all three roots. The union with the roots has size $C+1$, so some conflict uses both $x,z$. Their edge is marked and $z$ has no root contact. Thus there is a triangle $xzu$ with $u\in I$ and both other edges omitted. Repeat with $y$. Equality $u=v$ makes a $K_4$. Both witnesses lie in $Z$ because no opposite edge from $x$ or $y$ to $D_0$ survives.
* For each end, say $y$, some $z\in P_{xy}$ and $w\in Z$ have $yw,zw$ opposite and $xw$ absent in $G$. In fact $X_y\setminus X_x$ cannot hit all tops, since it is disjoint from $X_x$. Take a top missing that difference. It meets $X_y$ only in shared centres. Appending $y$ and the roots gives size $C+1$. No bare edge to $y$ occurs, since any retained contact on that top is a shared centre and hence marked. No triangle with a root occurs. A triangle through $y$ and two top vertices must use a retained contact $z$ by the signing. Its other vertex $w$ cannot also be a shared centre. Thus $yw,zw$ are opposite, and $xw$ would complete a $K_4$. As above $w\notin D_0$. Reversing $x,y$ gives the other direction, possibly with a different centre.

These statements hold for every choice of the untouched factors on each side. In the pentagon case, for instance, each of the three exchange edges has one fixed set of centres, and the two restrictions on it must hold for all four choices on the other edges. They do not require a single near to witness different swaps.

## 5. Signing deletions, degrees and paths

**All spoke choices.** Delete any $t\in Y$ instead of $D$. For each root $r$ choose its retained spokes $U_r\subseteq Y-\{t\}$ independently. The exact condition is that $U_r$ is independent in $E$ and covers $O-t$. Such sets exist by clause minimality, since deleting $t$ drops an incident clause. The other spokes receive the opposite sign. The triangles at distinct roots impose no joint clause. With ambient markings each resulting side $J$ has order $M(C)$ and independence at most $C$. This also holds for the complementary side with all spoke choices complemented on $Y-\{t\}$.

The minimum-cover choices have an exact relation to these restorations. Always $|U_r|\ge q-1$. Taking all $U_r=A-\{t\}$ with $t\in A$ works exactly when $t$ hits all of $E[A]$. In this case deleting the closed neighbourhood of the three roots in $J$ leaves exactly $T$. Conversely each common choice of size $q-1$ recovers such a cover.

Here are representatives for the chosen orientation, using the link types of [44, Links](https://github.com/Drefetr/open-math-agents/blob/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links/Links.md). Vertices are digits starting at 0. The permutations with image strings $056781234$, $01326745$, $23014657$, $23014657$ respectively exchange the signs in the four rows. The last two columns also give disjoint rows for §6.

| Type | $E$ | $O$ | Row 1 | Row 2 |
|---|---|---|---|---|
| Pentagons | 01 04 23 56 78 | 05 08 12 34 67 | 026 | 1357 |
| Four paths | 02 04 13 15 67 | 03 06 12 17 45 | 01 | 2346 |
| Short matching | 01 24 26 35 37 | 04 05 16 17 23 | 027 | 134 |
| Long matching | 04 17 23 26 35 | 01 05 16 24 37 | 027 | 134 |

For the pentagons every $A$ consists of 0, one of 12, one of 34 and one of 67. The first two binary choices $13,14,23,24$ give respectively the internal edges $01$, both $01,04$, just $23$, or just $04$. Thus all eight covers occur. In the next two types each cover has just one internal edge. In the last type choose $01,06,15$ as the three covers of the path $5,0,1,6$ and one end of each of $24,37$. With $06$ or $15$ all internal edges have a common endpoint (if the choices include 2 and 3 they give $23$ and respectively $26$ or $35$). With $01$ the only incompatible case is $0147$, containing disjoint $04,17$. Thus exactly eleven covers occur. The cover-swap analysis includes the twelfth as well.

**Degree bounds.** In $J$ the closed neighbourhood of an independent set of size $1,2,3,4$ has size at least $4,8,12+\epsilon,18$ respectively, by §3 and appending the set outside that neighbourhood. In particular, for every nonempty $D'\subseteq D$,

$$
\left|\bigcup_{r\in D'} B_r\right|+\left|\bigcup_{r\in D'} U_r\right|\ge3|D'|+\epsilon\mathbf{1}_{D'=D}.
$$

Using a common $q-1$ choice gives $|B_r|\ge4-q$ and $|B_r\cup B_s|\ge7-q$ for distinct roots. For every $v\in Y-\{t\}$,

$$
d_J(v)=d_H(v)-\mathbf{1}_{tv\in E}+|\{s:v\in U_s\}|.
$$

For $v\in U_r$ the signed pair bound reads

$$
 |B_r|+|U_r|+d_J(v)+
 |N_O(v)\setminus(U_r\cup\{t\})|\ge8. \tag{3}
$$

Indeed the last term counts the centres with both legs omitted on the marked edge $rv$. Outside the two closed neighbourhoods and these centres one may add $r,v$ to an independent set in ambient safety. The excluded size is the left side by triangle-freeness of $J$. This proves (3) by the two-step gap. Thus changing just one root's spokes changes the incidence count in the displayed degree formula while its private centres are computed with that root's own row. No common-assignment assumption enters (3).

**What persists under these changes.** Write $E_r=B_r\setminus\bigcup_{s\ne r}B_s$, $e_r=|E_r|$. For distinct $u,v\in E_r$ put $R_u=N_H(u)\cap Z$ and similarly $R_v$. These are their rows on **every** $T$ by anticompleteness. Their union hits every $k$-top of $T$. A miss could add $u,v$ independently in $H$ and then the other two roots safely, exceeding $C$. But every independent row on $T$ misses a top by extremality. Apply this to
$R_u\cup(R_v\setminus N_H(R_u))$, which is independent. A missed top therefore contains a vertex of $R_v$ adjacent to a vertex of $R_u$. Reversing the order gives a distinct top avoiding $R_v$. This forces a retained three-edge path through $Z$ and gives witnesses on both ends for each cover.

The path closes to a five-cycle through $r$ in **every** corresponding $J$, since both end spokes are bare and none of its vertices is deleted. The changed marked spokes cannot break it. Moreover

$$
                         |R_u\cup R_v|\ \ge\ 4+e_r-\epsilon .
$$

To see this, choose common spokes of size $q-1$. Apply the four-set bound to $u,v$ and the two roots other than $r$. Their closed neighbourhood consists of those four vertices, $r$, the $|B|-e_r$ contacts of the other roots, the $q-1$ common spokes' endpoints and $R_u\cup R_v$. These parts are disjoint because $B_r$ is independent and anticomplete to $Y$. The size is $14+\epsilon-e_r+|R_u\cup R_v|$, proving the bound. This argument applies independently to each orientation. With no exclusive pair the path test is empty, while the degree and cover tests and §2 still apply.

## 6. A sufficient test with no old changes

This separate observation works without the failure order or cost restriction. Keep the common links and signing. Call an independent $W'\subseteq B$ in $H$ admissible here if every two distinct nonadjacent labels of $H[B-W']$ belong to the same exclusive class $E_r$. Then any independent set avoiding $W'$ can clear its bare conflicts at cost at most one when returning the three roots. If it uses just one bare label, drop that label even if all three roots see it. If it uses more, omit their single common root. With no bare label there is no cost.

**Two disjoint admissible sets suffice.** Use them with the respective disjoint marked rows of §5, joining the two new sites. Each marked row is independent in $E$ and misses just one edge of $O$, different for the two rows. Take a third site, isolated from the first two, reusing the first bare set with a marked row missing a third opposite edge. To obtain that row, drop the third clause and solve the rest. The dropped clause must fail by inconsistency, giving the required independent set of retained spokes. Bare and marked parts do not interfere. Thus the output is triangle-free.

An old independent set missing one row can pay the bare cost above, drop at most one more label for the missed opposite edge, and return the remaining roots. Its size is at most $C-1$. Missing any two rows leaves no opposite edge, so its size is at most $C-2$. These bounds suffice since the new sites contain an edge.

**Two admissible sets whose union is $B$ also suffice**, even with overlap. Use the same construction leaving all three new sites mutually nonadjacent. The triple test holds since an old set missing all three can return all roots at no cost. This works with both sets equal to $B$ when $H[B]$ is independent, in particular when no label is exclusive (any two incidence sets of size at least two intersect). It also works when a label $b$ incident to exactly two roots meets every edge of $H[B]$. Take $B-\{b\}$ and $B\setminus N_H(b)$. All neighbours of $b$ in $B$ are exclusive to the third root since two bare contacts of the same root cannot be adjacent.

## 7. A conditional fourteenth point for the next cost

For a triangle-free graph $J$ keep $cd,K,U,V$ as in §2. Suppose there are **four** distinct $z_i\in U$ whose rows $R_i=N_K(z_i)\setminus(U\cup V)$ are pairwise disjoint. For instance it suffices that $c$ have degree at least five and lie on no four-cycle. Then one can gain **fourteen** at an independence cost of three.

Remove $c,d$ and install sixteen vertices, indices modulo four.

* The $u_i$ induce a four-cycle in index order. The $v_i$ induce the two opposite pairs $v_i v_{i+2}$. Join $u_i v_i$ for each $i$.
* Add independent groups $a_i$ and $b_i$, with cross matching $a_i b_{i+2}$. Both copies of index $i$ see $u_i,v_{i-1},v_{i-2}$.
* The $a$ and $b$ groups see $U$ and $V$ respectively in $K$. Give $u_i,v_{i+1}$ row $R_i$.

The four-cycle with the $v$ vertices is triangle-free. The displayed neighbourhood of each copy is independent and opposite indices have disjoint such neighbourhoods. Each external row class is independent and different classes use disjoint rows. Thus the output is triangle-free.

Let $D'$ be the selected $u,v$ vertices in an independent set. It has size at most three. Each of the two groups contributes at most two, and two selected $u$ vertices are opposite and leave only an opposite pair of $v$ vertices. At least $|D'|$ indices of both copy groups are then blocked. With no $v$ this is immediate. Two selected $v$ vertices have consecutive indices and block three. One $v$ blocks two consecutive indices and two selected $u$ vertices would block opposite indices.

If the old part meets both $U,V$ it therefore takes at most three sites, and if it meets just one it takes at most four sites and can regain one endpoint in $J$. If it misses both, let $h$ count the distinct row **indices** used by $D'$. At most $4+h$ sites are taken. Indeed the matching limits the copies to four when $h=|D'|$. A repetition requires $u_i,v_{i+1}$, blocking both indices $i,i+2$, so at most two copies remain selectable by the matching and at most five sites in total. In $J$ one can now add $d$ and the $h$ corresponding $z_i$ to the old part. They are mutually independent and every necessary row is missed. The resulting bound is $\alpha(J)+3$ with order $|J|+14$.

Consequently a cost-eleven failure at order $M(C)+1$ would require $M(C)-M(C-3)=13$ and **no** cap-$C-3$ triangle-free extremizer could have such an edge and four witnesses. This argument does not guarantee those witnesses.

## 8. Hand-off and verification

**To synthesis.** In [Bridge §§1,5](../48-synthesis/Bridge.md) take the maximum of the old loss bounds and

$$
                 4j+\lfloor j/3\rfloor \qquad (C-j\ge3).
$$

Apply (1) in triples and the four-point construction for the remainder. Retain any stronger bounds already available. For three returned roots the sufficient loss is now 13, so in the common-link table $\lvert B\rvert-f$ may be **six** at $q=4$ and **seven** at $q=3$, with the same simultaneous forest hypotheses for a saving $f$. In particular the first open unadjusted cost here is eleven. At that cost one compatible forest edge still suffices. In the absence of such a saving, test whether the shared centres of §4 and the signed restrictions of §5 force a triangle-free extremizer admitting §7 or another gain of fourteen. The existence of such a gain in general remains open here.

All arguments use paper proofs. The finite checks below independently verify the two explicit graphs and link tables. There is no computational nonexistence claim, no new kernel-checked result and no inference from a bounded search. The earlier Lean check of the six-site construction in 48 does not certify either new construction. Nothing here asserts the general $M_4(C)=M(C)$ or a uniform edit budget. No minimization of the host or smaller-cap host induction is used anywhere.

**Replay.** Run from the repository root with Bash, GNU timeout and Python 3.12 (tested on 3.12.16). The limits are 256 MiB virtual memory, 15 CPU seconds and 30 wall seconds. Only a successful complete run with the displayed output verifies the checks. A timeout or incomplete run is unknown.

~~~bash
set -eu
(
  unset PYTHONOPTIMIZE
  ulimit -v 262144 -t 15
  timeout 30 python3 -B RamseyRelative/Parallel/54-joint/check.py
)
~~~

~~~text
15 sites 33 edges 16 patterns independent counts [1, 15, 72, 140, 113, 30]
16 sites 38 edges 64 patterns independent counts [1, 16, 82, 176, 168, 64, 8]
Pentagons both signs 4 8 12 8
Four paths both signs 3 2 1 2
Short matching both signs 3 2 1 2
Long matching both signs 4 12 20 11
~~~

[The checker](check.py) uses the edge lists of §§1,7 and the link table of §5. It checks every triple for triangles and every vertex subset for independence, counting independent sets by size from zero. For every possible subset of row classes met by the exterior it bounds the maximum compatible site count by three plus the guaranteed refill. This includes patterns that may be impossible in a particular exterior. For each signed link it enumerates all covers, their exchanges and all spoke assignments after each label deletion in both orientations. The four numerical columns are $q$, minimum covers, exchanges and minimum covers realized by a common assignment. The code needs no search choices or external input files.

**Provenance.** The refreshed source [research/rr-48-synthesis](https://github.com/Drefetr/open-math-agents/tree/ef91ca1297a9101534ebece183f110f9645d2282) was exactly the reference `ef91ca1297a9101534ebece183f110f9645d2282`, with no changes. Git transport failed certificate validation, so the isolated branch `research/rr-54-joint` was created through GitHub at this SHA after checking it was absent. Source readings included [README](../48-synthesis/README.md), [Bridge](../48-synthesis/Bridge.md), [Gap](../48-synthesis/Gap.md) and [Eight §7](../48-synthesis/Eight.md). Earlier inputs were read separately at their pins.

* [44, Links and README §1](https://github.com/Drefetr/open-math-agents/tree/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links) for the link types, opposite-edge rows and signing exchanges.
* [40, README §§2–4,9](https://github.com/Drefetr/open-math-agents/blob/f6a3177cd7ef5834c9e716a8b5f224a1efea1e78/RamseyRelative/Parallel/40-one/README.md) for covers, paths and simultaneous demands.
* [39, Balanced §§1–3](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md) for the exterior witnesses and earlier merge.
