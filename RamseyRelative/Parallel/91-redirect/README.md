# 91 · Matching two exposures in the eleven-site construction

**The balanced comparison is still open.** Here is a new necessary condition for its failure. Write $M(r)$ for the maximum triangle-free order at independence cap $r$, and $m=M(p)$. Assume

$$
 p\ge10,\qquad M(2p+1)<2m+p+6. \tag{E}
$$

In every edge-minimal triangle-free extremizer at $p$ the maximum degree is at least eight. **On every edge incident to a vertex of degree at least eight there are at least five distinct choices of the entire critical anchor set.** Each such vertex $c$ belongs to at least $5d(c)$ distinct independent $p$-sets. There are also quadratic overlap requirements on the rows at each exposure (§§5–6).

**[Four.md](Four.md) proves the fifth choice** by treating exactly four exterior tops. It also gives a nonextremal obstruction to the narrower transversal dichotomy. The proof through four choices is retained below.

The construction giving this restriction works with two different graphs. Its exact matching test uses a single bijection for the whole table. There are three improvements over [65 §4](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md).

* The required full-row disjointness pairs differ between the two columns. The literal split rule still forces the four matched anchor traces to agree exactly.
* Either five-set can return both extra witnesses in one copy. In that case the traces of 1 and 4 may overlap arbitrarily.
* A row can certify a rank drop by hitting every maximum of the exterior. Swapping a small such row with spare anchors lets three transversals do the work of four. This forces at least four choices of the anchor set at high degree.

Sections 1–7 below give the initial paper arguments. [Four §6](Four.md#6-reproduction-and-proof-scope) gives the additional finite proof and Lean scope for the strengthened bound. Section 8 describes the finite and Lean checks separately.

## 1. Inputs and output

Take disjoint finite triangle-free graphs $J_l,J_r$ with independence at most $p$. In each, independently, expose an edge $cd$ and write

$$
 E=J-\{c,d\},\quad L=N(c)-\{d\},\quad D=N(d)-\{c\},\quad
 T=V(E)\setminus(L\cup D),\qquad R(z)=N(z)\cap T\quad(z\in L\cup D).
$$

Choose an independent $(p-1)$-set $I$ in $T$. Call any such set a **top of $T$**. This is the exact independence number of $T$ since $c$ can be added. The existence of $I$ is equivalent to criticality of this edge at cap $p$, by deleting $cd$ and taking both ends. For an edge-minimal extremizer it holds at every edge. In particular $\alpha(J)=p$ on the actual input. Each $R(z)$ is independent and meets every top, since a missed top could take $z$ and the opposite endpoint. A set meeting every top will be called a transversal here.

**Two-input lemma.** Under the site and matching tests in §§1–2,

$$
 \boxed{M(2p+1)\ \ge\ |J_l|+|J_r|+p+6.} \tag{1}
$$

First use precisely the four digits of 65, with independent choices $R_i=R(z_i)$ on each input. The tests also work with arbitrary independent digit rows $W_i\subseteq T$ when the corresponding return is justified. On each side the letters $c,d$ stand for the rows $L,D$.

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

Retain the two $E$'s. For a bijection $\pi:I_l\to I_r$ add all edges $xy$ with $y=\pi(x)$ and independent vertices $f_x$ adjacent just to $N_{E_l}(x)\cup N_{E_r}(y)$. Install the sites with the indicated rows and edges, with no site seeing any $f_x$. There are $|J_l|+|J_r|-4+(p-1)+11$ vertices.

Write $A_i=W_i^l\cap I_l$ and $B_i=\pi^{-1}(W_i^r\cap I_r)$. The exact triangle tests beyond independence of the rows are

$$
\begin{array}{ll}
 W_i^l\cap W_j^l=\varnothing & ij=12,13,34,\\
 W_i^r\cap W_j^r=\varnothing & ij=12,24,34,\\
 A_3\cap B_2=\varnothing.&
\end{array} \tag{2}
$$

Indeed each site neighbourhood inside the table is independent. Reading off adjacent numeric entries gives exactly these two lists. Adjacent letters on one side differ, letters avoid digits, and $L,D$ are disjoint independent rows. Site 1 alone could contain a matching edge in its row. No $f_x$ sees an anchor, and its original neighbourhoods are independent. These observations also prove necessity of the three tests. In particular a 24 overlap off the anchors is allowed on the left, and a 13 overlap off the anchors on the right.

## 2. An exact refill test and one matching

Let $F$ be the independent set of sites used. Call the unions of **all** selected rows $U_l,U_r$ in the two copies. Put

$$
 h(F)=1+\#\{\text{columns containing }c\text{ or }d\},\qquad
 e(F)=\max(0,|F|-h(F)).
$$

Discard sites and forget the matching edges. Keep the old selection in both $E$'s and replace each selected $f_x$ by exactly one unused mate. Either unused mate is compatible with the old nonanchors by the definition of $f_x$, and the lists are independent. Every column counted after the initial one in $h$ can regain an endpoint since refills stay in $T$.

A request specifies extra rows $Q_l,Q_r\subseteq T$ to keep missed. A blank request has empty row. In a requested column both letters must occur. Missing $R(z)$ then permits $z$ and its opposite endpoint. More generally missing a transversal leaves at most $p-2$ selected there, giving the same extra unit of slack. For two extras in one column, two distinct witnesses from the same one of $L,D$ with both rows missed permit both witnesses and their common opposite endpoint. These gains include the ordinary endpoint allowance once. Equivalently one may certify $b$ extras in a two-letter column by $\alpha(T-Q)\le p-1-b$. Require at least $e(F)$ extras. Then the refilled old part has size at most $2p-(h(F)-1)-e(F)$, proving (1) after the sites are counted.

**One actual selection.** It must already miss $Q_l,Q_r$. On a pair $x,y=\pi(x)$ let $a,b$ record old membership, $u,v$ requested membership and $g$ selection of $f_x$. The exact remaining condition is

$$
 g\ \Longrightarrow\ (\neg a\land\neg u)\ \lor\ (\neg b\land\neg v).
$$

If $g$ is false there is no insertion, even if both mates are requested. If $g$ is true and neither mate is requested, the matching guarantees an unused one. With only a left request the right mate must be unused, and conversely. The condition applies independently on each pair after the original matching is fixed.

**All selections with these sites.** For a fixed request, exact conditions for keeping the requested rows missed are

$$
\begin{aligned}
 Q_l&\subseteq U_l,\qquad Q_r\subseteq U_r,\\
 x\in Q_l &\Longrightarrow y\in U_r,\qquad
 y\in Q_r\Longrightarrow x\in U_l,\\
 &\neg(x\in Q_l\ \land\ y\in Q_r)\qquad (y=\pi(x)).
\end{aligned} \tag{3}
$$

The first line is necessary even when no gadgets are selected, by testing a single old vertex outside its site union. For the other lines take all gadgets and on each pair take one old mate outside the site unions whenever possible. This is a legal selection since the old vertices are anchors. On any such pair both mates will be occupied after refill. Where both were excluded exactly one must be used. This proves necessity and, by the actual-selection test, sufficiency. In particular it is the **entire opposite union** that matters. An anchor excluded by one selected site need not be excluded by the site displaying the requested digit.

**Hall formulation.** For each of the 26 demanding sets below list eligible plans, including the required gains and the first line of (3). Plans may use other witnesses whose rows are covered by the site unions. Choose one plan per set. Make a bipartite graph on the two lists by allowing a pair just when site 1 and the last two lines of (3) hold for **every** chosen plan. Test $|N(X)|\ge |X|$ for every $X\subseteq I_l$. Accept if one list of plans passes. This is exact for menus fixed by the sites with covered rows. Even a choice adaptive to the old anchors and selected gadgets must work for the single all-gadget selection above, forcing a uniform compatible plan for that $F$. Different $F$ may request different returns, all using that same $\pi$.

For menus depending on old nonanchors there is also a finite exact version. For each $F$ enumerate each pair of independent old nonanchor selections avoiding the corresponding $U$. Delete plans whose requested rows meet them. For each candidate matched pair enumerate legal bits $a,b,g$ using the old neighbours and the site exclusions, including $g=0$. A gadget is available exactly when neither mate has an old nonanchor neighbour. If it is available the all-gadget test still applies on that pair. Otherwise at most one old mate can be selected, and each available mate must be tested for a fixed request. For fully adaptive requests one can instead forbid every **partial matching** supporting a joint bad bit pattern for which no plan passes the actual-selection test. Enumerating complete matchings and bit patterns suffices for this last test. The simpler Hall test above is the one used here. None of these conditions is claimed necessary for the order inequality.

## 3. Solving the literal rule

There are $1,11,37,48,22,2$ independent site sets of sizes zero through five, with none larger. One way to reproduce the list is to branch on the last available site, excluding it or including it and deleting its remaining neighbours. Of these sets only the following have $e(F)>0$. Each ordinary line gives one extra. Both five-sets require two.

| Extra | $F$ |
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

For the literal requests $Q=W_i$ the exact solution subject to (2) is

$$
 A_i=B_i\ (1\le i\le4),\qquad
 A_2\cap A_3=\varnothing,\qquad A_1\cap A_4=\varnothing. \tag{4}
$$

To see the force of the unions in (3), the following entries already suffice.

| Sets | Implication |
|---|---|
| 0359, 678A | $A_1\subseteq B_1$, $A_2\subseteq B_2$ |
| 127 | $A_3\subseteq B_2\cup B_3$, hence $A_3\subseteq B_3$ by site 1 |
| 348A, 478A | $A_4\subseteq(B_1\cup B_4)\cap(B_2\cup B_4)=B_4$ |
| 039A, 389A | $B_1\subseteq(A_1\cup A_3)\cap(A_1\cup A_4)=A_1$ |
| 016 | $B_2\subseteq A_2\cup A_3$, hence $B_2\subseteq A_2$ by site 1 |
| 023A, 4578 | $B_3\subseteq A_3$, $B_4\subseteq A_4$ |

For **34589** both columns are $14cd$ as sets. The left 1 and right 4 redirects are both supported and conflict exactly on $A_1\cap B_4$. For **3489A** site 5 is replaced by A. Both columns are again $14cd$, so the very same conflict must be avoided here too. Conversely every requested digit appears on both sides in its line, proving sufficiency. Thus with (2) each individual trace code (the set of digits seeing an anchor) is empty or a singleton, and a matching exists exactly when these five classes exhaust both lists and the five class sizes agree. Taking identical copies and the identity recovers 65 (4).

Even allowing either displayed digit in a two-letter column for a single extra does not escape this conclusion. For the four potentially ambiguous sets of the implication table, first use the other six sets (127, 348A, 478A, 039A, 389A, 016), which each force the indicated digit. At 0359 left 3 cannot redirect into $B_1\subseteq A_1$. At 678A left 4 cannot redirect into $B_2$ since $A_4\subseteq B_4$. At 023A right 1 cannot redirect into $A_3$, and at 4578 right 2 cannot redirect into $A_4\subseteq B_4$. Here every digit trace is nonempty since its row hits $I$. In either five-set a split using the same digit twice conflicts on its nonempty trace, and either opposite-digit split needs 14 disjointness.

**Same-side return.** If $z_1,z_4$ are distinct members of the same endpoint row on the left, request their union on the left for 34589 and also for 3489A. For each set redirect the whole $A_1\cup A_4$ to the right, restore both witnesses and their opposite endpoint on the left, and one endpoint on the right. The right-hand version works as well. With all ordinary requests unchanged, (4) loses just its last condition. In the class-size test the additional code $14$ is allowed. This version needs the two actual witnesses or a two-unit rank certificate. Two arbitrary transversals can coincide and give only one unit.

## 4. A swap of spare anchors

Here is a second use of (3) that keeps the eleven sites but changes the digit rows. Use two copies of one exposure. Suppose $X,Y,Z$ are independent transversals in $T$, with

$$
 X\subseteq I,\quad X\cap(Y\cup Z)=\varnothing,\quad I\cap Y\cap Z=\varnothing,\quad
 |I\setminus(X\cup Y\cup Z)|\ge |X|. \tag{5}
$$

Then (1) holds. Choose $P\subseteq I\setminus(X\cup Y\cup Z)$ of size $|X|$. Use $W_1=W_4=X\cup P$, $W_2=Y$, $W_3=Z$. Swap $X$ and $P$ by any bijection and its inverse, fixing the remaining anchors. Test (2) holds. Request only $X$ for either digit 1 or 4, and request $Y,Z$ for 2,3 respectively. For each ordinary line both columns contain the digit, so (3) holds. For 34589 the left request at $X$ redirects into $P$ on the right and the right request at $X$ redirects into $P$ on the left. These use different pairs. For 3489A the same two unions $X\cup P$ occur and the same two redirects work. This proves the claim. Identity matching would fail the simultaneous $X,X$ request.

More generally on different inputs take $X_l,X_r$ and spare lists $P_l,P_r$ of sizes $|X_r|,|X_l|$ respectively, with the same disjointness. Match $X_l$ onto $P_r$ and $P_l$ onto $X_r$. It suffices to match the remaining 2 and 3 traces by digit and then match the unused anchors. The sizes of the two $X$'s need not agree.

## 5. Quantitative obstructions on an exposed edge

Assume (E) and take **any** triangle-free graph of order $m$ and cap $p$ admitting the specified exposure. In this section $I$ can be any top of $T$. Put $s=|L|$ and interchange endpoints to apply every conclusion to $D$ as well. All the following are necessary, since (1) on two such inputs contradicts (E).

**Overlaps among actual witnesses.** Form a graph on $L$ by joining $z,w$ when their rows in $T$ are disjoint. A four-set with at least five edges here would have at most one overlapping pair. Use that pair (or any pair if none overlap) as 1,4 and the others as 2,3 in the same-side return. Hence every quartet contains at least two overlapping pairs. In particular, for $s\ge4$,

$$
 \#\{\{z,w\}\subset L:R(z)\cap R(w)\ne\varnothing\}
 \ \ge\ \binom{s}{2}-\lfloor s^2/4\rfloor. \tag{6}
$$

Indeed a triangle-free disjointness graph has at most $s^2/4$ edges by summing the bound $d(u)+d(v)\le s$ over edges and applying Cauchy. If it has a triangle each outside vertex sees at most one member. Removing the triangle costs at most $s$ edges. For $s=4$ the quartet test suffices, and for $s=5,6$ the remaining pair or triple gives totals at most 6,9. Induct for $s\ge7$ using $s+(s-3)^2/4\le s^2/4$. Each counted pair yields a four-cycle through $c$ with a second common neighbour in $T$.

There is extra force in a four-cycle of the disjointness graph. Write its two opposite pairs as $z,w$ and $u,v$. Define $\tau_z=\min_{K\text{ top of }T}|K\cap R(z)|\ge1$. Then

$$
 |I\cap R(z)\cap R(w)|\ \ge\ \tau_z+\tau_w-1 \tag{7}
$$

and likewise for $u,v$. Otherwise distribute the common anchors between the two rows for deletion, deleting at most $\tau_z-1,\tau_w-1$ respectively. Both shortened rows are independent transversals and their traces are now disjoint. Use them as 2,3 and use $u,v$ as the actual same-side 1,4. This meets (2)–(3) with the identity. The argument works for each $I$, so the intersection itself hits **every** top. If the common trace consists of just $x$, there must be a top meeting $R(z)$ only at $x$, and one meeting $R(w)$ only there. Otherwise remove $x$ from the relevant row. Those tops are different, since a single such top could trade $x$ for both $z,w$ and take $d$.

**Three or fewer tops suffice for the gain when $s\ge7$.** This is an unconditional construction on a triangle-free input of cap $p\ge10$ with an exposure, without (E) or extremality. Set $k$ equal to the number of distinct tops of $T$. If $s\ge7$ and $k\le3$, then $M(2p+1)\ge2|J|+p+6$.

For each top $K$, the family $(R(z)\cap K)_{z\in L}$ has distinct representatives. For $H\subseteq L$, the set

$$
 \bigl(K\setminus\bigcup_{z\in H}R(z)\bigr)\cup H\cup\{d\}
$$

is independent, proving Hall's bound. Choose the representatives separately for each $K$. For each $z$ shrink its set of representatives to an inclusion-minimal transversal $W_z$. These rows remain independent inside $R(z)$. A point of multiplicity $b$ (belonging to $b$ tops) occurs in at most $b$ rows, by the injections. A minimal row contains at most one point with any given nonempty set of top memberships.

Four pairwise disjoint $W_z$ suffice, by taking the corresponding four digits on both sides with identity matching and the split return. We show that either this happens or (5) holds. Call points in all $k$ tops common. For $k=3$ a pair type consists of points in exactly two tops, classified by that pair of tops. For $k<3$ there are no pair types in this terminology. When $k\le3$, a minimal transversal meets any top in at most two points. Indeed each of its elements needs a private top meeting the row in just that point, so a three-point row has three different private tops.

1. With two or more common points choose distinct ones as singleton $X,Y$. At most $2k\le6$ rows use either. Take any remaining row as $Z$ and any top as $I$.
2. With one common point choose it as singleton $X$ and take any top $I$. Discard the at most three rows using $X$.
3. With no common point but two different pair types, take one point from each as $X$. They share a top $I$ and together meet all three. Discard the at most four rows using $X$.
4. With no common point and at most one pair type, any intersection between two rows is through that type. Every row uses at most one such point and a point occurs in at most two rows. The intersection graph is a matching with possible isolates, so at least four pairwise disjoint rows are available.

In cases 2 and 3 at least three rows remain. Their intersections **in $I$** can only come from the at most two pair types involving $I$. Each type gives a matching, so the conflict graph in $I$ contains no triangle. Choose two rows $Y,Z$ without such a conflict. In cases 1–3 all three transversals now satisfy (5), since $|I|\ge9$ and each uses at most two of its points. This proves the gain.

**General count.** For arbitrary $k$ the representative construction gives a further necessary bound under (E),

$$
 s\le3\bigl(1+\lfloor k^2/4\rfloor\bigr). \tag{8}
$$

In a minimal row of size $b$, each point belongs to at most $k-b+1$ tops since the other $b-1$ private tops avoid it. Thus the row intersects at most $b(k-b)$ other rows. Greedily taking disjoint rows and deleting all intersecting rows proves (8), since four disjoint rows pay the gain. This applies even if some $R(z)$ are identical.

## 6. Why high degree occurs

Continue under (E). We spell out the inputs of 65 to distinguish facts about the original graph from facts about a constructed comparison.

* At a maximum independent set of a rank-$p$ extremizer there cannot be two nonadjacent outsiders with just one contact each. A shared contact would give a larger independent set. Distinct contacts give two induced disjoint edges with the other $p-2$ points as anchors. [65 §3, (1)](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) with $q=p$ gives the prohibited order. In particular there are at most two such outsiders since the graph is triangle-free.
* Every two anchors of $I$ have a common neighbour. For clarity, use the given exposure on the left of [39's six-site merge](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md) and a least-edge rank-$p$ extremizer on the right. On the right choose an edge and two disjoint outer witness rows as in 39 §1, using the other edge on a four-cycle or two further neighbours of a vertex of degree at least three in its absence. Criticality supplies the right list and both rows hit it. If the two left anchors have no common neighbour, match them to an anchor in each of those two rows. In the merge their closed neighbourhoods are disjoint, since their mates and redirect sites differ and they see no gadgets. A third right anchor has closed neighbourhood disjoint from both, by anchor independence, its distinct mate and its contacts confined on the sites to 0,1 instead of 2,3. The merge has order $2m+p+1$ and cap $2p$. The distance test of [65 §5](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) adds five at cost one on this very graph, contradicting (E). No extremality of the merge is needed.

Count on the original input. For each of the $n=m-p-1$ vertices outside $I\cup\{c,d\}$ put $r_v=|N(v)\cap I|$. Every $r_v\ge1$ by maximality in $T$ and the transversal property in $L,D$. No point of $T-I$ has just one contact since it would give a nonadjacent swap together with $d$ at $I+c$. At most one point of $L$ has just one contact, by applying the same swap restriction at $I+d$ and independence of $L$. Similarly at most one in $D$ does. This also shows directly that different tops of $T$ cannot differ by one exchange.

Let $b$ be the maximum degree **among anchors**, so $\sum r_v\le b(p-1)$. To bound an individual $r_v$ above, use instead the maximum degree $D_*$ of the whole input. Neither endpoint sees any anchor. The common-neighbour conclusion and the secant bound for $2\le r\le D_*$ give

$$
 (p-1)(p-2)\le \sum_v r_v(r_v-1)
 \le (D_*+1)b(p-1)-2D_*n+2(D_*-1). \tag{9}
$$

Indeed $r(r-1)\le(D_*+1)r-2D_*$ between the two endpoints of that interval, and at one the correction is $D_*-1$.

By [77, Bridge §1](../77-synthesis/Bridge.md) we may use $M(10)\ge45$ and the four-point step, giving $m\ge4p+5$ and $n\ge3p+4$. If all degrees were at most seven use seven as the upper bound in both places above. This gives $(p-1)(p-2)\le14p-100$, contrary to $4(p^2-17p+102)=(2p-17)^2+119>0$. Thus $D_*\ge8$.

In an edge-minimal extremizer every incident edge at such a $c$ is critical. For each one, $s=d(c)-1\ge7$, so §5 supplies at least four different anchor sets under (E). They yield distinct maxima containing $c$ even across different mates $d$. A common maximum for two mates would let both replace $c$ together, since neighbours of $c$ are independent. This gives four times the degree. Applying [the four-top exclusion](Four.md) on every one of the same edges gives the stated five times the degree.

## 7. Examples and hand-off to 94

**Strict improvement with the table unchanged.** Both graphs have 17 points and $p=10$. Use vertices $c,d,z_1,\ldots,z_4,x,y$ and nine independent anchors labelled 8 through 16. Join $cd$, all $cz_i$, and each $z_i$ to its own anchor block in the following order.

| Side | 1 | 2 | 3 | 4 | $z$ indices at $x$ | $z$ indices at $y$ |
|---|---|---|---|---|---|---|
| Left | 8,9,10 | 11,12 | 13,14 | 15,16 | 14 | 24 |
| Right | 14,15,16 | 12,13 | 10,11 | 8,9 | 14 | 13 |

Join $x$ to the least anchor of block 2, and $y$ to the least of block 3 on the left or block 4 on the right. There are no other edges. These extra contacts avoid the indicated indices, so there is no triangle. Match $c$ to $d$, $x,y$ to their respective anchors, and each $z_i$ to a remaining anchor in its block. This matching of size seven proves the cap. The nine anchors with either endpoint attain it and witness criticality of $cd$.

The two overlapping row pairs on either side share an index. No permutation can put both into the disjoint pairs 14 and 23 allowed by 65 (4). These are all four possible witnesses on the exposed edge. Yet the full overlaps respect (2) in the displayed order. The identity fails, while $\pi(i)=24-i$ works, with $3!\,2!^3=48$ successful bijections in total. This separates the criteria on actual exposures. The graphs are not extremal and the example does not separate the two Ramsey inequalities numerically.

**Edge-minimal inputs for the spare-anchor rule.** For a separate test start with four branch vertices and replace the six pairs in lexicographic order by internally disjoint paths. Use lengths $(7,5,3,3,3,3)$ on the left and $(5,5,5,3,3,3)$ on the right. Every cycle has length at least nine. A path of length $2a+1$ supplies at most $a$ internal points, or $a-1$ if both ends are used, and these bounds are attained. For $j$ chosen branch vertices the maximum is $9+j-\binom{j}{2}$, giving cap ten on 22 points. The checker verifies nine anchors on every edge, so both inputs are edge-minimal. Every edge has at most three possible witnesses from its endpoint rows. Expose the first edge of the first path. Each of its three witnesses has a different singleton outer row, necessarily in every top. Use these as $X,Y,Z$ and one spare as in §4. This gives 60 points at cap 21. Again 22 is well below $M(10)$.

**Application to the host.** Only here assume the least-failing-cap setup of [77](../77-synthesis/README.md) and the six crossing constraints of 65 §1. In the residual case the two ambient ranks are $p+1$, $p\ge10$, the cap is $2p+1$, and the order is $2m+p+6=M(2p+1)+1$. Thus (E) holds. Any successful test on rank-$p$ extremizers pays the whole host by (1). The two inputs can be chosen afresh. No edges or traces are inherited by order comparison. No consecutive gap of five or additional edge optimization on the host enters this argument.

**To 94.** At each high-degree vertex use (6) on every choice of exposed neighbour, then (7) on every four-cycle of the disjointness graph. Keep the full family of tops. [Four.md](Four.md) now excludes $k=4$ for $s\ge7$, so start at $k=5$ in that range. It remains unproved that some pair of exposures in every residual case passes a test. The balanced inequality in full and the unrestricted safe-set comparison remain open.

## 8. Verification and provenance

**Lean.** [Refill.lean](Refill.lean) proves the per-selection equivalence, the universal test and the quantifier exchange for a fixed menu of anchor requests. In particular, with both lists indexed by the matched pairs, the reusable statement is

~~~lean
theorem adaptive_refill_iff (sites : Rows ι) (eligible : Rows ι → Prop) :
    (∀ old, Legal sites old → ∀ f, ∃ req, eligible req ∧ ∃ add, Refill req old f add) ↔
    ∃ req, eligible req ∧ Compatible sites req
~~~

[Profile.lean](Profile.lean) proves the pairwise reduction of the necessary implications in §3 for either five-set rule and the final degree-seven arithmetic under its three scalar bounds. Both files import only Std. The five printed dependencies contain only the standard propext, Classical.choice and Quot.sound. These checks leave the graph construction, derivation of the row implications, the Hall and overlap arguments and the host reduction on paper.

**Finite controls.** [check.py](check.py) contains the inputs. It compares all 2,048 site masks with a separate recursive traversal, checks the literal requests, exhausts pair profiles and old anchor and gadget choices, and counts the literal example's matchings recursively. It checks triangles and computes independence twice on each full example, once by include/exclude with a leaf reduction and once by eliminating Boolean variables with edge penalties. The latter maximizes selected count minus $(n+1)$ per violated edge. A violating assignment scores below the empty set. The first two controls are the tree of 65 and the same tree with the fourth witness also seeing the first anchor, exercising the same-side return. The other two are in §7. No solver result, timeout or failure to find a construction is used to bound $M$.

Run from the repository root with Python 3.12 and Lean 4.33.1.

~~~sh
cd RamseyRelative/Parallel/91-redirect
python3 -B check.py
lean -j1 Refill.lean
lean -j1 Profile.lean
~~~

Python output

~~~text
sites 1 11 37 48 22 2 requests 26
split - 1 2 3 4
same-side - 1 2 3 4 14
orders 10 10 -> 31 alpha 11
orders 10 10 -> 31 alpha 11
literal matchings 48
orders 17 17 -> 50 alpha 21
orders 22 22 -> 60 alpha 21
~~~

**Source.** Refreshed research/rr-77-synthesis at [2769369847204c86047042aa5c5c99864268f210](https://github.com/Drefetr/open-math-agents/commit/2769369847204c86047042aa5c5c99864268f210), exactly the supplied reference. The source still pointed there at the pre-publication check. Git transport failed certificate validation. The GitHub connector supplied the commit, trees and blobs for an isolated sparse checkout with the original commit and tree IDs verified locally. The previously absent research/rr-91-redirect branch was created at that commit. All new files are in RamseyRelative/Parallel/91-redirect/.

Read [77 README](../77-synthesis/README.md) and [Bridge](../77-synthesis/Bridge.md) at the base and the following historical pins separately.

* [39 Balanced](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md) for matching and the six sites.
* [54 README](https://github.com/Drefetr/open-math-agents/blob/f14928a36691260d92e7a5718dacfa33156f2ea3/RamseyRelative/Parallel/54-joint/README.md) for the earlier same-endpoint return in §7.
* [65 README](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) and [check.js](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/check.js) for the original table, swaps and distance test. The pinned JavaScript controls were also replayed independently.
