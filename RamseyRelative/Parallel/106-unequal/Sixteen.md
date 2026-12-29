# A 77-point gain and the sixteen-cut

**For every $b\ge12$,**
$$
\boxed{M(b+12)\ge M(b)+77.} \tag{9}
$$
This is unconditional. In particular, at $M(12)=62$ the gain over the two orders is at least fifteen. In the least-failure setting of [94 §§1–2](../94-synthesis/Bridge.md) **a sixteen-cut with smaller shore rank twelve is impossible for every value of $M(12)$**. The remaining sixteen-cut has smaller rank thirteen. See §5 for further restrictions.

We use [106 §§2–5](README.md) for the six sites, order inputs, and the counting lemma for four induced edges and eight anchors. The new step permits edges between the exposed pairs. In particular a path on six vertices is useful. It makes two independent selections available among private points of the **same** four-edge matching. The resulting upper bound in §3 beats the shifted order throughout the required range.

## 1. Three sufficient induced configurations

**Path merge lemma.** Let $A$ be any finite simple triangle-free graph of order $n$ and independence at most $b$. Suppose it contains ten distinct ends $a_i,b_i$ ($0\le i<5$) and seven further, mutually independent points called anchors. The edges induced on these seventeen points must consist of the five $a_ib_i$ and exactly the additions in any one row of the table.

| Name | Extra edges between ends | Anchors adjacent to $a_0$ |
|---|---|---|
| star | none | any zero, one or two |
| path4 | $a_0a_4$ | any zero or one |
| path6 | $a_0a_1,b_0a_4$ | none |

Then there is a triangle-free graph of order $n+77$ and independence at most $b+12$. In particular the last row uses the induced path $b_1,a_1,a_0,b_0,a_4,b_4$ and two further edges, with seven isolates. No extremality or prescribed exterior is required. If $b\ge12$ and the left anchor list extends by $b-12$ more independent points missing all the ends and the seven listed anchors, the same output is prepared at cap $b+12$.

**Inputs.** Use $A$ on the left. On the right use [the 60-point graph](graph60.txt) in path6 and delete edge $8,31$ from that graph for each of the first two rows. In all cases the right graph $Q$ has cap twelve, including after the deletion. The following data are numbered from zero. Concatenated lists in parentheses are sets of points. In the order of the rows above, match the left anchors bijectively to

* $(31,34,1,18,20,36,47)$,
* $(31,1,15,18,29,39,50)$,
* $(1,14,16,29,31,43,45)$.

Match the anchors touching $a_0$ to the first positions. On the right these are genuine isolated anchors of a $(5,7)$ exposure. Here are the right ends and extra rows in copy order.

| Case | $u_i,v_i$ | $R_i$ | $S_i$ |
|---|---|---|---|
| star | 8,4 | 18,47 | 1,11 |
| | 39,58 | 10,18,20 | 34 |
| | 44,50 | 1,55 | 47 |
| | 3,23 | 13,18 | 20 |
| | 6,15 | 13,18,46 | 1 |
| path4 | 8,4 | 6,18 | 28,50 |
| | 26,3 | 29,45,50,55 | 31 |
| | 47,57 | 39 | 50 |
| | 36,42 | 50,52 | 39 |
| | 34,0 | 5,21,29 | 17,31 |
| path6 | 4,55 | 14,25,28,39,42,57 | 1 |
| | 0,53 | 43 | 14,17,29,31,45 |
| | 3,26 | 29,45,50 | 31 |
| | 56,19 | 14 | 16,21 |
| | 2,11 | 14,28,30,42 | 16 |

**Construction.** Delete all ten ends on each side. Use $A_i,B_i,L_i,D_i$ for the neighbourhoods of $a_i,b_i,u_i,v_i$ in their respective remaining graphs. Denote the right exterior by $E$. Join each matched $x,y$ and add its refill point $f_x$ seeing the union of their original exterior neighbourhoods. Let $X_W$ be the left mates of the right anchors in $W$. Add the sites of [106 §2](README.md) in every copy.

| Site | Left row | Right row | Local neighbours |
|---|---|---|---|
| 0 | $A_i$ | $R_i$ | 125 |
| 1 | $B_i$ | $S_i$ | 034 |
| 2 | $X_{S_i}$ | $L_i$ | 03 |
| 3 | $X_{R_i}$ | $D_i$ | 12 |
| 4 | $A_i$ | $L_i$ | 15 |
| 5 | $B_i$ | $D_i$ | 04 |

For **each $x$ touching $a_0$**, also join $f_x$ to $0_0,4_0$. No other refill sees a site. These extra edges protect the left return.

For an ordered pair of copies the following sets list the site indices to join, first coordinate in the first copy.
$$
\begin{aligned}
 C&=\{(0,3),(1,2),(2,0),(3,1)\},\\
 J&=\{0,4\}\times\{0,4\}\ \cup\ \{(3,1),(1,3)\}.
\end{aligned}
$$

* In star use $C$ in increasing copy order.
* In path4 use the same except for copies $(0,4)$, where use $J$.
* In path6 use $C$ in the order $1,2,3,4,0$ with three replacements. On $(0,1)$ use $J$. On $(0,4)$ use $J$ with the first coordinate interchanged $0\leftrightarrow1$, $2\leftrightarrow3$, $4\leftrightarrow5$. On $(1,4)$ use $C$ without $(0,3)$. Each replacement specifies the whole relation in its displayed order.

There are $n+60-20+30+7=n+77$ points.

**Triangle check.** The matched edges and refills alone are safe by the independent anchor lists and neighbourhoods. Each site row on each side is independent. The two extra rows in each copy are disjoint and avoid both right endpoint rows of that copy. The site graph is triangle-free, and adjacent sites have disjoint right rows. These finite tests, and the tests below on the same data, are detailed in §4.

On the left, whenever adjacent sites carry endpoint rows, the corresponding ends are adjacent in $A$, including at the special relations. Thus these rows are disjoint. Two adjacent redirects have disjoint left rows since the two extra rows they use are disjoint. In the mixed case a collision could only involve $x$ touching $a_0$ at site $0_0$ or $4_0$. Its mate $y$ belongs to no $R_j$ or $S_0$. Any redirect containing $x$ therefore occurs at $2_j$ with $j>0$, which sees neither site. Also $y$ belongs to neither $R_0$ nor $L_0$, so no site's combined row contains a matched edge. For the new refill contacts the two sites are nonadjacent. The old neighbours of $x$ miss $A_0$ by triangle freedom, and the exterior neighbours of $y$ miss $R_0\cup L_0$ by the table. This accounts for every type of triangle.

## 2. Paying simultaneous triples

In any independent selection, set all sites aside and forget the matched edges. Replace each selected $f_x$ by $x$ if absent, and otherwise by its mate $y$. This gives independent exterior selections of the same combined size. An endpoint row missed by a site request stays missed. Indeed the only left anchors in endpoint rows touch $a_0$, and a request for it excludes **both** that anchor and its refill. Right anchors miss every exposed end. If both $W$ and $X_W$ were missed, $W$ stays missed, since adding a right mate would require its left anchor already selected.

In every copy with a selected site from $\{0,1,4,5\}$, return the indicated left end. Sites requesting opposite ends of a pair are completely joined. The complete bipartite parts of the special relations likewise forbid simultaneous requests for the extra left edges. Thus all these returns are compatible.

Write $T_0=034,T_1=125$ for the only size-three site selections in a copy. No larger one is possible. Each needs two right units after its left return. Every smaller selection needs zero or one. A right unit is needed for a pair or a singleton 2 or 3. One can use $u_j$ if 2 or 4 was selected and $v_j$ if 3 or 5 was selected. At least one is available when needed. In the absence of triples return these endpoints directly.

For a nonempty configuration $B$ of mutually compatible triples $(i,t)$, form
$$
 E_B=E\setminus\bigcup_{(i,t)\in B}(L_i\cup D_i\cup W_{it}),
 \qquad W_{i0}=R_i,\quad W_{i1}=S_i.
$$
The refilled right selection lies there, by the redirect in each triple. From each remaining copy $j$ consider all smaller selections compatible with **all** the triples, ignoring constraints between those remaining copies. For those needing a right endpoint, form the lists of available ends just described. Offer neither if there are no lists. Otherwise offer one common end if possible, preferring $u_j$, and both if the lists have empty intersection. Denote the union of offers by $O_B$. The finite claim for the given data is
$$
 \alpha(Q[E_B\cup O_B])\le12-2|B|. \tag{10}
$$
In particular, offering both uses the edge in $Q$ itself. The actual requests can take one offered end each without conflict, by right exposure and the missed rows. Inequality (10) pays the rest, proving the lemma. This gives ordinary order. The left anchor supply here need not suffice for preparation at the output cap.

**Conditional preparation.** With the additional left anchors stated in §1, use copy 2. All its cross relations are ordinary. Write $j\prec 2$ and $j\succ 2$ for earlier and later copies in the applicable order. For [86 §1](https://github.com/Drefetr/open-math-agents/blob/e08a0340ed6071ec9c944cd95fa985c14a8252fe/RamseyRelative/Parallel/86-forest/Merge.md) expose $(2_2,3_2)$ and $(4_2,5_2)$, with specials $0_2,1_2$. Take
$$
\begin{aligned}
 L&=L_2,\quad D=D_2,\quad H=A_2,\quad K=B_2,\quad
 T_0=\{0_2\},\quad T_1=\{1_2\},\\
 U&=X_{S_2}\cup\{1_j:j\prec2\}\cup\{0_j:j\succ2\},\\
 V&=X_{R_2}\cup\{0_j:j\prec2\}\cup\{1_j:j\succ2\},\\
 R&=R_2\cup\{2_j:j\prec2\}\cup\{3_j:j\succ2\},\\
 S&=S_2\cup\{3_j:j\prec2\}\cup\{2_j:j\succ2\}.
\end{aligned}
$$
The site table and cross relations give exactly $LUT_0,DVT_1,LHT_1,DKT_0$ as the four exterior neighbourhoods, writing concatenation for union. The specials see respectively the first and fourth, second and third ends and have remaining rows $RH,SK$ apart from one another. The ten sets are disjoint by the copy-2 row conditions and the fact that no left anchor touches copy 2's original ends. All the required unions are independent by triangle freedom. Take the seven right anchors, seven refills, $b-12$ additional left anchors and $2_j,5_j$ in each of the four other copies. These $b+10$ points are independent and miss the four ends. Indeed site 5 avoids the extra refill contacts even in copy zero, redirects at 2 only use matched left anchors, and none of the cross relations joins two sites from $\{2,5\}$. This proves preparation in the stated subcase.

## 3. A counting lemma on one matching

**If a triangle-free graph of cap $b$ and order $n$ has a $(4,8)$ exposure and none of the patterns of §1, then**
$$
                       3n\le19b+16. \tag{11}
$$

Fix the four pairs of that exposure. Let $F$ be the points outside the ends missing all of them. Take a maximum independent $L$ in $F$, put $s=|L|$, $r=|F|-s$. Thus $8\le s\le b-4$. Among the other $n-s-r$ points, including the ends, call those seeing just one end private. The eight open neighbourhoods are independent, each of size at most $b$. Classify the private points into $z$ seeing nothing in $L$ and $p$ seeing something there. Counting appearances gives
$$
 2(n-s-r)\le8b+p+z.
$$

**Zero contacts.** Private points seeing the same end are independent. Two zero-contact private points belonging to different original pairs cannot be adjacent. Otherwise neither is an original end, and their edge together with the two original pairs and their two private contacts makes exactly the path in path6. The other two pairs and any seven points of $L$ finish that pattern. Choose one zero-contact row per pair and adjoin $L$, then do the same with the four opposite choices. Both sets are independent. Therefore
$$
 z+2s\le2b,\qquad 2n-10b-2r\le p.
$$

**Positive contacts.** If a positive private point has at most $s-6$ neighbours in $L$, take one as its partner and seven more points of $L$, of which at most one need touch it. The private contact with one original end gives precisely path4. Thus each contributes at least $s-5$. Every point of $F-L$ has a neighbour in $L$ by maximality. If it has at most $s-5$ contacts, take one as partner and seven more, at most two touching it. This is star. Hence each contributes at least $s-4$. In both choices $s\ge8$ guarantees seven points besides the partner.

At $s=8$ degrees within $F$ are at most eight, giving $4r\le64$. At $s\ge9$ any two supports of size at least $s-4$ intersect. Thus $F-L$ is independent and $r\le s$. Summing into $L$ in the full graph gives
$$
 (s-5)p+(s-4)r\le bs,\qquad
 2(s-5)(n-5b)\le bs+(s-6)r.
$$
For $s=8$ use $r\le16$ to get (11). Otherwise insert $r\le s$. The needed inequality is
$$
 (5s-40)b-3s^2+50s-160\ge0,
$$
which follows from $b\ge s+4$ since $2s^2+30s-320>0$ for $s\ge9$. This proves (11).

## 4. Closing the range and verifying the finite steps

Use exactly the lower bounds $T$ from [106 §5](README.md), including the same six verified large graphs and the same 31-rank propagation. At $12\le b\le17$ the earlier shifted lower bounds minus the elementary upper bounds at $b$ give respectively $90,84,87,80,82,78$.

For $b\ge18$ suppose (9) fails. Take an actual order-$n$ extremizer at rank $b$. Then
$$
 n=M(b)\ge N'_b:=\max(T(b),T(b+12)-76).
$$
We claim it has a $(4,8)$ exposure and $3n>19b+16$. At $b\ge112$ both follow directly from $T(b)>8b-12$ and the four-edge lemma of [106 §4](README.md). For $19\le b\le111$ the earlier no-exposure ceiling was at least two below $\max(T(b),T(b+12)-75)$. Lowering the latter by at most one still forces the exposure. The minimum of $3N'_b-19b-16$ on $18\le b\le111$ is 17 at 27.

**Rank 18.** Here $N'_{18}=134$. We strengthen the four-edge lemma slightly. Its proof applies verbatim at 18 up to the finite evaluation. Assume no $(4,8)$ exposure and take a residual of maximum size off three pairs, as in that lemma. In its notation $f\le44$, $D\ge90$ and $a+c\ge24$ with $1\le a\le c\le16$. Put $g=D-a-c$. Consider either of the two chosen private rows as target of size $x$, with opposite size $y$.

In the exterior of size $g$, count multiplicities in the four neighbourhoods of the ends of the **other two** pairs. There are at least $2g-4b$ points of multiplicity one. In any one of their four rows, vertices with at most $d$ contacts in the target collectively see at most $2d$ there if $3d\le x-8$. Otherwise the minimal-cover argument in [106 §4](README.md) gives three edges with private representatives and eight untouched anchors. The unused one of the two pairs is anticomplete to those vertices and the entire target, providing the fourth edge. Equally, all the low-contact vertices in that row can take the untouched part of the target and one end of the unused pair. Their count is at most $b-1-x+2d$.

Consequently for each $d\ge0$ the number of exterior points with **more** than $d$ contacts is bounded below by the maximum of zero and the applicable lines
$$
\begin{array}{ll}
g+4(x-b-3d) & (4d\le x-8),\\
2g-4b+4(x-b+1-2d) & (3d\le x-8).
\end{array}
$$
The first line is the original estimate. Sum these maxima over $d$. The result is at most $x(b-y)$ by the same exchange as in 106 (7). At $D=90$ the old two inequalities only allow the following pairs. Increasing $D$ can only tighten the tests. Here is one failing direction in each case.

| $a,c$ | $x$ | Lower terms from $d=0$ | Budget |
|---|---:|---|---:|
| 10,14 | 14 | $50+40+32$ | 112 |
| 11,13 | 11 | $38+28$ | 55 |
| 11,14 | 11 | $37+26$ | 44 |
| 12,12 | 12 | $42+32$ | 72 |

This proves the claim at 18. Now (11) forces at least one of the three patterns. Applying the path merge lemma to this extremizer gives (9), a contradiction.

**Finite proof and independent checks.** Run `bash replay.sh --lean` as in [Verification](Verification.md). No new large-order examples are required.

* [paths.py](paths.py) checks the 60-point inputs, their exact exposures, rows, disjointness at adjacent sites and triangle freedom of the sites. It enumerates the independent masks on each six-site copy and every compatible nonempty triple configuration. It forms the offers of §2 and tests (10) by branching on successive largest points, rejecting a branch only when too few candidates remain. The ten singleton configurations always occur. There are no double triples in star. In path4 there is just $((0,1),(4,1))$. In path6 they are $((0,1),(1,1))$, $((0,0),(4,1))$ and $((1,0),(4,0))$, written as (copy, type). There are no larger configurations.
* [audit_paths.py](audit_paths.py) shares the raw tables and input bits but implements the site relations independently. For each allowed number of touching anchors it builds the graph on a test left input with a separate common neighbour for each nonadjacent pair of left labels. This realizes all possible row intersections of distinct labels in a triangle-free left input. It checks the output order, triangles and refill exclusions. Left edges between unlabelled vertices cannot make a new triangle with a site or refill because that point sees only one old neighbourhood or an independent anchor list on the left.
* The audit branches on inclusion and exclusion of each of the 30 sites, checks the simultaneous left returns and records the maximum remaining demand at each tuple of triples and mask of missed right endpoint rows. It independently enumerates all independent subsets of $E$ omitting the required extra rows. The no-triple pass also proves the input cap by adding one endpoint of each pair with an available end. For each mask of hit rows take the largest exterior size, then maximize over submasks. At the complement of each requested mask this size plus the recorded demand must be at most twelve. This second proof bypasses the offer rule entirely.

| Case | No triple | One | Two | Distinct demand tests |
|---|---:|---:|---:|---:|
| star | 142253 | 26380 | 0 | 3584 |
| path4 | 128983 | 24742 | 27 | 3611 |
| path6 | 115924 | 23000 | 99 | 3569 |

* [check.py](check.py) tests the shifted orders and both contact inequalities directly. [envelope.py](envelope.py) independently eliminates $D$ at rank 18 by forming all sums of the applicable affine bounds, one choice per threshold, and solving each for $D$. The resulting order ceiling without $(4,8)$ is 133. It also maximizes the last bound before (11) over all $s$ in each finite rank. The source and independent verifications of the old numerical inputs are unchanged.
* [Sixteen.lean](Sixteen.lean) proves the complementary-row sum, the deduction of (11) from the incidence bounds, the gain from explicit graph and order hypotheses, and the rank-twelve cut arithmetic. The constructions, counting inputs and finite controls are paper and executable results outside Lean. There are no additional axiom assumptions in the module.

## 5. Comparison and hand-off to 111

Use the least failing cap $C$, order $M(C)+1$, two anticomplete unsignable shores $A,B$ of actual ranks $a\le b$ and a separator of size $t$. In [94 §2](../94-synthesis/Bridge.md), $t=16$ requires $a=12$ or 13 and $C=a+b$. Every separator label is blocked on at least one shore, so adjoining it there preserves the rank and unsignability.

At $a=12$ use the **absolute** domain bound 62 of 94 §1 and smaller-cap comparison at $b$. Apply the corresponding bound after adjoining one blocked label. Hence $|A|+|B|+1\le62+M(b)$. By (9),
$$
 M(b)+78\le M(C)+1=|A|+|B|+t\le61+M(b)+t.
$$
Thus $t\ge17$. This argument also handles a deficient rank-twelve shore and $M(12)>62$.

**The rank-thirteen alternative.** At $a=13$ the ordinary merge earns fourteen. The blocked label forces total order deficit at least one, so at sixteen necessarily
$$
 M(13+b)=M(13)+M(b)+14,\qquad
 |A|+|B|=M(13)+M(b)-1.
$$
A full-order unsignable rank-thirteen domain exists, adding a label on the deficient shore if needed. Write $m=M(13)$. Applying (9) at $b+1$ gives
$$
 4\le\Delta(b+1)\le m-63.
$$
Also $\Delta(13)\le10$ by [83 §4, (7)](https://github.com/Drefetr/open-math-agents/blob/c30c53012ec90dea256fc8fc9713293cc11dc0eb/RamseyRelative/Parallel/83-deficit/README.md). Indeed some witness vertex has at least nine marked neighbours and thus four independent ones. Keeping those four while deleting the vertex and the other neighbours costs at most ten, with a one-rank drop.

**Domain bound at thirteen.** For completeness the same [83 §§1–4](https://github.com/Drefetr/open-math-agents/blob/c30c53012ec90dea256fc8fc9713293cc11dc0eb/RamseyRelative/Parallel/83-deficit/README.md) give $m\le76$ here. This is again conditional on the full domain. Use (5) there with $r=13$, support order $q$, witness degrees $h$, excess $E_Q\ge16$ and bare count $u$ in the domain. For $s=13-h\le4$ use the corrected extension table of 83 §2. At $s=5$ the bounds for $\ell$ at $u=0,\ldots,5$ are
$$
 55,\ 40,\ 31,\ 27,\ 21,\ 20.
$$
The first four are $u+5u+\binom{8-u}{3}-1$. At four bare centres there are at most three points outside the centres avoiding their bare stars, at most twenty star incidences and at most two exclusive leaves per centre. Three exclusive leaves could take the other three centres and the witness row. Hence at most $(20+8)/2=14$ distinct leaves. At five centres use the bound $5+(25+5)/2$. As $M(5)\le18$, the $z$ test there yields $\ell+z\le72,57,48,44,38,37$ respectively. Here $z\le18$ and $z\le17$ if $\ell>z$.

Maximizing $8+2(27-h)h+4(\ell+z)+h(4u+\pi(13-u))$ over $0\le u\le13-h$, with $\pi$ as in 83, gives respectively $620,589,542,499,456,398$ for $h=8,\ldots,13$. Each is at most $620-31(h-8)$. Thus for domain order $N$,
$$
 8Nq+31E_Q\le620q,\qquad (620-8N)N\ge496.
$$
Already $N=77$ gives only 308, proving the bound.

Consequently $67\le m\le\min(76,M(12)+10)$. At $b=13,\ldots,18$ the seed and upper tables force $m\ge T(b+13)-14-M(b)$. Use $M(b)\le79,89,100$ for the first three ranks and the [strengthened degree calculation](Verification.md#a-small-rank-edge-bound-for-the-rank-thirteen-alternative) giving $110,121,133$ for the last three. This yields lower bounds $83,77,79,76,75,73$ respectively. Thus **$b\ge16$**, with $m=76$ necessary at 16. **If $M(12)=62$ then $b\ge19$** and $67\le m\le72$. The first unresolved implication here is exclusion of the rank-thirteen equality under these simultaneous restrictions. We do not conclude a universal seventeen-cut or the unrestricted comparison.
