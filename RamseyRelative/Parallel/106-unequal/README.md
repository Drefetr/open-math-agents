# 106 · The rank-twelve merge

**Theorem. For every integer $b\ge12$,**
$$
\boxed{M(b+12)\ge M(b)+77.} \tag{9}
$$

The [path extension](Sixteen.md) proves (9) by allowing a path on six vertices across three of the exposed edges and charging all private contacts to one anchor set. At $M(12)=62$ this gives the two orders plus **fifteen**. The smaller-rank-twelve case of a sixteen-cut is excluded even without the assumption on $M(12)$. See [Sixteen §5](Sixteen.md#5-comparison-and-hand-off-to-111) for the remaining rank-thirteen equality.

The original argument below supplies the inputs of (9) and the intermediate result
$$
 M(b+12)\ge M(b)+76\qquad(b\ge12). \tag{1}
$$
Thus $M(12)\le62$ suffices for the original $M(b)+M(12)+14$ target already by (1). Each of the two host equalities below supplies that hypothesis separately. We do not establish it as a Ramsey upper bound.

Here $M(r)=R(3,r+1)-1$ is the maximum order of a finite simple triangle-free graph of independence number at most $r$, and $M(0)=0$. Write $\Delta_j(r)=M(r)-M(r-j)$ and $\Delta=\Delta_1$. Orders in (1) use arbitrary rewiring. The proof combines a graph construction, small explicit examples, a counting argument on a **single** extremizer and finite integer inequalities. [Verification](Verification.md) gives the finite proofs, independent checks, sources, reproduction and precise Lean scope.

## 1. Consequences for comparison and hand-off to 111

Use the hypotheses and deductions of [94 Bridge §§1–3](../94-synthesis/Bridge.md). The host is $K_4$-free. Edges lying in triangles are marked, the rest bare. Safe sets avoid triangles and bare edges. The ambient rank of a domain uses those original markings. A top attains that rank. A good signing splits every triangle. At the least failing cap $C$, take order $M(C)+1$. Comparison at smaller caps is used only for order. In particular the graphs used in §§2–5 below carry no prescribed host traces.

* **Two anticomplete unsignable shores need at least 16 separator vertices.** At fifteen, 94 §2 forces ranks $12,b$ with $b\ge12$, $C=12+b$ and $M(C)=M(b)+M(12)+13$. There is a full-order unsignable domain at rank twelve, adjoining one blocked label if necessary. The corrected ceiling of 94 §1 gives $M(12)\le62$. This contradicts (1). No optimization or bareness hypothesis on the separator is needed.
* **Four pieces need at least 55 distinct outside neighbours of every tuple of tops.** Here assume global minimum marked count and mutually anticomplete nontrivial marked components as in 94 §3. At 54, all rank is spent, the ranks are $b,12,12,12$ with $18\le b\le25$, and total shortfall from the four maxima is one. At least two rank-twelve pieces are therefore full. They are unsignable by the minimum-marked argument of 94, so again $M(12)\le62$, independently of the two-shore argument.

For the second claim put $m=M(12)$, $n=M(b)$. Since $M(b+36)+1=n+3m-1+54$, equality requires $M(b+36)=n+3m+52$. Let $P(r)$ be the largest prepared order at cap $r$ in [86 Merge §1][86]. The ordinary and prepared lower bounds at $b+12$ and 24 are at least $n+m+13$ and $2m+13$ by 86 §3. Merging those two ranks gives 25 more in the ordinary case and 26 more with prepared children. Thus

$$
\begin{aligned}
[M(b+12)-(n+m+13)]+[M(24)-(2m+13)]&\le1,\\
[P(b+12)-(n+m+13)]+[P(24)-(2m+13)]&\le0 .
\end{aligned}
$$

All four brackets are nonnegative. Each ordinary bracket is positive by (1). Independently, the construction in §§2–3 gives **$P(24)\ge139$ with a reusable seven-edge exposure**, whereas $2m+13\le137$. This last contradiction uses only the 60-point graph and the prepared rules. It bypasses the larger numerical checks.

**For 111.** Keep the hypotheses for 16 and 55 distinct. At sixteen separator vertices the smaller rank must now be **thirteen**, $b\ge16$, $67\le M(13)\le\min(76,M(12)+10)$ and $M(13+b)=M(13)+M(b)+14$. At $M(12)=62$ this requires $b\ge19$. The first open step is to contradict that equality under the [joint restrictions](Sixteen.md#5-comparison-and-hand-off-to-111). No argument here supplies a separator in a spanning minimum-marked failure. The unrestricted comparison remains open.

## 2. A merge using overlapping rows

An $(h,k)$ exposure is an induced $hK_2\sqcup kK_1$. Call the isolated points anchors. A row is a neighbourhood in the retained graph. The following variant of [65 §3][65] and [89 §§2,4][89] replaces individual witnesses by a joint independence test. The order of the pairs matters.

**Reusable lemma.** Take disjoint triangle-free graphs $A,Q$ with independence caps $p,q$, each with an $(h,k)$ exposure, $h\ge1$. On the left write $a_i,b_i$ for the ends and $A_i,B_i$ for their rows after removing all ends. On the right write $u_i,v_i$ for the ends, $E$ for the remaining vertex set, and $L_i,D_i$ for their rows in $E$, with $0\le i<h$. For $t=0,1$ require independent rows $W_{it}$ on the right satisfying the following conditions.

1. $R_i=W_{i0}$ and $S_i=W_{i1}$ are disjoint subsets of $E\setminus(L_i\cup D_i)$.
2. From pair $j\ne i$ offer endpoint $u_j$ for $t=0,\ j>i$ or $t=1,\ j<i$, and $v_j$ otherwise. Write $O_{it}$ for these $h-1$ endpoints. The row $W_{it}$ misses the neighbourhoods of all **unoffered** endpoints of those pairs.
3. In the actual input $Q$,
   $$
   \alpha\left(Q\left[(E\setminus(L_i\cup D_i\cup W_{it}))\cup O_{it}\right]\right)\le q-2. \tag{2}
   $$

Then there is a triangle-free graph of cap $p+q$ and order
$$
|A|+|Q|+2h+k. \tag{3}
$$
With $p-h$ and $q-h$ independent anchors available respectively, of which just $k$ need be matched, the output is prepared and also satisfies these same three conditions at width $h$ with $p+q-h$ anchors.

**Construction.** Remove the $4h$ ends. Pair $k$ left and right anchors $x_j,y_j$, add each $x_jy_j$ and add independent refill points $f_j$ seeing the union of the two original retained neighbourhoods of their mates. Put $X_W=\{x_j:y_j\in W\}$ using only matched indices. For each $i$ insert these six sites, missing all refill points.

| Site | Left row | Right row | Neighbours in copy |
|---|---|---|---|
| 0 | $A_i$ | $R_i$ | 125 |
| 1 | $B_i$ | $S_i$ | 034 |
| 2 | $X_{S_i}$ | $L_i$ | 03 |
| 3 | $X_{R_i}$ | $D_i$ | 12 |
| 4 | $A_i$ | $L_i$ | 15 |
| 5 | $B_i$ | $D_i$ | 04 |

For $i<j$ add $(0_i,3_j),(1_i,2_j),(2_i,0_j),(3_i,1_j)$, with subscripts denoting copies. This gives (3).

The matching and refills create no triangle by independence of each anchor list and of each old neighbourhood. A site sees matched anchors on at most one side. Its row is independent. Adjacent sites have disjoint rows by condition 1 and anchor avoidance on each side, and across copies by condition 2. Each copy is bipartite. Between two copies there is only a matching. Edges between copies join types $\{0,1\}$ to $\{2,3\}$, ruling out triangles on three copies.

**Counting.** Set the sites aside from any independent selection. Forget the matching and replace each selected $f_j$ by $x_j$ if absent, otherwise by $y_j$. This preserves size and independence in the disjoint old exteriors, since one mate is free and all their old neighbours were excluded. Missed endpoint rows stay missed. For **every** requested extra row $W$ avoided on the right with $X_W$ avoided on the left, the refill still misses $W$. Indeed the only way to insert $y_j\in W$ requires $x_j$ already selected. The same choice therefore works for overlapping requests.

Return one left endpoint whenever a selected site has a left endpoint entry. A singleton without such an entry requests a right endpoint. Any independent pair requests one on each side, since both sites lacking a left endpoint entry are adjacent and likewise on the right. Each request has a missed row. Without a triple we can return the endpoints simultaneously by the two induced matchings.

The six-cycle allows only triples 034 and 125, and no larger selection. The four cross edges exclude every pair of triples. With one triple in copy $i$, use $t=0$ for 034 and $t=1$ for 125. It returns one left endpoint and requires two right units. The right selection misses $L_i,D_i,W_{it}$ even after refill, by the redirect at 3 or 2. In every other copy needing one right unit, the offered endpoint has a missed row.

| Triple at $i$ | Forbidden in $j>i$ | Offer | Forbidden in $j<i$ | Offer |
|---|---|---|---|---|
| 034 | 1,3 | $u_j$ | 0,2 | $v_j$ |
| 125 | 0,2 | $v_j$ | 1,3 | $u_j$ |

Indeed after forbidding 1,3, avoiding both 2,4 leaves only adjacent 0,5 and either can be paid on the left. After forbidding 0,2, avoiding 3,5 leaves only adjacent 1,4. Insert the requested offered endpoints. The resulting right set lies in (2), so it has size at most $q-2$, paying the two remaining units. The left set has size at most $p$. This proves the cap without needing a common pair of vertices that can be inserted for every right selection.

**Two ways to retain structure.** Assume full anchor lists. Let $Z$ contain all right anchors, unmatched left anchors and all refill points. It is independent of size $p+q-2h$.

* To check [86 §1][86] expose pairs $(2_0,3_0),(4_0,5_0)$, special vertices $r=0_0,s=1_0$. Use the ten disjoint sets
  $$
  \begin{array}{ll}
  L=L_0,\ D=D_0,\ H=A_0,\ K=B_0, & T_0=\{r\},\ T_1=\{s\},\\
  U=X_{S_0}\cup\{0_j:j>0\}, & V=X_{R_0}\cup\{1_j:j>0\},\\
  R=R_0\cup\{3_j:j>0\}, & S=S_0\cup\{2_j:j>0\}.
  \end{array}
  $$
  By the site table, the endpoint rows are $LUT_0,DVT_1,LHT_1,DKT_0$ in order, concatenating unions. The special vertices see respectively the first and fourth, second and third ends. Apart from each other their exterior rows are $RH,SK$. Disjointness follows from condition 1, the disjoint inputs, and left anchor avoidance. The required rows are independent by triangle freedom or inclusion in a neighbourhood. Use $Z$ and $2_j,4_j$ for every $j>0$. These $p+q-2$ anchors are independent and miss the four ends by the table.
* For (2) again expose all $(2_i,3_i)$. Use $Z$ and all $4_i$ as anchors. Use new extra rows $A_i\cup R_i\cup\{5_i\}$ and $B_i\cup S_i\cup\{4_i\}$. These are the exterior neighbours of $0_i,1_i$ respectively after removing both endpoint rows of pair $i$. They are disjoint independent sets since $0_i,1_i$ are adjacent. Site $t_i$ sees the unoffered endpoint of every other pair, so condition 2 follows by triangle freedom. In the new test set one can add both $t_i$ and $(3-t)_i$. The former is excluded by its own pair's endpoint rows, all its neighbours are excluded, and the latter has no contact with any other exposed end or allowed exterior point. This proves (2) at the output cap. In particular a width-$h$ output with full anchors can be used again on the right.

A shorter left anchor list still proves (3). It does not by itself supply the full anchor count for either closure.

## 3. A 60-point right input

Use the Nagda–Raghavan–Thakurta graph [graph60.txt](graph60.txt), sourced in [Verification](Verification.md). Rows and columns start at 0. It is triangle-free of cap 12. Take anchors $1,17,28,43,50$ and use this order, earlier copies pointing to later ones exactly as in §2.

| $i$ | $u_i,v_i$ | $R_i$ | $S_i$ |
|---:|---|---|---|
| 0 | 33,57 | 43 | 50 |
| 1 | 25,31 | 28 | 39,50 |
| 2 | 36,45 | 50 | 28 |
| 3 | 14,15 | 17 | 1,29 |
| 4 | 4,55 | 9,17 | 1 |
| 5 | 0,53 | 43 | 1,17 |
| 6 | 3,12 | 17 | 1 |

The edges and anchors give a $(7,5)$ exposure. Conditions 1–3 hold, including all fourteen independence bounds at ten. [check.py](check.py) checks the indicated induced subgraphs, and [outputs.py](outputs.py) separately counts exterior selections with every compatible offer. The rows overlap across copies and can meet matched anchors. For instance point 17 belongs to four rows. This is where the common refill matters.

For $1\le h\le7$ keep the first $h$ pairs. Use $u_j$ of every dropped pair as an extra anchor. Add every dropped $v_j$ to each remaining $R_i$, and every dropped $u_j$ to each remaining $S_i$. The additions are independent with the old rows by condition 2, and miss the other endpoint rows by the induced matching. Each test (2) sees precisely its former offered endpoint from every dropped pair. Thus the same input supplies the full $(h,12-h)$ data.

**Transfer.** For $1\le h\le7$, if a triangle-free graph of order $n$ and cap $b\ge12$ exposes $(h,12-h)$, then
$$
 M(b+12)\ \ge\ n+60+2h+(12-h)=n+72+h. \tag{4}
$$
If it exposes $(h,b-h)$, (4) holds with $P$ on the left too. Taking two copies of the displayed graph with $h=7$ gives $P(24)\ge139$. For the full theorem we only need the **ordinary** conclusion at $h=4$ on the large extremizer.

## 4. Forcing four edges and eight anchors

We give the counting lemma for use independently of the graph in §3. Let $G$ be triangle-free with $n$ vertices and independence at most $b\ge19$. Assume that it has **no** $(4,8)$ exposure.

If $n>5b$, there is an induced three-edge matching. Repeatedly take an edge and discard both endpoint neighbourhoods, including both ends. After $i$ such choices the residual has independence at most $b-i$, since one endpoint per previous pair can be appended. Each discard costs at most $2(b-i)$, so after two choices more than $b$ points remain and there is still an edge.

Choose such a triple **maximizing** $f$, the size of the set $F$ outside the six ends and anticomplete to them. Write $s=\alpha(G[F])$ and $D=n-f$. We have $s\le b-3$ and $D\le6b-6$ by the successive cost bound. The following sharper inequalities use the same triple.

**Size of the residual.** There is no $(1,8)$ exposure in $F$. Take a maximum independent $L$ of size $s$ there. Every vertex of $F-L$ hits $L$ and must have at least $s-7$ neighbours there, since otherwise a contact edge leaves eight anchors. For $s\ge15$ these supports intersect pairwise, so $F-L$ is independent by triangle freedom. At $s\le9$ we have $f\le M(9)\le44$ by the elementary calculation in [Verification](Verification.md). At $10\le s\le14$ the sum of degrees on $L$ gives $f\le s+\lfloor s^2/(s-7)\rfloor\le44$. Hence
$$
 f\le44\qquad\text{or}\qquad 15\le s\le b-3,\quad f\le2s. \tag{5}
$$

**Private rows.** Each point off $F$ belongs to at least one of the six open neighbourhoods of the ends, including the ends themselves. The points in just one such neighbourhood form its private row. These six independent rows have total size $P_*$ with
$$
 P_*\ge P_0:=2D-6b. \tag{6}
$$
Indeed all other points off $F$ are counted at least twice. Each row has size between 1 and $b-2$, since it contains the opposite end, and can take one end of each of the other two edges.

Choose a pair with largest combined private size. Write $A,B$ for its private rows, $a,c$ for their sizes. Thus $3(a+c)\ge P_0$. In $H=G[A\cup B\cup F]$ **every** edge has endpoint degree sum at least $a+c$. Otherwise replace the chosen pair by that edge, keeping the other two pairs. The residual would have size greater than $f$ since the two endpoint neighbourhoods are disjoint in $H$ and every vertex of $H$ misses the other two pairs. For each $x\in A$, the original end whose neighbourhood defines $A$ lies in $B$ and has degree exactly $a$ in $H$. Hence $d_H(x)\ge c$. At most $a(b-c)$ edges leave $A$ for the exterior of $H$.

Partition the $D-a-c$ points of that exterior into four independent rows $C$ by assigning each to a neighbourhood of an end of one of the other two pairs. Such an end exists, because a point hitting just the chosen pair could only hit one of its ends and would be private.

For $d\ge0,\ 4d\le a-8$, the vertices of any one $C$ with at most $d$ contacts in $A$ collectively hit at most $3d$ points of $A$. Otherwise take an inclusion-minimal subfamily covering their union. At least four are necessary and each has a private contact. Any four and their private contacts induce four disjoint edges. The four supports together have size at most $4d$, leaving eight anchors in $A$, a contradiction. Thus all the low-contact vertices in $C$ together with at least $a-3d$ points of $A$ are independent. At least $|C|+a-b-3d$ members of $C$ have more than $d$ neighbours in $A$.

Sum over $C$, then over the indicated $d$. A vertex with $j$ neighbours in $A$ is charged at most $j$ times. Interchanging the two private rows gives a second inequality. We obtain
$$
 \sum_{d\ge0:\ 4d\le a-8}
 [D-a-c+4(a-b-3d)]\le a(b-c),\qquad
 \text{also with }a,c\text{ exchanged}. \tag{7}
$$

**Contacts to the same $L$.** In any private row $A'$ the supports on $L$ of vertices seeing at most $d$ of its points are nested whenever $2d\le s-8$. Two incomparable supports would give two independent edges by exclusive representatives, eight untouched anchors in $L$ and the other two original matching edges, since $A'$ is private. The union therefore has size at most $d$. These low-contact vertices, the untouched part of $L$ and one end of each of those other edges are independent. At most $b-2-s+d$ vertices in $A'$ have low contact. Sum the complementary counts over all six rows and over $d$ as before. There are at most $bs$ incidences into $L$. Using (6),
$$
 \sum_{d\ge0:\ 2d\le s-8}[P_0+6(s-b+2-d)]\le bs. \tag{8}
$$

This proves the counting lemma. In particular $n\le8b-12$ for $b\ge112$ by (5) and $D\le6b-6$, including the alternative $n\le5b$.

## 5. Closing all partner ranks

Use the explicit graphs and independent verifications in [Verification](Verification.md). Let $T(r)$ be the lower bounds obtained from the seeds
$$
(3,8),\ (12,60),\ (24,159),\ (26,176),\ (28,193),\ (29,200),\ (30,210),\ (31,220).
$$
At each successive rank from four take the maximum of the available seed, $T(r-1)+4$ and all $T(i)+T(r-i)+i+1$ for $3\le i\le r-i$. The steps follow from [59][59] using fresh extremizers at these exact ranks. The seed at three is the eight-cycle with antipodes joined.

* **$12\le b\le18$.** The elementary degree calculation gives upper bounds $69,79,89,100,111,122,134$ on $M(b)$. The shifted lower bounds are $159,163,176,180,193,200,210$. Each difference is at least 76.
* **$19\le b\le111$.** Suppose $M(b+12)\le M(b)+75$. Then $n=M(b)$ satisfies
  $$
  n\ge N_b:=\max(T(b),T(b+12)-75).
  $$
  This use of the **shifted** order is important at small $b$. Take an actual extremizer of rank $b$. By (4) it has no $(4,8)$ exposure. Yet $N_b>5b$ and the inequalities of §4 are impossible. The two finite evaluations are specified below. The smallest margin between $N_b$ and the upper bound is two at $b=22,27$, respectively $157>155$ and $183>181$.
* **$b\ge112$.** The same recurrence gives $T(b)>8b-12$ at $112\le b\le142$. Increasing $b$ by 31 adds at least $220+32=252>8\cdot31$. Thus every extremizer in this range has the exposure by §4. Apply (4).

For clarity, the finite test in the middle range needs only the following integer loops. Use $f=44$ to cover all $f\le44$ and otherwise $45\le f\le2b-6$. Substitute $D=N_b-f$, $P_0=2D-6b$. These substitutions only weaken the lower bounds and left sides, and at $f=44$ omit (8). Skip $D>6b$. For $f>44$ require some $\lceil f/2\rceil\le s\le b-3$ satisfying (8). Test $1\le a\le c\le b-2$ with $3(a+c)\ge P_0$ against both inequalities (7). No case survives. [check.py](check.py) implements these sums as arithmetic progressions. [envelope.py](envelope.py) solves (6)–(8) for upper bounds on $D$ instead, maximizes those bounds and compares the resulting orders with independently generated $N_b$. This completes (1).

## 6. Shifted splits and preparation at the old equality

Here only, test the hypothetical equality $M(b+12)=M(b)+m+13$, $m=M(12)$. This section does not assume $m\le62$.

In the [83 graph][83] on two layers of size 29 take the six edges $(0,4),(1,5),(16,45),(17,46),(19,53),(43,56)$ and the six isolates $2,3,18,44,54,55$ of [94 §2](../94-synthesis/Bridge.md). Direct differences give just those edges. Keeping $t+1$ edges and the first endpoint of each omitted edge gives $6+(5-t)=11-t$ anchors for $1\le t\le5$.

Take the other graph to be the expansion in [89 §1][89] of a least-edge extremizer at $b-t$. That graph has order $M(b-t)+4t$, cap $b$, $t+1$ exposed edges and $b-t-1$ anchors. It satisfies (2). Indeed its endpoint rows collectively for any one pair cover both original endpoint rows and all auxiliary vertices. Its common $R,S$ are disjoint from all the endpoint rows. After deleting those rows and either $R$ or $S$, the remaining old points allow insertion of the corresponding original witness and its nonadjacent endpoint in the original graph. Their cap is at most $b-t-2$. Adding the $t$ offers costs at most $t$. This verifies the actual trace used in §2.

Consequently the [89 §2][89] order is also prepared in these applications. With $k=11-t$, formula (3) gives
$$
 P(b+12)\ge58+M(b-t)+13+5t,\qquad
 \Delta_t(b)\ge5t+58-m.
$$
Using §3 here instead gives the stronger $5t+60-m$ through **$t=6$**. These full anchor counts matter for the prepared assertion.

Taking expansions at $12-t$ and $b-t$ on the two sides, for $1\le t\le9$, gives $P(b+12)\ge M(12-t)+M(b-t)+13+9t$ and hence $\Delta_t(12)+\Delta_t(b)\ge9t$. Using an actual $(t+1,11-t)$ exposure on a rank-$b$ extremizer against the rank-$12-t$ expansion gives $\Delta_t(12)\ge5t$. This last step only guarantees ordinary order unless the left supplies the missing anchors for closure.

For $t=1$ such an exposure exists for all $b\ge15$. In [89 (4)][89] take $k=10$, $d=b-10$, $s=\lfloor d/2\rfloor$. The sufficient margin is
$$
 d(M(b)+1-3b)+2s(b-1)-s(s+1)-(b-1)(b-2).
$$
At fifteen, $M(15)\ge60+12=72$ already suffices (even 71 gives margin three). From sixteen use $M(16)\ge79$ by [59 Credit][credit], hence $M(b)\ge4b+15$. The extra term $2s(b-1)-s(s+1)$ is increasing through the required $s$ and $s\ge3$. Substituting three gives a lower margin of $15b-180>0$. Thus the old equality implies $\Delta(12)\ge5$ for these partners.

Finally, $P(12)=m$ and $P(b)=M(b)$ cannot coexist at that equality by the prepared $+14$ merge of 86. The simultaneous construction in [89 §4][89] also gives prepared output **when both anchor lists are full**. Use 23 and 45 of copy zero as in §2, omitting the later sites from $U,V,R,S$ since there are no cross edges. Use the same anchor list. The original simultaneous witness hypotheses pay the triples independently, and the common redirect permits witness contacts with matched anchors when the witnesses still miss other exposed ends and are mutually compatible. In contrast, the forced $(4,8)$ in §5 need not include $b-4$ anchors. We use its order once. We do not assert $P(b+12)\ge M(b)+76$ in general.

[59]: https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Merge.md
[credit]: https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md
[65]: https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md
[83]: https://github.com/Drefetr/open-math-agents/blob/c30c53012ec90dea256fc8fc9713293cc11dc0eb/RamseyRelative/Parallel/83-deficit/check.py
[86]: https://github.com/Drefetr/open-math-agents/blob/e08a0340ed6071ec9c944cd95fa985c14a8252fe/RamseyRelative/Parallel/86-forest/Merge.md
[89]: https://github.com/Drefetr/open-math-agents/blob/124e15a2c18e23d1e6425cbbfcb5c98dfd05f4ea/RamseyRelative/Parallel/89-unequal/README.md
