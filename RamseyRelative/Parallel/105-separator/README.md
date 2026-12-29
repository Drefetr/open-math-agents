# 105 · Fifteen separator labels are impossible

**Theorem.** In a finite simple $K_4$-free failure at the least failing cap $C$, of order $M(C)+1$, a partition $A,Z,B$ with anticomplete unsignable shores satisfies **$|Z|\ge16$**. Separator contacts may be marked. No edge optimization on the host is needed.

In fact the following two statements suffice.

1. Every unsignable domain of ambient safe rank at most twelve has order at most **61**.
2. **Twelve-rank gain.** If $M(12)\le62$, then for every $l\ge12$,
   $$
   M(l+12)\ \ge\ M(l)+75. \tag{1}
   $$
   For $l\ge15$ the proof of (1) is unconditional.

[Rows.md](Rows.md) starts with the original tops, including simultaneous witnesses, a new boundary test for the last six labels, fixed erasures and the marked version. The decisive step here exchanges the roles in the Ramsey construction. Put the three witnessed edges on a fixed **60**-point graph. Only an induced matching with nine isolated points is required on the variable side. The same anchor can meet witnesses in different copies. One refill rule handles all requests.

These are paper results using inherited theorems and two independently checked graph constructions. [Checks.md](Checks.md) gives the precise dependencies, pins, finite proofs, commands and scope of [Separator105.lean](Separator105.lean).

## 1. The order ceiling

An edge is bare if it is on no triangle, marked otherwise. Safety excludes bare edges and triangles. A top attains the ambient safe rank $\rho$. A good signing splits every triangle between the two signs. We write $M(r)=R(3,r+1)-1$, $M(0)=0$ and $\Delta_j(r)=M(r)-M(r-j)$, $\Delta=\Delta_1$. We use [94, Bridge §§1–2](../94-synthesis/Bridge.md), including its corrected extension table. Intrinsic safety after restriction implies ambient safety.

Let $D$ be an unsignable domain of rank at most twelve and order $N$. Choose a single edge-minimal unsignable subgraph $Q$ inside it. Put $q=|\operatorname{supp} Q|>0$ and $E=\sum_{v\in\operatorname{supp} Q}(d_Q(v)-8)$. The rank-twelve row sum of [83 §§1–4](https://github.com/Drefetr/open-math-agents/blob/c30c53012ec90dea256fc8fc9713293cc11dc0eb/RamseyRelative/Parallel/83-deficit/README.md) gives
$$
                 8Nq+35E\le512q .
$$
In particular $N\le62$ by $E\ge16$ as in 94. Every $Q$-degree is at most twelve since the neighbourhood in $D$ is safe.

**Use the density of that same witness.** The project gives $760q\le1524E$ in this range. Here is the deduction from the existing local theorems, to specify why no small-excess or order-specific estimate is being presumed. Relabel the support into 67 slots and pad by isolates, possible by $q\le62$. Padding preserves minimality, triangle counts and the degrees on the support. A signing on either support restricts or extends across isolates, also for proper edge subgraphs. Use the resulting critical graph alone.

* [Witness16.priceTests](../../../Witness16/Screens.lean) requires only $K_4$-freeness and minimality. Its first field gives score at most $488+1680(d-8)$ at a supported vertex of degree $d\le9$. Its second field and [LowerDensity.tenStrict](../../../order67_lean/lowerdensity/Prices.lean) give score $<3776$ at ten.
* [Witness16.score_large](../../../Witness16/Pressure.lean) gives at most $d\max(484,52(d-4))$ at eleven and twelve. These bounds are $5324,5808$, respectively, below $5528,7208$. Thus the slack $488+1680(d-8)-\mathrm{score}$ is nonnegative at every supported point and the defined slack is zero on isolates. We use the degree cases directly. The separate lemma `slack_local` in that file has an extra excess hypothesis.
* [LowerDensity.slackBound](../../../order67_lean/lowerdensity/Prices.lean) bounds total slack by $1524E-760q$. Equivalently the signed transfers cancel and the sum of the scores is $312$ times the triangle count, at least $312$ times the edge count by incidence rank. This proves the stated density inequality.

At $N\ge62$ the first inequality gives $35E\le16q$, impossible since $35\cdot760>16\cdot1524$. This proves the ceiling. Nothing here requires the ambient host to have order 67 or an optimized edge set.

## 2. A reusable merge with shared anchor requests

We use two **triangle-free** graphs $P,Q_0$ of independence at most $p,r$. An exposure $(h,k)$ means an induced $hK_2\sqcup kK_1$. In $P$ take such an exposure with anchors $x_j$. In $Q_0$ take $h$ mutually disjoint and pairwise anticomplete four-sets $(c_i,d_i,z_i,w_i)$, with $c_id_i$ an edge. Suppress the index $i$ within a copy. Write
$$
 L=N(c)-\{d\},\quad D=N(d)-\{c\},\quad
 T=V(Q_0)-(\{c,d\}\cup L\cup D).
$$
Require $z,w\in L\cup D$ and disjoint $R=N(z)\cap T$, $S=N(w)\cap T$, in the whole input. Also take $k$ independent anchors $y_j$ in $Q_0$ outside all four-sets, missing every $c_i,d_i$. They **may see witnesses** $z_i,w_i$. Then
$$
            M(p+r)\ge |P|+|Q_0|+2h+k. \tag{2}
$$
This combines the redirect in [89 §2](https://github.com/Drefetr/open-math-agents/blob/124e15a2c18e23d1e6425cbbfcb5c98dfd05f4ea/RamseyRelative/Parallel/89-unequal/README.md) with its simultaneous restoration in §4. The latter's hypothesis that the anchors avoid all witnesses can be dropped.

**Construction.** Delete the $2h$ exposed ends on the left and all $c_i,d_i$ on the right. In a copy let $A',B'$ be the two deleted left endpoint neighbourhoods restricted to retained points. Likewise use the restricted right rows below. Add the matching $x_jy_j$. Add independent vertices $f_j$ adjacent just to the union of the two original anchor neighbourhoods on retained vertices, taken before matching. Put $X_U=\{x_j:y_j\in U\}$. Install six sites per copy, with no edges between copies or to the $f_j$.

| Site | Left row | Right row | Neighbours within copy |
|---|---|---|---|
| 0 | $A'$ | $R$ | 1, 2, 5 |
| 1 | $B'$ | $S$ | 0, 3, 4 |
| 2 | $X_S$ | $L$ | 0, 3 |
| 3 | $X_R$ | $D$ | 1, 2 |
| 4 | $A'$ | $L$ | 1, 5 |
| 5 | $B'$ | $D$ | 0, 4 |

The matching creates no triangle. Every row is independent, including across the matching because at least one part misses all anchors. This also holds for the refill rows. The site graph is bipartite with classes $034,125$. Adjacent rows are disjoint by endpoint neighbourhood disjointness, $R\cap S=\varnothing$, the definition of $T$, and anchor avoidance of endpoint rows. For edge $23$ this uses $X_R\cap X_S=\varnothing$. Hence the output is triangle-free.

**One simultaneous restoration.** Given an independent selection, set aside all sites. Replace each selected $f_j$ by $x_j$ whenever that anchor was absent and by $y_j$ otherwise. Forget the matching. This is possible since at least one anchor was absent and all neighbours of both in their own retained graphs were excluded. The choices preserve independence and do not fill any missed endpoint row.

A singleton site allows one endpoint back from a side with an endpoint row. Any independent pair allows one on each side since the two sites missing left endpoint rows are adjacent, and likewise on the right. The only independent triples are $034$ and $125$. In $034$ restore the left endpoint for $A'$. Both $L,D$ were missed and remain empty, and $R$ is still empty. Indeed site 0 excluded $R$ and site 3 excluded $X_R$, so no refill can put back any $y_j\in R$. Restore $z$ and the right endpoint not adjacent to it. The witness itself was excluded by $L,D$, and all its retained neighbours lie in $L\cup D\cup R$. In $125$ use $B',S,X_S,w$ in the same way. These arguments apply simultaneously even when one $y_j$ belongs to several requested rows. Every request for its absence forces the same left-first refill. Different copies restore mutually nonadjacent points by the exposure and four-set hypotheses. Thus at least as many original points can be restored as there were sites selected. The cap follows, and the order change is $-4h+6h+k$, proving (2).

**Fixed right input.** In [graph60.g6](graph60.g6), numbered from zero, use
$$
 (0,6,23,29),\qquad(1,21,44,55),\qquad(2,11,8,39)
$$
and anchors $3,4,14,16,19,31,33,45,47$. The graph of Nagda, Raghavan and Thakurta has independence twelve. The witness traces on the anchors in order are
$$
 (\{3,14,19\},\{33\}),\quad(\{45\},\{4\}),\quad
 (\{4,14,31\},\{16,19,33,45\}).
$$
For example, the last request can overlap each of the first two copies. [check.py](check.py) verifies all hypotheses. Consequently an extremizer at $l$ with a $(3,9)$ exposure yields the gain $60+6+9=75$.

## 3. Finding the three edges on the variable side

Take a triangle-free graph of order $n=M(l)$ with independence at most $l$, minimizing its edge count among **triangle-free extremizers only**. Every edge is critical for independence, as deleting it stays triangle-free. For an edge $uv$, deleting just the edge therefore gives an independent $(l+1)$-set containing both ends. Put $I$ equal to its other $l-1$ points. They miss both ends. We always have an edge in the ranges below. Write $D_0=d(u)+d(v)\le2l$, using triangle freedom.

The two open neighbourhoods are disjoint and include both ends between them. Their $D_0-2$ other points each see $I$, since otherwise one could take that point with $I$ and the opposite endpoint. For the $n+1-l-D_0$ points outside these neighbourhoods and $I$ use their **actual** nonempty rows into $I$. An empty row also permits an increase.

Assume no $(3,9)$ exposure. Two nonadjacent outside points with incomparable rows whose union has size at most $l-10$ would give such an exposure. Match each to one exclusive point of its row, use $uv$ and take nine untouched points of $I$.

Write $l=2s+10+o$ with $o\in\{0,1\}$ and put $K=s+1+o$. For $1\le j\le s$, rows of size at most $j$ have width at most two under inclusion, breaking ties on identical rows by a fixed total order. Three incomparable points would form a triangle. In any chain the vertices share a point of the smallest row, so they are independent. They can replace the largest row in $I$ while retaining $u$. Hence each chain has at most $j$ members. Grouping by the longest chain ending at a point now gives at most $j$ antichains of size at most two, hence at most $2j$ such rows.

If $o=1$, distinct $(s+1)$-rows are disjoint. Intersecting ones give nonadjacent points and union at most $2s+1=l-10$. Each row occurs at most its size by the same replacement. There are thus at most $l-1$ occurrences at this size. The deficit below $K$ summed over all outside rows is at most
$$
                 s(s+1)+o(2s+l-1).
$$
Indeed sum the counts of sizes at most $j$ over $j=1,\ldots,K-1$. Including the earlier $D_0-2$ contacts and bounding degrees in $I$ by $l$ gives
$$
 K(n+1-l-D_0)-s(s+1)-o(2s+l-1)+D_0-2\le l(l-1).
$$
The left side is minimized at $D_0=2l$. We have proved the reusable sufficient condition for a $(3,9)$ exposure
$$
      K(n-3l+1)-s(s+1)-o(2s+l-1)>(l-1)(l-2). \tag{3}
$$

## 4. A uniform gain and the separator

The second finite input is $M(24)\ge159$ from the circulant of Coniglio, Furini, Ljubić, San Segundo, Thüerauf and Traversi. Both finite inputs are verified here independently of the database verdicts. Use the established four-point step for starting ranks at least three and the ordinary merge $M(p+q)\ge M(p)+M(q)+p+1$ for $1\le p\le q$, $q\ge3$.

First let $l\ge15$. Suppose (1) fails, so $n\ge M(l+12)-74$. With $r=l-12$ the merge at $24,r$ gives
$$
                    n\ge86+M(r)+\min(24,r).
$$
The following lower bounds suffice. Margins are left minus right in (3) at the indicated lower bound.

| $l$ | Lower bound on $n$ | Reason | Minimum margin |
|---|---|---|---|
| 15 | 97 | $M(3)\ge8$ | 6 |
| 16–19 | $5l+23$ | $M(4)\ge13$ then four-point steps | 2 |
| 20–35 | $5l+29$ | $M(8)\ge35$ then four-point steps | 48 |
| 36–47 | $5l+36$ | merge $24,l-24$ directly, using $M(u)\ge4u-4$ at $u=l-24$ | 126 |
| $\ge48$ | $6l$ | $M(48)\ge343$, iterate as below | positive |

For the last line $M(48+t)\ge343+4t\ge6(48+t)$ for $0\le t<24$. Each further 24 ranks gains at least $159+25=184$. The margins for $l=2s+10,2s+11$ are then $s^2+2s-41,s^2+3s-32$, positive for $s\ge19$. The small lines can be checked at both endpoints of each parity since the margin is concave quadratic there. Thus (3) supplies the exposure and (2) contradicts the supposition.

Now suppose $M(12)\le62$. The elementary recurrence $M(j)\le M(j-1)+j+1$ follows by removing a vertex and its neighbourhood in a triangle-free extremizer. Thus $M(13)\le76$ and $M(14)\le91$. Meanwhile $M(24),M(25),M(26)$ are at least $159,163,167$. This proves (1) also at $l=12,13,14$.

Finally apply [94 §2](../94-synthesis/Bridge.md). For clarity, put $a=\rho(A), b=\rho(B)$, $j=C-a-b\ge0$ and $m=\min(a,b)$. The two ranks are positive and below $C$. The prior inequality is
$$
 |Z|\ge m+2+4j+\lfloor j/3\rfloor+d(a)+d(b)+[j=0]
$$
with deficits $14,7,3,0$ at $9,10,11,\ge12$. At $j=0$ a label is blocked on at least one shore since increasing selections would unite through it. This supplies the last unit and works with marked incidences. Hence at fifteen $j=0,m=12$, one shore $A$ is deficient by one and $B$ full. Every $A+x$ is blocked because $B+x$ exceeds the order bound for rank $b$. Thus either $B$ or any $A+x$ gives a full-order unsignable domain at rank twelve. By §1, $M(12)\le61$. With $l=\max(a,b)$ the required equality
$$
                  M(l+12)=M(l)+M(12)+13\le M(l)+74
$$
contradicts (1). This works for arbitrary incidences. No signing, optimum or surviving separator after an edit has been assumed.

## 5. Consequence and hand-off to 111

Use the uniform separator floor **16**. The same floor applies to the exterior of two anticomplete whole nontrivial marked components in a globally minimum-marked failure, since 94 §3 then supplies unsignability. The minimum is needed only for that application. In the $k=4$ equality at 54 of 94 §3, any such two components still have all the other vertices outside them. The new two-shore theorem alone gives no increase of the four-component floor.

The first unresolved step for this approach is sixteen. Still $j=0$, and either $m=13$ with unit total deficiency or $m=12$ with total deficiency $e=1$ or $2$. Indeed the ordinary merge gives $m+2+e\le16$ and blocking gives $e\ge1$. In the twelve case an unsignable domain at budget twelve has order at least $M(12)-e+1$, using the smaller shore itself or enlarging it by a label if all the deficiency lies there. Hence $M(12)\le60+e$. But
$$
 M(l+12)-M(l)=M(12)+15-e\le75 .
$$
So equality holds throughout by (1), forcing $M(12)=61$ or $62$ respectively, and $l\ge15$ since the small lines give at least 76. A gain of 76 or an order ceiling of 60 would remove both twelve cases. Nothing here forces a separator in an arbitrary first failure. The unrestricted comparison remains open.
