# Two incompatible partitions at high weight

Use [Six](Six.md) and [FivePatterns](FivePatterns.md), in particular $p=|P|\ge18$ and $X\ge\max(67,H+29)$. Let $P$ be the vertices of bare degree at least ten, and $B$ those of bare degree at least eleven. All are pure.

**Theorem.** If $B$ contains an independent six with at least four degrees at least twelve, some independent five in $P$ of combined degree at least 55 have at most 31 common nonneighbours outside the five.

Suppose instead that each such five has residual order at least 32. We will use independent sets in $P$ in which **every** five have weight at least 55. For such a six or seven the order of the common nonneighbourhood outside the roots is exactly 27 or 22 respectively, by the first argument of [SevenExchange](SevenExchange.md). Indeed all deletions used there qualify and the weight of the whole family is at least eleven per root by averaging.

## The partition from a six

Use any six $T$ satisfying the hypothesis, with degrees $q_i$ and $Q=\sum q_i\ge70$. Write $Y$ for its 27 common nonneighbours, $C_i$ for the singleton classes and $W$ for the classes of multiplicity at least two taken together. Omitting any root gives a residual of order $28+|C_i|$. At $Q\ge71$ the sum is at least 58. At $Q=70$ the six consist of four twelves and two elevens, so the sum is again at least 58. By FivePatterns the residual order is at most 32, hence exactly 32. It follows that $|C_i|=4$ for all $i$ and $|W|=10$.

**No singleton belongs to $P$.** If $a\in C_i\cap P$, replace root $i$ by $a$. Among the other five there are at least three twelves or larger, so any four of them have sum at least 46. Thus the new six still satisfy the five-subset requirement, and their common residual still has size 27. Three other members of $C_i$ move into it and the old root sees $a$, so $a$ sees exactly three vertices in $Y$. For $j\ne i$ the new singleton at $j$ gains all $c_{ij}$ vertices of the old exact pair class $C_{ij}$, since they share the old root $i$ with $a$. Its size remains at least four by the five-subset requirement and the supposed residual lower bound. Hence $a$ sees at most $c_{ij}$ members of $C_j$.

The old root $i$ has $q_i-4$ neighbours in $W$ unavailable to $a$. Put $g_i=14-q_i$ and $u_i=\sum_{j\ne i}c_{ij}$. Counting the old root and the possible neighbours just listed gives
$$
 10\le d(a)\le 4+g_i+u_i,\qquad u_i\ge q_i-8.
$$
On $W$ there are $60-(Q-24)=84-Q\le14$ missing root incidences. These include $g_i$ at $i$ and four others at each of the $u_i$ pair positions. This costs at least $g_i+4u_i\ge3q_i-18\ge15$, impossible.

**All remaining members of $P$ outside $W$ extend the six together.** Any $y\in Y\cap P$ extends $T$ to a seven still satisfying the five-subset requirement. It therefore sees four vertices in $Y$. Every singleton size in the seven is four by deleting one root, so $y$ misses all six original singleton classes. Consequently it sees at least six of the ten in $W$. Any two such $y$ share a neighbour and are nonadjacent by purity.

Their four-sets of neighbours in $Y$ are disjoint. For distinct $y,y'$ drop a smallest root from $T$ and add both. Among the remaining five original roots at least four have degree at least twelve. Any three have sum at least 35. The resulting seven therefore still satisfy the five-subset requirement. Its residual contains the dropped root, its four singleton vertices, and those of the 25 other members of $Y$ missed by both $y,y^\prime$. This is at least $5+25-8=22$ vertices and is strictly more if the two four-sets meet. The residual size is exactly 22.

Put $R=T\cup(Y\cap P)$, $r=|R|$. The disjoint five-sets in $Y$ give $r\le11$. The set $R$ is independent and $P\subseteq R\cup W$, so $r\ge p-10\ge8$. Each root in $R$ has exactly four singleton positions, and all its other neighbours are in $W$. All $4r$ singleton positions lie outside $P$.

## Clipping against the partition

For $x\in R$ let $F(d(x))$ be the two-contact floor $61,73,82,93$ in order of degrees from ten through thirteen, as in [Families](../Families.md). Write $t_w=|N(w)\cap R|$ for $w\in W$, $D=\sum_{x\in R}d(x)$ and $t=D-4r=\sum_W t_w$. Then
$$
 \sum_{x\in R}F(d(x))\le
 2r(r-1)+16r+4(H-p)+\sum_{w\in W} t_w(13-t_w).
$$
Indeed the other roots contribute at most two clipped contacts each. Singleton anchors have bare degree at most nine, and at most $H-p$ of them have bare degree above five. Each has already spent one bare incidence. The remaining anchors spend $t_w$ incidences on the roots and can serve each such root with at most $13-t_w$ further bare contacts.

Run `python3 -B Concentration.py`. The checker enumerates the root degrees and $18\le p\le r+10$. It uses $X\le X_0=D-9r+4(p-r)$, hence $X_0\ge67$ and $H\le\min(43,X_0-29)$. It maximises the last sum by balancing the ten integer multiplicities. Every surviving case has $p=r+10$, so $P=R\sqcup W$. The separate maxima are

| $r$ | Cases | $D$ | $X_0-67$ | $10r-t$ |
|---:|---:|---:|---:|---:|
| 8 | 16 | 104 | 5 | 13 |
| 9 | 42 | 112 | 4 | 18 |
| 10 | 57 | 120 | 3 | 23 |
| 11 | 34 | 127 | 1 | 28 |

## The second partition

All ten members of $W$ now belong to $P$. Their total shortfall from thirteen is $X_0-X\le5$. In particular at most one is a ten and at most two fall below twelve.

An edge inside $W$ has endpoints with disjoint root supports. Each edge in a matching costs at least $r$ missing incidences, so the final column bounds its size by two, or by one at $r=8$. In a triangle-free graph with matching number at most one, all edges have a common endpoint if there are any edges. With matching number at most two delete both ends of one edge, if present, and then remove at most one more vertex by the preceding observation. Thus $W$ has an independent set $I$ of size at least seven, and at least nine at $r=8$.

Take six members of $I$ in $B$, necessarily with at least four degrees of twelve or more. Construct the partition again from this six. The new independent side $R'$ contains all of $I$ since the construction takes every common nonneighbour in $P$. Also $R'\subseteq W$, because each vertex of the original $R$ sees at least six of the ten members of $W$ and hence meets the new six. The table forces $|R'|=p-10=r$. This rules out $r=8$ by $|I|\ge9$, and $r=11$ by $|W|=10$. At $r=9$ the two disjoint sides contribute at most $2(112-81)$ to $X$, with just one other vertex of $P$, giving $X\le66$. At $r=10$ they give $X\le2(120-90)=60$. Both contradict $X\ge67$.

## Another sufficient condition

The same conclusion holds if there is an independent six in $P$ of combined weight at least 73. If all six belong to $B$, at most two can fall below twelve, so the first theorem applies. Otherwise there is just one ten, since two would cap the sum at 72. All deletions have sum at least 60 and the four smallest weights sum to at least $73-26=47$. Thus all five-subset tests used in the singleton replacement and single-vertex extension remain valid. The missing incidence budget is at most eleven and the replacement costs at least $3q_i-18\ge12$. After dropping the ten, the three smallest remaining weights sum to at least $73-10-26=37$, as needed in the two-vertex extension. All later counts and the second partition are unchanged.
