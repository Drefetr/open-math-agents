# A third disjoint outer row contradicts the order at $2p+1$

This is a paper supplement to [§3](README.md). It uses two identical copies with the identity matching throughout. The role of the construction is to force an exchange between **different maximum anchor sets of one fixed exposure**. It does not require a successful matching between different inputs.

**Theorem.** Let $P$ be triangle-free of order $m=M(p)$ and cap $p\ge10$. Expose an edge $ab$ with $p-1$ independent anchors outside both closed neighbourhoods. If three distinct witnesses in the endpoint rows have pairwise disjoint outer rows, then

$$
 M(2p+1)\ge 2m+p+6.
$$

Write $A=N(a)-b$, $B=N(b)-a$, $E=P-\{a,b\}$ and $Z=E-(A\cup B)$. An outer row is the neighbourhood in $Z$ of a witness in $A\cup B$. It meets every independent $(p-1)$-set of $Z$, since otherwise one could add the witness and its opposite endpoint. Name the three rows $U,V,W$, with the witnesses of $V,W$ on the same side, say in $A$. They are nonadjacent. In the second copy use $C,D,R,S,T$ for $A,B,U,V,W$ respectively. Each row is independent and within each copy the five rows are pairwise disjoint.

Suppose the claimed inequality fails. For **each** independent $(p-1)$-set $I$ of $Z$, match its two copies in the two copies of $E$, joining corresponding anchors and adding the $p-1$ independent $f_i$ as in [39 §1](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md). Add the sites below, with X denoting site ten. No site sees an $f_i$.

| Site | Left | Right | Neighbours |
|---|---|---|---|
| 0 | B | S | 356X |
| 1 | U | S | 3469X |
| 2 | A | R | 349X |
| 3 | W | C | 0127 |
| 4 | V | T | 1258 |
| 5 | A | D | 049 |
| 6 | A | T | 017 |
| 7 | B | D | 368 |
| 8 | U | C | 47X |
| 9 | B | C | 125 |
| X | W | D | 0128 |

The site graph is triangle-free, adjacent sites use distinct rows in each column and the only sites with outer rows in both columns have noncorresponding entries. This proves triangle freedom, including the matching edges. The order is $2(m-2)+(p-1)+11=2m+p+6$. Hence the graph has an independent set of size at least $2p+2$.

## All but one site set

For the selected sites $F$ let $e$ count columns containing an endpoint row, $h$ count columns containing both endpoint rows and $d$ count corresponding pairs $UR,VS,WT$ represented on both sides. The finite table gives

$$
 |F|\le 1+e+\min(h,d)
 \qquad\text{unless }F=3469\mathrm X.
$$

There are $1,11,35,40,15,1$ independent sets by sizes zero through five and none larger. To check the table, start at the empty set and add each possible next higher label outside the current neighbourhood union. For each selection count the three quantities above. [check.py](check.py) also enumerates all $2048$ masks by pair exclusion and checks the exception independently by assigning explicit distinct requests to the two columns. Its digit A in a site string denotes X here.

For a nonexceptional set, request an endpoint in each of the $e$ columns and use distinct represented pairs to request one more point in $\min(h,d)$ of the $h$ columns. At a request, both copies of every anchor in the relevant outer row were excluded by sites. Refill selected $f_i$ there on the opposite side from the request. Distinct pairs use disjoint index sets. Elsewhere use any unused mate. All missed endpoint rows stay missed. Each double request restores its witness and opposite endpoint. The two original copies would accommodate at least $2p+1$ points in total, impossible.

## The exchange forced by the exceptional set

For $3469\mathrm X$ the old part has size at least $2p-3$. It avoids $A,B,V,W$ on the left and $C,D,T$ on the right. Every refill lies in the two copies of $Z$, each of independence at most $p-1$. Let $k$ count selected $f_i$ indexed by $I\cap W$. Both mates of these $k$ are absent. Fix arbitrary legal choices at all other indices.

If $k=0$, both copies still miss $W$ (called $T$ on the right) and each has size at most $p-2$. So $k>0$. With all $k$ sent left the right size is at most $p-2$, forcing exactly $p-1$ left and $p-2$ right. Sending all $k$ right now gives $p-2+k\le p-1$. Thus $k=1$.

The first refill gives an independent $(p-1)$-set $J$ of $Z$ with

$$
 |J\cap W|=1,\qquad |J\cap V|\le |I\cap V|.
$$

The second bound holds because the original left selection missed $V$ and only anchors of $I$ could have been added. Exchange the names $V,W$ and $S,T$ in the whole construction first to force a singleton on $V$. Then use the resulting anchor set in the displayed orientation to get a singleton on $W$ while retaining the singleton on $V$, which cannot be lost entirely. This uses the order bound twice on two actual graphs.

Take that final anchor set together with $b$. Each of the two witnesses in $A$ has exactly one neighbour in this top, at different anchors by disjointness. They are nonadjacent, so the two contacts induce just two edges with the other $p-2$ members of the top as common anchors. [65 §3(1)](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) with $q=p$ gives $2m+p+6$ at $2p+1$, a contradiction.

In particular at equality **among any three neighbours of a vertex of a rank-$p$ extremizer, some two have another common neighbour**. Indeed §3 of the main note gives minimum degree at least five and criticality. Expose an edge to a fourth neighbour and apply the theorem. Disjoint outer rows are the hypothesis here. The proof does not promote any pair of disjoint rows to a triple.
