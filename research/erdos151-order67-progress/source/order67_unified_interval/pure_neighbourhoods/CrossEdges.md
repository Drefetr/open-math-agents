# Excess cross edges and a family second moment

Use the notation and [mixed choices](Pairs.md#mixed-choices-at-two-thirteens) for a nonadjacent $(p,13)$ pair. Put $k=p-i$, $j=\sum_{v\in I}(b_v-2)$ and $c=e_{\rm bare}(A,B)$. There is a bare matching from $A$ into $B$ covering all $k$ vertices of $A$. Then

$$
 c\ge k+\left\lceil\frac{(|R|-j-12(13-p))_+}{11}\right\rceil . \tag{1}
$$

In fact this holds for **every** such matching with the following more precise capacities. A matched $b$ is pinned when its partner has at least two bare neighbours in $B$. Write $B_0$ for the unmatched positions and $B_1$ for the pinned positions. Then

$$
 |R|\le j+\sum_{v\in B_0\cup B_1}(b_v-1-b_A(v)),\qquad |B_1|\le c-k .
$$

Here $b_A$ counts bare neighbours in $A$. If $z\in R$ misses all these fixed positions and $I$ in bare contacts, switch the matched positions touched bare by $z$ to their partners. Such partners have no bare edge to any retained position, and miss $z$ even in ordinary adjacency, since they share the replaced position with $z$ by a bare edge. The switched union is bipartite and extending it by $z$ makes neither a bare edge nor a triangle. This proves the first inequality. The second charges a distinct extra edge to each pinned position. An unmatched or pinned position supplies at most twelve or eleven bare contacts to $R$ respectively. A low position reduces its corresponding maximum by eight.

For example, in the absence of any information on the shared anchors use $j\le11i$. The table gives **bare edge** lower bounds, distinct from the matching sizes. The matching bound alone suffices for larger $i$.

| Pair | $i=1$ | $i=2$ | $i=3$ |
|---|---:|---:|---:|
| 13,13 | 15 | 13 | 11 |
| 12,13 | 13 | 11 | 9 |
| 11,13 | 11 | 9 | 8 |
| 10,13 | 9 | 8 | 7 |

For two thirteens with $l$ low shared positions the additional count above $13-i$ is at least $\lceil(39-10i+8l)_+/11\rceil$. In particular at $i=1$ with a shared low it is at least four. With precisely two contributors and a thirteen, all anchors of that thirteen in the nonadjacent case have bare degree at most nine. The anchor degree bound then gives
$$
 4\ell+\gamma_\ell+(i-3)_+\le5.
$$
It leaves at most one low anchor, and $i\le8$ or $i\le4$ according as $\ell=0$ or $1$. This deduction precedes the stronger exclusion in [Width](Width.md).

## Summation over thirteens

Write $s_v=|N(v)\cap P|$, $N=|P|$, where $P$ comprises the thirteens. Define $J=\sum_{x\in P}s_x$, $Q=\sum_v s_v(s_v-1)$ and $Q_L=\sum_{v\text{ low}}s_v(s_v-1)$. These are the oriented adjacent pair count, the sum of intersections over oriented distinct pairs, and the part of that sum at low anchors. Let $K=N(N-1)-J$. Then
$$
 11J+13K-Q+\left\lceil\frac{(39K-10Q+8Q_L)_+}{11}\right\rceil
 \le \sum_{uv\text{ oriented bare}} (s_u-[v\in P])(s_v-[u\in P])
 \le \sum_v\left((b_v-s_v)s_v^2+s_v(s_v-1)^2\right).
$$

The middle term counts oriented paths of length three with distinct endpoints in $P$. The subtractions exclude immediate returns. A coincident endpoint would create a triangle on a bare edge. Thus the count is exactly the sum of cross-edge counts $c$ over oriented root pairs, also when the roots are adjacent. In a nonadjacent pair neither internal position can be shared, since that would force a triangle. The first inequality uses (1) and the adjacent matching bound eleven. The second uses $2ab\le a^2+b^2$ on each edge. This additional moment can be imposed independently of the price certificates.

There is also a local bound on concentration. For any $x\in P$,

$$
 \sum_{y\in P\setminus N[x]}(i_{xy}-3)_+
 \le 5-4\ell_x-\gamma_{\ell_x}+\sum_{v\in N(x)}(b_v-9)_+ .
$$

This follows from [AnchorDemand](AnchorDemand.md) by upper bounding the anchor degree sum and retaining only losses to other thirteens. A repeated low contact can be charged in addition. For example, if two thirteens have identical neighbourhoods, their shared anchors must carry at least five units of $X$, hence at least two other contributors.
