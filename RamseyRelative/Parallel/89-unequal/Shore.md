# An unsignable domain at rank eleven has at most 54 points

**Paper supplement to §7.** Let $A$ be a domain of ambient safe rank at most 11 in a finite $K_4$-free host. If $G[A]$ has no signing splitting every triangle, then $N=|A|\le54$. This uses neither minimality of the host nor the Ramsey comparison. In the fourteen-cut of [77 §4](../77-synthesis/Bridge.md), both the full shore and the deficient shore enlarged by one separator vertex are unsignable at full order for their respective ranks. Thus **$M(11)\le54$ is necessary**, whichever shore has the lesser rank. This excludes the high-order branch of the dichotomy in [§5](README.md) for that application alone.

## Contacts with a link

Use [61, Rank §§1–2][61]. Inside the domain take a minimal unsignable edge subgraph $Q$ without isolates. Sums over $v$ run over its vertices. Put $P=N_Q(v)$, $h=h_v=|P|$, $m=m_v=|E(Q[P])|$ and let $b=b_v$ count ambient bare neighbours of $v$ inside $A$. The inputs from 61 are
$$
 8\le h,\qquad h+b\le11,\qquad \delta(Q[P])\ge2,\qquad
 U=\sum_v m_v=\sum_{e\in E(Q)} c_e\ge 3H/2,\qquad H=\sum_v h_v,
$$
where $c_e$ counts triangles through $e$ in $Q$. These use the link signing lemma, neighbourhood safety, minimality on edges, and the full column rank of the triangle-edge incidence matrix.

In $A-(P\cup\{v\})$ let $L$ be the vertices individually extending $P$ in ambient safety, and $\ell=|L|$. For each $x$ in this exterior let $t_x$ count ambient marked contacts into $P$, and put $W_v=\sum_x(t_x-2)_+$, $B_v=\sum_{u\in P} b_u$. Then
$$
 2N\le 2+12h+2\ell-2m+B_v-W_v-\lambda_v,\qquad
 \lambda_v=|\{x\in L:t_x>0\}|. \tag{9}
$$
Indeed marked contacts number at most $10h-2m-B_v$. Count each bare contact twice. A point outside $L$ needs either a bare contact or two marked contacts closing a triangle. This leaves at least $(t_x-2)_+$ extra at every point and a further unit at each point counted by $\lambda_v$.

For $h=9,10,11$ use the slack-two, slack-one and slack-zero bounds of 61. For $h=8$ and $b=0,1,2,3$ the bounds on $\ell$ are respectively $17,12,11,9$. Here are details.

* Four independent vertices in $L$ would extend $P$ simultaneously. A $K_4$-free graph with independence at most three has at most 17 vertices. Indeed among the other 17 vertices on 18 points there are nine neighbours or nine non-neighbours. Apply the triangle-free nine-point bound of 77 §1 to the neighbours or the complement on the non-neighbours.
* The $b$ bare neighbours of $v$ form an independent set in $L$ with no contact to $P$. Each has at most three bare contacts in $L$, since those contacts are independent. Points outside these $b$ vertices with no bare contact to any of them extend $P$ together with all $b$ individually. For $b=1$ this leaves at most eight such points by the slack-two bound (no independent triple and no $K_4$). For $b=2$ they form a clique of size at most three. Thus $\ell\le1+3+8$ or $\ell\le2+6+3$, respectively.
* For $b=3$ call the bare neighbours $t_1,t_2,t_3$. Every other point of $L$ needs a bare contact to one of them. At most one point has sole bare contact $t_i$, since two such points would be nonadjacent and could join $P$ with the other two bare neighbours. There are at most nine incidences, so at most six points beyond the three. At equality there are three singles $s_i$ and three doubles, one $d_{ij}$ per pair since each $t_i$ has exactly two double contacts.
* At this equality $\lambda_v\ge3$. For distinct $i,j,k$ the points $s_i,s_j,d_{ij},t_k$ cannot all join $P$. The double is nonadjacent to both singles by their shared bare contacts. The vertex $t_k$ misses $P$ and has no bare contact with the three. If $s_i,s_j$ were nonadjacent, the extension would work. Thus the singles form a triangle. Now $t_k$ misses $s_i,s_j$, since its edge to $s_k$ is bare. The edge $s_i s_j$ is marked, and the only possible obstruction to the same extension is a triangle on $s_i,s_j$ and a point of $P$. Thus every single contributes to $\lambda_v$.

In particular at $(h,b)=(8,3)$ we may always use $2\ell-\lambda_v\le16$ in (9).

## Repeated contacts in the witness itself

Set $V_v=\sum_{u\in P}(c_{vu}-3)^2$. For an exterior $x$ let $r_x$ be its number of contacts into $P$ **in $Q$**, zero off the witness, and $e_x$ the edge count on these contacts in $Q[P]$. Thus $r_x\le t_x$. Put
$$
 g_x=(2e_x-4r_x+6)_+\ \text{ if }r_x\ge2,\qquad
 g_x=0\ \text{ otherwise},\qquad g_v^*=\sum_x g_x.
$$
As in 61, $T_v=\sum_x e_x=\sum_{e\in E(Q[P])}(c_e-1)$. Using $2e_x\le r_x+3(t_x-2)_++g_x$ gives
$$
 2T_v\le\sum_{u\in P}(h_u-1)-2m+3W_v+g_v^*.
$$
This retains the actual witness degrees in the first term. Also
$$
 2\sum_v T_v=2\sum_e c_e(c_e-1)=\sum_v V_v+10U-9H .
$$
Consequently $3\sum W_v\ge\sum(V_v+10h-h^2-g_v^*)$, using $12U\ge18H$. Multiply (9) by three, sum and use $\sum B_v=\sum h b$. We obtain that $6N$ is at most the average of
$$
 6+27h+3hb+6\ell-3\lambda_v-h(10-h)+g_v^*-V_v. \tag{10}
$$


## Bounding the error in (10)

Assume $N\ge55$. With $l$ the listed upper bound for $\ell$, put $K=13h-108+2l$. Each $u\in P$ has at most three bare neighbours, so (9) gives
$$
 W_v\le K-2(m-h).
$$
Fix a positive $g_x$ and write $r=r_x$. Triangle freedom gives $e_x\le\lfloor r^2/4\rfloor$ (sum the two degrees over each edge and use Cauchy–Schwarz), hence $r\ge7$. Also $m\ge e_x+h-r$ by minimum degree two on the link, counting edges lost on removing the other $h-r$ vertices. If there are $j$ positive contributions then $W_v\ge r-2+5(j-1)$. Hence
$$
 g_x\le \min\{2\lfloor r^2/4\rfloor-4r+6,\ K+13-5j-3r\}.
$$
For the same $x$, $V_v\ge2e_x-3r\ge g_x$. Indeed on its $r$ contacts each squared deviation is at least the signed deviation $c_{vu}-3$, and the corresponding link degrees sum to at least $2e_x$. We can therefore discard one largest contribution in $g_v^*-V_v$.

For $j=0,1$ the error is nonpositive, and $j\ge6$ is impossible by $K\le35$ and $r\ge7$. For each other $j$ take $j-1$ times the maximum of zero and the displayed minimum over $r=7,\ldots,11$. These four elementary bounds and the upper bound for (10) are given below. At $(8,3)$ use the improved estimate for $2\ell-\lambda_v$.

| $h$ | $b$ | $l$ | $K$ | $j=2$ | $j=3$ | $j=4$ | $j=5$ | (10) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0 | 17 | 30 | 6 | 8 | 6 | 0 | 316 |
| 8 | 1 | 12 | 20 | 2 | 0 | 0 | 0 | 304 |
| 8 | 2 | 11 | 18 | 0 | 0 | 0 | 0 | 320 |
| 8 | 3 | 9 | 14 | 0 | 0 | 0 | 0 | 326 |
| 9 | 0 | 8 | 25 | 4 | 4 | 0 | 0 | 292 |
| 9 | 1 | 6 | 21 | 2 | 0 | 0 | 0 | 305 |
| 9 | 2 | 4 | 17 | 0 | 0 | 0 | 0 | 318 |
| 10 | 0 | 3 | 28 | 6 | 4 | 0 | 0 | 300 |
| 10 | 1 | 2 | 26 | 5 | 4 | 0 | 0 | 323 |
| 11 | 0 | 0 | 35 | 10 | 12 | 12 | 8 | 326 |

Thus $330\le6N\le326$, impossible. [check.py](check.py) recomputes the table directly. The proof is independent of the triangle-free merge and has no new Lean claim.

[61]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md
