# Domain ceilings and whole marked components

We use the paper proofs in 104 and the marking argument in 103. All the degrees here are in the **induced working graph**, with markings recomputed. This only decreases the safe cap compared to ambient rank. Write $N$ for its order, $r$ for its budget. If it is unsignable take a single edge-minimal unsignable $Q$ with support $S$, $q=|S|$, and write $Y$ for the rest. As in 94 and 104, on $S$ let
$$
 P_v=N_Q(v),\quad h_v=|P_v|,\quad e_v=h_v-8,\quad
 E=\sum e_v,\qquad m_v=|E(Q[P_v])|.
$$
We use $q\ge19$, $e_v\ge0$, $E\ge16$ and $\sum 2m_v\ge3\sum h_v$. The last inequality follows from independence of the columns of the triangle-edge incidence matrix of $Q$. A real dependence would split touched triangles by its signs and minimality would sign the rest. The first three bounds are inherited witness inputs. Everywhere write $d,b,p$ for degree, bare and marked degrees, $\delta=r-d$, and on $S$ put $g=p-h$.

| Budget | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Unsignable domain | 25 | 36 | 48 | 59 | 71 | **86** | | |
| Unsignable, at most one vertex with $p<5$ | 25 | 36 | 48 | 59 | **65** | **79** | **94** | **109** |
| Achievable triangle-free order | 39 | 45 | 52 | 60 | 66 | 73 | 81 | 91 |

The first row through thirteen uses 94 §1 and 104, including the correction allowing five extensions at slack two. [domains.py](domains.py) independently checks the arithmetic, including 104's last exceptional orders 60 and 72. These are upper bounds on unsignable domains, not on arbitrary triangle-free graphs.

## 1. Extending the absolute ceiling to fourteen

Here are the changes to 104, Thirteen §§1–3. For fixed $v\in S$ abbreviate $P=P_v$, $h=h_v$, $s=14-h$, $m=s+1$. Count single extensions $\ell$ of $P$ outside $P+v$, including the $z$ points $Z$ missing $P$. Write $b=b_v$ and $H=\sum_{u\in P} b_u$. The no-contact set has cap $s$ and is signable by the witness degree bound. Its internal weight (one per mark and two per bare edge) is at least $2f_s(z)$ by using two signing sides, with the floors and order bounds of 104, Thirteen §1.

Use
$$
 \ell\le b+\lfloor b(2s-b+1)/2\rfloor+
 (0,3,8,17,31,46,61)_{s-b}-[b=s\ge4].
$$
The bare stars have at most $bs$ leaf incidences, including at most $b(s-b+1)$ exclusive ones. The unhit noncentres have independence at most $s-b$ by taking the centres and $P$. The first five entries follow by the small Ramsey bounds and Pascal recurrence. Each further entry costs at most 15 by deleting a closed neighbourhood. When $b=s\ge4$, equality before subtraction requires one private leaf per centre and all remaining leaves double. Two doubles at one pair together with a private leaf replace both centres. Thus every pair has exactly one double. Its two private leaves must be adjacent, or they and the double replace the centres. This would give a forbidden clique on the private leaves.

Use the original requests in 104 §2 with its group argument, also assigning a point with one bare and one marked contact to the bare endpoint. Omit the additional single incidences of Thirteen §2. Each group indexed by an isolated contact has at most nine edges. Indeed the five nonrequesters in Thirteen §2 still exist. The two extra tips there must be distinct in union, or signing the remaining graph and oppositely signing the deleted star as there splits $Q$. The original group proof through nine applies. Denote the simultaneous families by $X_u$. Define $A,\epsilon,R,T,B_1,B_2$ as in Thirteen §3, with these requests only. Thus $A$ is total unused capacity at $m$ per position, $\epsilon$ the assignment surplus, $R$ the nonnegative point slack and $T=A+\epsilon+R$. We have $H\le B_1+R$ because a single bare contact is assigned once or costs at least one slack, and multiple bare contacts cost at least their number. Also $2B_2=mh-A-B_1$.

In $Z\cup X_u$ maximal extension of $X_u$ and the exchange bound give at least $4z-2m-(2s+4)(m-|X_u|)$ contact weight between them, exactly as in Thirteen §3 (local cap $m\le7$). Distinct recipients cost at most $28z-4f_s(z)-2b$ and duplicates at most $2sB_2$. Eliminating $B_2$ gives
$$
 (s+4)T\ge X=(4h-28)z+4f_s(z)+2b+sH-(s+1)(s+2)h .
$$
Thus the first row sum, adding $H-hb$ which sums to zero by reversal on $Q$, gives
$$
 8Nq\le\sum_{v\in S}
 \left[8+2(29-h)h+4(\ell+z+hb)+(H-hb)-2X_+/(s+4)\right].
$$
With $0\le b\le s$, $b\le z\le\min(\ell,M_s^+)$ and $0\le H\le6h$, the successive maxima for $h=8,\ldots,14$ are
$3526/5,6053/9,637,4255/7,1720/3,2713/5,512$.
All are at most $2821/4-32(h-8)$. Hence $(2821-32N)q\ge128E$. At $N\ge88$ this is impossible by $q\le N$. At 87 we require $q\ge56$.

For that last order use 104 §3 (4), unpruned. Its group proof needs only independence at least $j/4$ up to $j=14$, which follows already from the thresholds $1,3,6,9$. Thus
$$
 24q+11E+\sum F_v\le\sum_{y\in Y}(d_y+b_y-20)_+ k_y ,
$$
where $k_y$ counts bare contacts to $S$ and $F_v$ is total contact weight in excess of four per outside point in the extended row. At $b_y\le10$ the net charge is at most 40. At $b=b_y=11,12,13,14$ subtract at least
$$
 (16k_y-4c_0^{\max}-2(15-b)b)_+,\quad c_0^{\max}=17,8,3,0
$$
respectively. Indeed among $S-N_{\rm bare}(y)$ the zero-bare-contact points to that bare neighbourhood have independence at most $14-b$ and there are at most $15-b$ singles per position. The two-step paths with first edge bare and second bare or in $Q$ now give the displayed discount by Thirteen (17). Each such path ends at a row containing the middle point. Its source cannot have been added to that row because the first edge is bare. Thus the discount is still valid on the extended rows, and different sources spend different point slacks. Maximizing over $k_y\le b\le d_y\le14$, $d_y-b\ne1$, gives $46,36,24,12$. So $24q+176\le46(87-q)$, whence $q\le54$, a contradiction.

## 2. Marked degrees except at one label

A minimum-marked first failure has no nonempty partial signing splitting every touched triangle, by erasing one sign. This holds in each nontrivial whole marked component. All its marks and their triangles survive there. The peeling proof of 103, Columns §2 gives $p\ge5$ at each of its vertices. Briefly, peel a one-tip edge, extending any partial signing back across its unique triangle by the missing sign if touched. No isolated column can occur and an endpoint keeps its other spoke. After peeling, every nonempty link is triangle-free without a bipartite component, since signing just those spokes by a bipartition is forbidden. Thus it has at least five points. When adding a single outside label to the component the original marks persist. This is why the following result allows one exception. The argument also applies to a union of whole nontrivial components.

Fix $13\le r\le16$. At $v\in S$ use its entire neighbourhood $V$ of size $d$ and ignore marked contacts to its bare positions. As in 104, Thirteen §4 let $F_v$ be the sum of $(w-4)_+$ for outside points other than $v$, using this pruned weight. The total deficit $(4-w)_+$ there is at most
$$
 d C_{r+1-d-j}+(2r+6)j,\qquad C_a=\min(M_a^+,2a+\max(2,r-12)),
$$
where $j$ is the largest number of points extending $V$ together. Use $C_1,C_2,C_3=2,5,8$ and the second term alone for $a\ge4$.

Here is the count to justify that change of range. Fix such an extension $J$ and let $B$ be the single extensions of $V$. Each point of $B-J$ sees $J$. At most two have a given singleton contact there, since two nonadjacent ones replace that position together. If two, their spokes are marked and the position must also see $V$ to block either. At least $2(|B|-j)-j$ incidences from $J$ go to $B-J$ or $V$. The cost of $B$ and nonextensions touching $J$ is therefore at most $4|B|+2((r+3)j-2|B|)$. Nonextensions still cost at most two each because pruned contacts are to isolated positions.

For the remaining deficits use the charges of Thirteen §4. Charge a sole bare blocker once or twice, two marked contacts closing a triangle once at each end, and three marked contacts once at a common endpoint of the edges they span. At a position any independent family of charged points can replace it in $V\cup J$, so has size at most $a=r+1-d-j$. A bare requester is isolated there and a double charge can be represented by replacing that requester with a disjoint edge. Marked requesters each see another row point adjacent to the charging position. If at most two such row points occur, choosing one gives a two-colouring by clique freedom. Otherwise there are at most $r-4$ marked requesters, discounting $v$ and those three row points. Through twelve points triangle freedom gives $z-2\alpha\le\max(2,r-12)$ for $z\le r-4$, using the thresholds $1,3,6,9$. Isolates and disjoint edges do not increase this difference. This proves the asserted deficit bound.

Use allowance $2r-10$ per neighbour. Put
$$
 R_d=(2r-4)r+16(r-d)-
 \max_{0\le j\le r-d}\{(2r-6)d+dC_{r+1-d-j}+(2r+6)j\}.
$$
The following table gives all savings in increasing order $d=8,\ldots,r$ and constants with $R_d\ge s(r-d)-u$.

| $r$ | Savings | $s$ | $u$ |
|---:|---|---:|---:|
| 13 | 30,24,18,10,2,0 | 2 | 0 |
| 14 | 36,30,24,18,8,1,0 | 1 | 0 |
| 15 | 42,36,30,24,18,6,0,0 | 0 | 0 |
| 16 | 48,42,36,30,18,2,4,−1,0 | 0 | 1 |

For clarity, a position in $P_v$ supplies at most $2r-9-\eta_w$ where $\eta_w=e_w+g_w+2\delta_w$, with another $2m_v$ lost in total on internal edges. An extra marked neighbour $w$ supplies at most $2r-2-p_w$, losing a spoke and a marked contact inside $V$. A bare neighbour supplies at most $2b_w-2$ after pruning. Thus an extra marked neighbour saves at least $s$ from the usual allowance **plus eight**, since any marked position has $p_w\ge2$. A bare neighbour saves at least two from the ordinary allowance if $p_w\ge5$ and exceeds it by at most eight otherwise. For $k_v$ exceptional bare neighbours this gives
$$
 4N+F_v\le 4+(2r-4)r+16\delta_v-R_d
  +h_v-2m_v-\sum_{w\in P_v}\eta_w+8g_v-s(g_v+b_v)+(8+s)k_v .
$$
Reverse the neighbour sum on $Q$. Use $h_v\ge8$, $2e_v+h_ve_v\ge11e_v$, $\delta_v+g_v+b_v=r-8-e_v$ and the incidence bound. With $z$ vertices of marked degree below five,
$$
 \boxed{[4N-(2r^2-4r-12)+s(r-8)-u]q+(11-s)E
       \le(8+s)\sum k_v\le (8+s)rz.}
$$
At $z\le1$ the right side is strictly below $16(11-s)$, proving the second row of the table. In particular **a minimum-marked first failure at thirteen cannot have a spanning marked component**.

There is a sharper count at thirteen. By peeling, the exceptions in that host are unmarked. For each such point of bare degree $b$ keep its exact excess $2(b-8)k$ in place of $10k$, with $k$ bare neighbours in $S$. When $b\ge10$ subtract the reverse-path term from 104, Thirteen (17) with $c_0^{\max}=17,8,3,0$ and $c_1\le(14-b)b$. At $b=10,11,12,13$ the net maxima are $32,36,28,14$ respectively. For smaller $b$ the cost is at most 18. Therefore $36z\ge(4N-264)q+9E$. Even at $N=67$ there are at least seven unmarked vertices. None of these marked-degree conclusions may be imposed automatically on a shore cutting through a component.
