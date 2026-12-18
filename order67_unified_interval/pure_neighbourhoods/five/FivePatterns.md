# Five roots and the common nonneighbourhood

Use the hypotheses and inputs of [Families](../Families.md), including minimum critical order 24 and the low anchor bounds. Let five independent pure roots $x_i$ have degrees $q_i$ from ten through thirteen with $Q=\sum q_i\ge55$. Let $U$ be the union of their neighbourhoods $N_i$. Outside the five roots put vertices in classes $C_J$ by the set $J$ of roots they see. Write $m=|C_\varnothing|$, $t_v=|J|$ for $v\in C_J$, $g=|U\cap H|$, $l=|U\cap L|$ and $\ell=|C_\varnothing\cap L|$, with high and low sets denoted by $H,L$ in intersections. In numerical formulas $H$ is the high count. Write $s_i=|N_i\cap H|$, $r_i=q_i-s_i$.

**Conclusion.** Always $m\le33$. In each of the following cases $m\le32$.

* $H\le36$.
* At least one thirteen.
* At least one twelve and $H\le41$.
* $Q\ge58$.

At $m=33$, five elevens require $\ell\ge45-H$ and at least three lows. Any twelve requires exactly three lows. They form a triangle. For each twelve the three edges of this triangle must have three distinct additional witnesses in that root's neighbourhood. Indeed each pair otherwise extends the neighbourhood, and a common witness for two pairs gives a four-clique.

## Membership families

For any nonempty support $K$ and pairwise intersecting family $\mathcal F$ of nonempty subsets of $K$, the union of the corresponding classes is independent. Each pair shares a pure root so any edge between them would destroy bareness. Add the roots outside $K$. More generally take any independent set $D\subseteq C_\varnothing$ with no bare contacts into the selected classes. The enlarged set is safe because edges between the two independent sides are all marked. Thus
$$
 \sum_{J\in\mathcal F}|C_J|+|D|\le8+|K|.
$$
It suffices for the unweighted bound to take the maximal families on every support. Each contains $K$ and exactly one side of every complementary pair of proper nonempty subsets of $K$. Indeed exclusion of one side requires a disjoint member, contained in the opposite side. The latter can be added by intersection with that member. Conversely these choices, when intersecting, are maximal. The counts per support in increasing order of size are $1,2,4,12,81$, giving 206 families. For the extra $D$ bound, maximality should instead be taken among available patterns if $D$ prevents extending the family. At $m=33$ all low vertices of $C_\varnothing$ are eligible for $D$ as far as bare contacts go.

## Residual comparison

Every ambient-safe set of $C_\varnothing$ has size at most eight. On any $n\ge33$ of these vertices use the [residual comparison](../../../ResidualComparison.lean) and [degree-eight colouring](../../../ResidualCoreExclusionCertified.lean). This uses the external input $R(3,8)\le28$, called RamseyEightOn 28 in [ResidualRamseyInputs](../../../ResidualRamseyInputs.lean). See the repository's [residual core discussion](../../../Erdos%20151%20Research%20Results.md#residual-core-exclusion) for the SAT+CAS reference and Lean boundary. Here ambient degree can be thirteen, so we use the comparison estimates directly.

The induced maximum degree is at most eight because every neighbourhood is ambient-safe. Retain the internally present edges marked in the **host**, even if witnesses are absent. Colour these edges red and blue with no monochromatic triangle by the degree-eight theorem. Add the inherited bare edges to each colour. Both comparisons are triangle-free and their independent sets are ambient-safe, so both have minimum degree at least $n-28$ by Ramsey enlargement at a vertex. The sum of the two degrees at a vertex is twice its induced degree minus its internal marked degree, giving maximum internal marked degree at most $16-2(n-28)\le6$.

For any chosen vertex colour its marked spokes blue and the marked edges between their ends red. The link is triangle-free by four-clique exclusion. Add each remaining vertex in turn. Its already coloured neighbours in the marked graph have triangle-free link of order at most six. On a bipartite link use different spoke colours for the two sides. Otherwise there is an induced pentagon and at most one extra vertex. The latter has at most two mutually nonadjacent neighbours on the pentagon. Properly alternate spoke colours on a path obtained by breaking one cycle edge, choosing that edge away from the two-edge path between those two neighbours if necessary. The two neighbours then have equal colours, permitting the extra vertex the opposite colour. Flip the entire assignment if needed to give the ends of the broken edge a spoke colour opposite to that edge. This extends the good colouring. The red comparison at the chosen vertex now proves
$$
 b_{\mathrm{internal}}(v)\ge n-28.
$$

If $m\ge34$, take 34 such vertices. All are high, leaving at most four high anchors outside them and the five roots. Yet some $q_i\ge11$, giving $s_i\ge2q_i-17\ge5$ by Families. At $m=33$ every low in the residual has all five bare neighbours there. Thus these lows consume $\ell$ zero-contact slots at **each** root. We have $g=H-38+\ell$ and $l=29-g$. A thirteen would require $\ell=0$ and $g\ge9$, impossible. A twelve forces $\ell\le3$, hence $H\ge42$. Otherwise all five degrees must be eleven and $\ell\le8$.

## Simultaneous counts

These inequalities also work for other residual sizes if zero counts and low deficits are adjusted. Here specialise to $m=33$. Let $B$ bound the number of bare low-low edges in $U$. By Families, twice the number in the whole graph is at most $C_a-E+10(67-H-a)$, for active order $a$, excess $E$ and the listed ambient caps $C_a$. The replay maximises over $24\le a\le67-H$, using $E\ge20$ at 24 and $E\ge14$ elsewhere. If $\ell=8$, subtract four edges after halving. Indeed a zero set at an eleven has independence at most two, so each of the eight has at least four neighbours among them. At most three of these edges per vertex can be marked by the internal bare floor and maximum degree eight.

Write $F_i=61,73,82$ and $Z_i=17,8,3$ respectively for degrees ten through twelve. By [Pairs](../Pairs.md), $F_i$ is a lower bound on the sum of bare contacts clipped at two per outsider, and $Z_i$ an upper bound on zero-contact outsiders. Other roots supply at most eight clipped contacts per root. For the remaining outsiders an anchor $v$ can contribute at most $b_v-t_v$ per root it touches. The total low shortfall from five is at least $E$ and all of it lies in $U$ since residual lows have bare degree five. Therefore
$$
\begin{aligned}
 F_j &\le 8+12s_j+4r_j-\sum_{i\ne j}(s_i+s_j-g)_+,\\
 \sum_i F_i &\le40+\sum_{v\in U\cap H}t_v(13-t_v)
              +\sum_{v\in U\cap L}t_v(5-t_v)-E.
\end{aligned}
$$
In the first line each shared high position spends another bare incidence on the corresponding other root.

Fix $j$ and any subset $A$ of other indices having $s_i\ge g-1$. Among low outsiders in $U$ at least $l-r_j-\sum_{i\notin A\cup\{j\}}r_i$ touch a root in $A$. Each such vertex can see at most one high anchor of $j$, since it misses every anchor of the root it touches. At most $B$ vertices have a bare contact to a low anchor of $j$, since each crossing low-low edge serves only one outsider. The rest are zeros or private users of high positions. Those positions lie in the union, over $i\in A$, of high anchors of $j$ missed by $i$. Hence
$$
 l-r_j-\sum_{i\notin A\cup\{j\}}r_i
 \le B+Z_j-\ell+(14-q_j)\min\left(s_j,\sum_{i\in A}(g-s_i)\right).
$$

For each pair of roots the required matching of [Pairs](../Pairs.md) has size at least $q_i+q_j-13-|N_i\cap N_j|$. At most $|H\cap(N_i\mathbin{\triangle}N_j)|$ edges can use high endpoints. Thus $q_i+q_j-13$ is at most the high union size plus the low intersection size plus the number of low-low bare crossings. Summing yields
$$
 4Q-130\le\sum_{v\in U\cap H}\left(10-\binom{5-t_v}{2}\right)
       +\sum_{v\in U\cap L}\binom{t_v}{2}
       +\sum_{uv\in E_{\mathrm{bare}}(U\cap L)}t_ut_v .
$$
The supports on an edge are disjoint, so it crosses exactly $t_ut_v$ pairs. The replay takes the largest $B$ products among distinct pairs with $t_u+t_v\le5$, or all if fewer.

## Replay

Run `python3 -B FivePatterns.py`. It sorts the $q_i$, then the $s_i$ within ties, using $2q_i-17\le s_i\le\min(q_i,g)$. For given sums of high and low multiplicities it balances the high multiplicities, which maximises both concave high sums. It enumerates every positive low multiplicity partition with parts at most five. The remaining counts are outer bounds only. Each tuple counted consists of the degree list, residual low count and list of high anchor counts. No surviving pattern is asserted realisable.

## Choosing among maximum-weight fives

**There is a maximum-weight five with at most 32 common nonneighbours.** Use the [six-root theorem](Six.md) and the [population bounds](../../active_contacts/Intersection.md). If the maximum is 55, all six supplied by that theorem have degree eleven, since omitting a lightest root gives at least five sixths of the total. Choose five of those six minimising m. If the maximum exceeds 55, choose any maximiser minimising m.

Suppose m=33. For any residual z of the same degree as a lightest root i that can replace i under the choice just made, put Cᵢ equal to the singleton class of vertices seeing only i among the five. The new residual has order

    33 + |Cᵢ| − d_{Cᵢ}(z) − d_{C_empty}(z).

The old root enters and z leaves. Minimality and the upper bound force equality with 33. Thus at least five members of Cᵢ enter since the internal bare degree of z is at least five. At maximum 55 the omitted sixth root can replace each of the five, so there are at least 25 singleton vertices. The 29 anchors could then carry at most 25+4·5=45 incidences.

At a larger maximum the preceding tests force a twelve, Q≤57, H equal to 42 or 43, and exactly three residual lows. There are g=H−35 high anchors. If any residual vertex has bare degree at least eleven, it is pure and can replace a lightest root. By maximality it must tie that root at eleven, since the minimum is at most eleven. A retained twelve sees at least seven high anchors, so at most g−7≤1 of the singleton vertices entering can be high. The new residual has at least four lows, contradicting the bound for a twelve. Therefore residual highs have bare degree at most ten. Now

    X ≤ (57−45) + 30 + 4(H−35),

giving 70 or 74, below the respective floors 73 and 76. This proves the assertion. Thus one can require at least 30 distinct anchors, and excess incidence multiplicity at most Q−30.
