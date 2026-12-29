# Incidence slack on the original host

## 1. A transfer valid at arbitrary cap

Let $A$ be a nonempty union of triangle components and $U$ its vertex support of size $q$. Use $h_v=d_A(v)$, total host degree $d_v$, bare count $b_v$ and marked count $p_v$. Use the notation of [83 §§2–3](https://github.com/Drefetr/open-math-agents/blob/c30c53012ec90dea256fc8fc9713293cc11dc0eb/RamseyRelative/Parallel/83-deficit/README.md) with row $P_v=N_A(v)$ and order $n$ of the **whole** host. For cap $C$,
$$
\begin{aligned}
 8nq+4(P-D)+2\sum_U[R_v+h_v(C-d_v)]
 \le\sum_U\big[8+2(1+2C-h_v)h_v+4(\ell_v+z_v)
                 +h_v(4b_v+\pi(p_v))\big]. \tag{1}
\end{aligned}
$$
Here $P$ without subscript denotes positive multiplicity excess, and (1) assumes no weak edges in $A$. It does not impose a lower bound on $h_v$ or on witness excess for this choice of columns.

For precision, the row rules from 83 use outside points $x\notin P_v+v$ with $a_x,t_x$ bare and marked contacts to the row. Write $L$ for points individually safe with the row and $L_0$ for those with no contact, of sizes $\ell_v,z_v$. Assign a sole contact one unit. With only marked contacts, assign two adjacent contacts one unit each, a three-contact path one unit at the middle, and a single edge among three contacts half a unit per end. Let $j_x$ be the total requested. The slack $R_v$ sums
$$
 3a_x+t_x+j_x+2[x\in L]+2[x\in L_0]-4\ \ge0.
$$
This is the point inequality of 83. A nonextension with no bare contact needs an edge among the contacts. The rules give the missing units when there are fewer than four contacts.

At each $u\in P_v$, group half requests by isolated contact and replace them in each group by an independent selection of maximum size. Together with the full requests at $u$ this is safe with $P_v-u$. The new points all lie in $N(u)$, and only at an isolated contact could two of them form a triangle with an old point, by $K_4$ exclusion. The groups prevent that triangle. Thus the units at $u$ are at most $C-h_v+1+\pi(p_u)/2$ before rounding, with $\pi=0,1,2,p$ on $p\le8$, $9\ldots11$, $12\ldots13$, $p>13$ respectively. Indeed the other ends of requested edges colour the requesters properly by $K_4$ exclusion. Two colours suffice without loss. Otherwise at least four marked neighbours of $u$ are nonrequesters ($v$ and at least three colours), and 83's independence bounds through nine vertices apply to the disjoint union of group graphs.

Closure gives $m_v=e(G[P_v])=e(A[P_v])$ and $\sum_U m_v=\sum_{e\in A}m_e$. The exact contact counts are $\sum_x a_x=\sum_{u\in P_v} b_u$ and $\sum_x t_x=\sum_{u\in P_v}(d_u-1-b_u)-2m_v$. Summing the point inequalities twice and using the unit bound leaves the term $4\sum_U m_v$ on the left. Each neighbour term at $u$ occurs $h_u$ times. Subtract $6\sum_U h_v$ on both sides to obtain (1). A vertex shared by two components has the same total degree and ambient markings in both calculations.

If using a different edge set $Q$ of marked spokes, use $P_v=N_Q(v)$ instead. The identical argument replaces $P-D$ in (1) by
$$
 \sum_v e(Q[P_v])-3|E(Q)|+
 \sum_v\big(e(G[P_v])-e(Q[P_v])\big).
$$
This is exact. One cannot insert all surplus from $A$ here. A second option, used next, is to enlarge the rows themselves, paying explicitly for every additional neighbour term.

## 2. Rank twelve with every vertex marked

**Theorem.** If $G$ is a minimum-marked host at fixed order and cap $12$ and every vertex has a marked incident edge, then $|G|\le58$. Weak edges are allowed. In particular there is no such first failure at cap twelve.

The empty graph is immediate. Otherwise there is at least one triangle. Minimum marks rules out every nonzero splitting partial signing as in 37. Thus $G$ is unsignable. Write $n=|G|$, $p_v,b_v$ for marked and bare degrees, $d_v=p_v+b_v\le12$. We first show that $p_v\ge5$ and bound the number $l$ of points with $p_v=5$.

### The hubs of marked degree five

By 37 §4 peel weak edges, retaining all vertices of positive marked degree and obtaining a graph $K$ of minimum edge multiplicity two with no nonzero splitting partial signing. Briefly, each weak edge peeled is a pivot for its unique triangle row. A partial signing of what remains extends across each pivot in reverse by splitting the row if touched. An isolated column therefore cannot arise. Each endpoint of the removed edge keeps the other edge to the third vertex. Every nonempty link in $K$ is triangle-free with no bipartite component, since signing the corresponding spokes by a bipartition would split every touched triangle. Hence every degree in $K$ is at least five.

For every vertex with $p_v=5$, all five spokes survived and its link in $K$ is a pentagon. Call these vertices hubs. No two are adjacent in $K$. Otherwise their combined nine spoke columns meet only eight rows, five plus five minus two, violating the incidence rank bound in 37 §1 applied to $K$. Erase the spokes of all hubs from $K$. The remaining columns still admit no splitting partial signing. Indeed the removed columns against their incident rows form disjoint square pentagon blocks, each invertible by the odd alternating equations. Extend any partial signing of remaining columns, represented by $0,\pm1$, to balance the removed rows to zero, then take signs. Every nonhub has a nonhub neighbour in $K$ since its link is nonbipartite and hubs are independent. In the remaining graph each such vertex therefore still has degree at least five by the link argument. No minimality or order has been transferred to either smaller graph.

Take an edge-minimal unsignable $Q$ in the original $G$, with support $U$ of size $q$ and degrees $h_v$. Use 83 §1 and the intrinsic input of 94 §1,
$$
 8\le h_v\le p_v,\qquad \sum_U(h_v-8)\ge16,\qquad
 \sum_{v\in U}e(Q[N_Q(v)])\ge\tfrac32\sum_U h_v.
$$
No hub is in $U$. At each $v\in U$ at most $p_v-h_v$ of its marked neighbours are hubs. Each of the $n-q-l$ other nonhubs has at most seven hub neighbours by the five nonhub neighbours just proved and the fact that every marked edge to a hub survived in $K$. Summing the five contacts per hub gives
$$
 12l\le 7(n-q)+F,\qquad F=\sum_{v\in U}(p_v-h_v).
$$
Also, for $T_v$ the bare neighbours of $v$, put
$$
 \delta=\sum_{v\in U}\sum_{t\in T_v}(7-b_t)\ge0,\qquad
 \delta\ge\sum_{v\in U}b_v-7l.
$$
Indeed $b_t\le7$, and it can exceed six only at hubs, accounting for at most $7l$ incidences.

### Using all marked neighbours on the witness support

For $v\in U$ use $P=N_{\rm marked}(v)$ in 83 §§2–3, so $|P|=p=p_v$, $T=T_v$, $b=b_v$, $s=12-p$. The proofs of the extension table, simultaneous returns and point charges require only the ambient marked spokes. In the contact count use the exact number $m_v=e(G[P])$, giving
$$
 \sum_x t_x=\sum_{u\in P}(d_u-1-b_u)-2m_v,\qquad
 m_v\ge e(Q[N_Q(v)])+(p-h_v)/2.
$$
For the inequality each additional marked spoke has at least one triangle, so the extra vertices of the full link have degree at least one. This is the only multiplicity bound used here.

The following refinement of the loss $\pi(p_u)$ in 83 §3 applies to the sum over all rows $v$. At $p_u=9$ a positive loss requires five requesters. Indeed two colours give no loss, and otherwise there are the additional marked neighbours $v$ and at least three colours. On at most four vertices a triangle-free graph has independence at least half the order. At five a loss requires a pentagon in the disjoint union of group graphs, hence one group inducing a pentagon. Thus the entire marked link of $u$ consists of $v$, three colours and these five points. The colours are neighbours of $v$ and independent. Each requester sees precisely its own colour among the three by rule 4, and misses $v$ since it lies outside $P$ and already sees $u$. The three colour counts around the pentagon are $2,2,1$ by independence. Thus the unique degree-two vertex in this link is a colour adjacent to $v$. For fixed $u$ this allows loss in **at most two rows**, the two neighbours of that unique point.

Write $J=J(s,b)$ for the upper bound on $\ell+z$ in 83 §2, and use
$$
 A=\binom{s-b+3}{3}-1,\quad
 W(x)=\max(0,x-b-A,2(x-b-A)-b(s-b+1)).
$$
At least $W(\ell)$ bare edges go from $T$ to $L\setminus T$. Indeed at most $A$ of those extensions avoid all bare contacts to $T$ by the independent-set argument of 83 §2. At most $s-b+1$ are exclusive to one given centre in $T$ since its bare leaves are independent and can take $P$ and the other centres.

Let $R_v$ be the point slack in 83 (3), and $B_v=\sum_{u\in P}b_u$. For points outside $P+v$ having one bare contact $u$ to $P$ and independent marked contacts there, group them by $u$. Those in one group with no bare contact to $T$ can all take $(P-u)\cup T$. The group is independent, $T$ is independent and anticomplete to $P$, and no group member makes a triangle with two retained points. Thus at most $p(s+1-b)$ such points occur over all groups. The rest spend distinct bare edges at $T$, disjoint from the preceding $W(\ell)$ charges. All other points with $a_x>0$ contribute at least $a_x$ to $R_v$, since $a_x\ge2$ or $a_x=1$ with at least two marks. Hence
$$
 R_v\ge B_v-p(s+1-b)-\sum_{t\in T}(b_t-1)+W(\ell).
$$
At $p=h_v=8$, $b=0$ improve this by eight. All of $P=N_Q(v)$ have at least eight marked neighbours, so $B_v\le32$, while $p(s+1-b)=40$ and $W(\ell)=0$ by the bound $A$ on all extensions. Use $R_v\ge0$ here.

### Two sums on the same support

Put $h=h_v$, $I=[p=h=8,\ b=0]$ and $g_u=2b_u+\pi(p_u)-2(12-d_u)$. Then 83 (4) with exact contact capacity and our bound on $R_v$ gives
$$
 8n+4m_v\le 8+2(28-p)p+4(\ell+z)
   +\sum_{u\in P}g_u+2\left[p(s+1-b)+\sum_{t\in T}(b_t-1)-W(\ell)\right]-16I.
$$
In the sum of these inequalities, the $Q$-neighbour terms charge each $g_v$ exactly $h_v$ times, with the saving $h_v-2$ when $p_v=9$ by the preceding loss refinement. Each other occurrence is bounded by $14$ since $5\le p_u\le12$ and $b_u\le12-p_u$. The term $4(\ell+z)-2W(\ell)$ is at most $4J-2W(\lceil J/2\rceil)$. Indeed $\ell\ge\lceil(\ell+z)/2\rceil$ and each unit increase in the argument of $W$ raises it by at most two.

Write
$$
\begin{aligned}
 H(p,h,b)={}&8+2(28-p)p-6h-2(p-h)+4J+hg_v+14(p-h)\\
   &+2\left[p(s+1-b)+6b-W(\lceil J/2\rceil)\right]-(h-2)[p=9]-16I.
\end{aligned}
$$
Summing the preceding rows on $U$ and using the incidence inequality on **$Q$ alone** yields
$$
 8nq+2\delta\le\sum_U H(p,h,b).
$$
Put $H'=H-2b+7(p-h)/6$. Here are the maxima over $h\le p\le12$ and $0\le b\le12-p$, by direct substitution of the fifteen $(p,b)$ pairs and allowing each $8\le h\le p$.

| $h$ | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|
| $H$ |484|456|434|397|368|
| $H'$ |476|450|430|395|368|

If $n\ge59$, the first line gives $8nq\le484q-25\cdot16$. Since $q\le n$, this forces $n=59$ and $q\ge34$. The second line gives $H'\le476-23(h-8)$. Use both bounds on $\delta,l$ to obtain
$$
 472q\le476q-23\cdot16+\frac{49}{6}(59-q),
$$
or $25q\le683$, contradicting $q\ge34$. This proves the theorem.
