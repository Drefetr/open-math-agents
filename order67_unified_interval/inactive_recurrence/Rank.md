# A rank bound for marked edges leaving the highs

In a reduced host let $S$ be **any subset** of the vertices of marked degrees 5, 6 and 7. Put $n_i=|\{v\in S:h(v)=i\}|$. Let $j_v$ count the marked neighbours of $v$ outside $S$ and $c_i=\sum_{v\in S,\ h(v)=i}j_v$. Set $c=c_5+c_6+c_7$ and $P=5n_5+4n_6+n_7$. Then

$$
32P\ \le\ 32c_5+35c_6+40c_7\ \le\ 40c.
\tag{1}
$$

The proof uses full real column rank of the global triangle versus marked-edge matrix, as obtained by the signing reduction in the project note `Order67Middle.md`, and $K_4$-freeness. This rank hypothesis is essential to the argument. The original critical union has its own rank statement, which alone does not imply the hypothesis for high vertices. Reduction can increase the number of highs. No order-24 assumption is required.

## Incidence consequences

Take $S$ to be all mixed highs. Every positive marked degree is at least five by full rank, and high vertices have $h\le7$. Thus $c$ counts precisely the marked high-to-low edges and

$$
2m_{BB}=5n_5+6n_6+7n_7-c,\qquad
c\ge \left\lceil(32P+8c_5+5c_6)/40\right\rceil.
$$

Write $m_{AA}^+$ for marked edges internal to the active set outside $R$, $m_{AI}$ and $m_{II}$ for the other internal low marked edges. Let $s_L=\sum_{A\cup I}(13-d)$, $\Delta=\sum_I(6-b)$. Counting marked incidences at lows after removing the incidences in $R$ gives

$$
c=D-E+7r+\Delta-s_L-2(m_{AA}^++m_{AI}+m_{II}).
$$

Consequently $32P+8c_5+5c_6+40s_L+80(m_{AA}^++m_{AI}+m_{II})\le40(D-E+7r+\Delta)$. The inactive allowance $7r+\Delta$ increases by $7+\delta$ per permitted inactive vertex with defect $\delta$ before degree slack and internal edges are charged. This is a bound on profiles at each $r$.

A second use of (1) takes $S$ to be **all** vertices of marked degrees 5 through 7. Use the corresponding new $P,c_i$. Its crossing edges must terminate at actives or inactive lows with $h\ge8$. In particular

$$
32P+8c_5+5c_6 \le 40\left(D-E-\sum_A(13-d)+\sum_{v\in I,\ h(v)\ge8} h(v)\right).
$$

Here one can further subtract twice the number of non-$R$ marked edges having both endpoints of marked degree at least eight inside the parentheses. Both inequalities hold simultaneously.

## Proof by projecting triangle rows

Retain the columns of all marked edges incident to $S$. They are independent. For $v\in S$ its link consists of the graph on its $h=h(v)$ marked neighbours with the ambient edges among them. This link has no triangle or isolate. It is nonbipartite, since a bipartition would give an alternating kernel vector on the spokes. Call the $j=j_v$ outside positions of the link external and the $h-j$ others internal. Write $p_i$ for the number of link edges with $i$ external endpoints.

The rows of triangles containing exactly one vertex $v$ in $S$ are the rows $e_x+e_{x'}$ on the crossing columns $vx,vx'$ for each external link edge $xx'$. Their rank is $j-\lambda$, where $\lambda$ is the number of bipartite components of the external link including isolates. Indeed the kernel alternates on a bipartite component and vanishes on any component with an odd cycle. The crossing columns for different $v$ are disjoint. Triangles with exactly two or three vertices in $S$ contribute at most one rank each. They occur twice in the sum of $p_1$ or three times in the sum of $p_0$, respectively. There are $\sum_{v\in S}(j+(h-j)/2)$ retained columns. Multiplying the rank comparison by six gives

$$
\sum_{v\in S}\phi_v\ge0,\qquad
\phi=2p_0+3p_1-3(h-j)-6\lambda.
\tag{2}
$$

We can count part of the rank of the two-vertex rows more precisely. Choose any set $F$ of internal marked edges in $S$. At each $vy\in F$, take the rows of triangles $vyx$ with $x$ external. If any exist, keep one as a reference and subtract it from each of the others. Each difference involves only crossing columns, since the column of $vy$ cancels. In the block at $v$ the differences enforce equality of coordinates $x$ and $x'$ for all the external neighbours of the position $y$ in the link. The projection at $y$ enforces the analogous equality. The choice of reference has no effect on these spans.

Let $z_F(v)$ be the sum over such $y$ of the number of external neighbours of $y$ minus one, truncated below at zero for each $y$. The total number of difference rows is $\sum z_F/2$. Define $\mu_F(v)$ as the dimension of the solution space on the $j$ external coordinates satisfying both the original opposite-sign constraints at external link edges and the new equalities. The rank of all differences together with the one-vertex rows is **at most** $\sum(j-\mu_F)$, by projecting onto the separate crossing blocks. Thus the previous rank estimate loses $\sum z_F/2$ unit row allowances and gains at most $\sum(\lambda-\mu_F)$ rank in the crossing blocks. It follows that

$$
\sum_{v\in S}(\phi_v+C_F(v))\ge0,\qquad C_F=-3z_F+6(\lambda-\mu_F).
\tag{3}
$$

Use $C$ for all internal marked edges and $C_0$ for those with no common neighbour in $S$. At a link position $y$ the second choice means it has no internal link neighbour. The same edge therefore qualifies at both ends. In both choices external neighbours must still be counted in the full link.

## Exact coefficients and local replay

The following local functions all have nonnegative sums by (2) and (3). After dividing by their respective multipliers on $\phi$, the coefficients on $C$ and $C_0$ are nonnegative and sum to at most one.

$$
\Omega=7\phi+3C,\qquad
\Omega_* = 8\phi+\tfrac{11}{3}C,\qquad
\Omega'=4\Omega_*+4C_0.
$$

The table gives the separate maxima, in order of increasing $j=0,\ldots,h$. It allows all triangle-free nonbipartite links without isolates.

| $h$ | Expression | Maxima by $j$ |
|---|---|---|
| 5 | $\phi$ | −5, −6, −5, −4, −3, 0 |
| 6 | $\phi$ | −4, −4, −3, −1, 0, 3, 0 |
| 7 | $\phi$ | −1, −1, 1, 3, 5, 8, 6, 0 |
| 5 | $\Omega$ | −35, −42, −35, −24, −12, 0 |
| 6 | $\Omega$ | −28, −28, −21, −10, 2, 12, 0 |
| 7 | $\Omega$ | −7, −7, 7, 18, 28, 38, 24, 0 |
| 5 | $\Omega_*$ | −40, −48, −40, −26, −13, 0 |
| 6 | $\Omega_*$ | −32, −32, −24, −10, 3, 13, 0 |
| 7 | $\Omega_*$ | −8, −8, 8, 22, 32, 42, 26, 0 |
| 5 | $\Omega'$ | −160, −192, −160, −80, −40, 0 |
| 6 | $\Omega'$ | −128, −128, −96, −28, 12, 40, 0 |
| 7 | $\Omega'$ | −32, −32, 32, 88, 128, 168, 80, 0 |

Let $a_h$ take values $(5,4,1)$ for the three degrees. The $\Omega$ and $\Omega_*$ rows give $7P\le7c_5+8c_6+9c_7$ and $8P\le8c_5+9c_6+10c_7$. In the last three rows $\Omega'\le-32a_h+q_h j$ with $q_h=(32,35,40)$, proving (1). The exact entries retain extra losses where the affine bounds are loose.

For a local upper bound $\phi+tC+uC_0\le-a_h+L_h j$ with $t,u\ge0$ and $t+u\le1$, these last slopes minimise $L_7$ and then $L_6$ while attaining the smallest $L_5$. Indeed at $h=7$ the attained tuples $(j,\phi,C,C_0)$ include $(4,4,0,0)$, $(3,0,6,0)$ and $(5,8,-6,0)$. The first forces $L_7\ge5/4$. Equality forces $t=11/24$ by the other two. Then at $h=6$ the tuple $(4,-1,3,0)$ forces $L_6\ge35/32$. If $u=0$ the tuple $(5,3,-3,-3)$ forces $L_6\ge9/8$. At $h=5$ the tuple $(5,0,0,0)$ forces $L_5\ge1$. These claims concern the finite local relaxation only. The extremal links need not occur together.

Run `python3 -B rank_audit.py`. It visits all labelled graphs by edge insertion, rejecting triangles and selecting nondecreasing final degree order. Every graph has such a labelling and every selection of external positions is visited. Isolates and bipartite graphs are discarded, testing all bipartitions directly. There are 12, 24 and 920 retained labelled links and 384, 1,536 and 117,760 assignments, respectively. Counts include repeated isomorphism types. The checker computes ranks by fraction-free integer elimination and verifies the tables, inequalities and extremal tuples.

## Charging inactive lows of marked degrees eight and nine

The rank arguments (2) and (3) do not require small degrees in $S$. We now use $\Omega_*$ on the mixed highs and on every inactive low of marked degree at most nine, all in a **single** set $S$. Write $P_B$ for $5n_5+4n_6+n_7$ on the mixed highs alone and $c'_i$ for the sum of their crossing degrees at marked degree $i$ in this new cut. Let $s_A=\sum_A(13-d)$. Let $M$ count marked edges outside $R$ internal to the complement of $S$. Then

$$
8P_B+2c'_5+c'_6+20M \le 10(D-E-s_A)+\sum_I g(h).
\tag{4}
$$

| $h$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $g(h)$ | −40 | −32 | −8 | 24 | 72 | 100 | 110 | 120 | 130 |

Indeed the total crossing count is $D-E-s_A+\sum_{I,\ h\ge10}h-2M$. Pure vertices contribute no marked edges. All inactive lows have $h\ge5$ in a reduced host by minimum total degree six and the rank argument. The $\Omega_*$ table already gives (4) once $\Omega_*-10j\le g(h)$ is shown at $h=8,9$.

### A direct link estimate

Let $t=p_0+p_1+p_2$. A triangle-free nonbipartite link has maximum degree at most $h-3$ since the neighbours of a vertex are independent and a vertex of degree at least $h-2$ would have an independent complementary side. Also $t\le T=\lfloor(h-1)^2/4\rfloor+1$. Indeed a shortest odd cycle of length $s\ge5$ has no chord, each other vertex has at most two neighbours on it by minimality, and the remaining vertices span at most $\lfloor(h-s)^2/4\rfloor$ edges by Mantel. The resulting bound $s+2(h-s)+\lfloor(h-s)^2/4\rfloor$ is largest at five.

Put $m=h-j$, and take $z,\mu$ from the all-edge difference operation. Thus $x=m+z-p_1$ counts internal positions with no external neighbour. Set $u=\lambda-\mu$, the increase of projected rank, so $u\le z$. The external link has at least $j-\lambda$ edges by its row rank. Expansion gives

$$
\begin{aligned}
16(T-h)-(\Omega_*-10j)
={}&16(T-t)+8x+3(z-u)+16(p_2-j+\lambda)\\
 &+10j+13\lambda+19\mu .
\end{aligned}
$$

All terms are nonnegative. This expression is at least 56 in both orders.

* At $j=0$ use $x=h$. At $j=1$ use $x\ge2$ by maximum degree and $\lambda=\mu=1$.
* At $j=2$ with adjacent external positions, each internal position sees at most one of them and $\lambda=\mu=1$. If every internal position sees one, the two neighbourhoods of the external positions are disjoint independent sets covering the link. Thus $x\ge1$. With two nonadjacent positions $\lambda=2,\ \mu\ge1$, since constant values satisfy all equalities.
* At $j=3$ use $\lambda\ge2$, unless the external link is a path on three vertices. For that path $\lambda=\mu=1$ because a common internal neighbour can only equate the two end positions, already forced equal.
* At $j=4$ the external link is bipartite, so $\lambda\ge1$. A value below 56 requires $\lambda=1,\ \mu=0,\ z=1,\ t=T,\ p_2=3,\ x=0$. Then $p_1=m+1$ and $p_0=T-m-4$, which is 5 or 8, exceeding the Mantel cap 4 or 6.
* At $j=5$ a value below 56 requires $\lambda=\mu=0,\ z\le1,\ t=T,\ p_2=5,\ x=0$. Then $p_0\ge T-m-6$, which is at least 4 or 7, exceeding the cap 2 or 4.
* For $j\ge6$ the term $10j$ suffices.

Since $16(T-h)-56$ is 24 or 72, this proves (4). The last part of `rank_audit.py` independently maximises the expression $\Omega_*-10j$ over integer counts and ranks using the same elementary restrictions.

### Exact defect recurrence for this relaxation

At an inactive low of defect $\delta=6-b$ the inequality $h\le7+\delta$ gives the following charge limits.

| $\delta$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $f(\delta)$ | 24 | 72 | 100 | 110 | 120 | 130 |

At fixed $r$ and $\Delta=\sum_I\delta$ replace $\sum_I g(h)$ in (4) by the maximum $F(r,\Delta)$ of the sum of these local limits. We have $F(0,0)=0$, infeasible arguments have value $-\infty$, and

$$
\begin{aligned}
 F(r+1,\Delta)&=\max_{1\le d\le6}\{F(r,\Delta-d)+f(d)\},\\
 F(r,\Delta)&=\min\{48\Delta-24r,\ 28\Delta+16r,\ 10\Delta+70r\}
 \qquad(r\le\Delta\le6r).
\end{aligned}
$$

Each affine expression majorises the single-vertex charges. Their successive slopes are 48, 28 and 10. For $r>0$ choosing defects equal to the floor and ceiling of $\Delta/r$ in the required numbers attains the minimum in the charge relaxation. This is an incidence projection and makes no claim that a vertex can be deleted from a host while preserving an obstruction.

## Adaptive cut and stronger recurrence

The deficit of a second inactive vertex can be charged more cheaply if the cut is allowed to change. The following version retains the extra crossing terms but spends some of the term for edges in the complement. Start with all mixed highs and all inactive lows of marked degree at most eight in S. Move in an inactive low of marked degree nine with at most two remaining marked neighbours outside S, or one of degree ten with none. Continue until neither move is available. The process terminates, and moving more vertices cannot increase any earlier crossing degree.

For an added nine, the maximum of $\Omega_*-10j$ at $j\le2$ is at most 68. In the preceding identity it suffices to save 60. The cases $j=0,2$ already save this much. At $j=1$ use $x\ge3$ or $t<T$. Indeed if the external position has degree six, the two remaining nonneighbours are adjacent (otherwise the link is bipartite) and have disjoint neighbourhoods among the six. Thus $t\le13<17$. An added ten contributes at most $16\cdot21-24\cdot10=96$ by $j=0$. Each remaining nine or ten is incident with at least three or one noncore edges in the complement. Spend ten units of $20M$ at each such end. Their charges are at most 60 and 90. All noncore marked edges within A still receive their full deduction.

Let $m$ count marked edges from A to its exterior, so $D-E-s_A=m+2m_{AA}^+$. With $c'_i$ now evaluated on the adaptive cut, we have

$$
8P_B+2c'_5+c'_6\le 10m+F_*(r,\Delta),\qquad
F_* =\min(44\Delta-20r,\ 28\Delta+12r,\ 14\Delta+54r,\ 10\Delta+70r).
$$

This is the exact max-plus recurrence above with local charges $(24,68,96,110,120,130)$. The adjacent-value construction still works. The charge statement alone does not imply the existence of any extremal link population. In particular each departure from the optimal adjacent values costs the difference from an active affine bound. If $\Delta\le2r$, an inactive low with defect at least three costs at least 16 beyond the displayed bound. At $\Delta=r$, every inactive low of marked degree at most seven costs at least 32. These losses can be charged simultaneously in this first range, using the line $44\delta-20$ and the actual degree.

A separate C++ replay in [links.cpp](links.cpp) enumerates links up to order ten starting at a chordless shortest odd cycle. It orders the remaining positions by their independent masks on the cycle and tries all triangle-free fillings of their remaining edges. It may include cycles longer than the shortest one, which does not invalidate a maximum. For each partition, equality and opposite-sign relations are propagated by connected components. A component with a sign contradiction has dimension zero. The early exit for a fixed crossing count uses the nonnegative terms in the identity above with $T=t$ (the program stores twice the edge count). The resulting maxima at a nine for $j=0,1,2$ are 56, 54 and 68. At a ten the unrestricted maximum is 120, explaining why a fixed cut containing every ten would lose the improvement.
