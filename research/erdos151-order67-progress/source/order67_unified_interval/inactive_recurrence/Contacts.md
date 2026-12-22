# Paying for paths from active vertices

Write $p(y),j(y)$ for bare and marked neighbours in A, including R in j. Use $S_2=\sum_A(k-8)(k-9)$ and $\rho=T_R-|E(R)|\ge0$. Other symbols are defined in [README](README.md). We obtain, even on the weaker order hypothesis,

$$
11E+S_2+6\rho+18i+6m+u+8b_{AI}+2m_{AI}
\le 6a+CH+v b_{AB}+\tfrac w2 m_{AB}.
\tag{1}
$$

The simultaneous choices $(v,w,C)$ are $(0,6,18),(5,6,3),(8,8,0)$ in the original host, and $(0,0,18),(5,-1,3),(8,0,0)$ in a reduced host. These use an adaptation of the [active contact clipping argument](../active_contacts/Interface.md) to a bare neighbourhood, which need not be a full neighbourhood. The second choice gives

$$
16E+S_2+6\rho+28i+8m+6u+10b_{AA}+13b_{AI}+5m_{AI}
\le28a+201-3r.
\tag{2}
$$

In a reduced host replace $8m+5m_{AI}$ by $(23m+3m_{AI})/2$. At fixed a, increasing r by one reduces the right side by three, with additional losses from realised AI contacts. The identity $D=E+2i+m+u$ accounts for ten of the 28 units at i. The other two choices imply $11E+S_2\le6a+18H$ and $19E+S_2\le46a$ by dropping nonnegative costs.

## Root and middle counts

Use the repository theorem `strongContactFloor_le_lambdaSum` in [Order67G11CoreCharge.lean](../../Order67G11CoreCharge.lean). For root $v\in A$ and each vertex x outside its closed neighbourhood count
$\min(4,2B+U)$, where B counts bare edges from x into $N(v)$ and U counts nonisolated vertices in the graph on the common neighbours. The sum is at least $L(d_v,b_v)$ given by `contacts` in [local.py](local.py). The recursion for `privateCap` is the repository's parity-rounded cap. The theorem applies in the unsaturated host too.

Group the uncapped paths by their middle y. If $vy$ is bare, a common neighbour y cannot be nonisolated, so it contributes at most $2(b_y-1)$. If $vy$ is marked, y contributes at most $2b_y+h_y-1-\tau(vy)$, with $\tau$ the ambient triangle count at that edge. Indeed a last edge contributing to U is marked, and last edges returning to the root or landing in its neighbourhood cannot count.

Use 16 as the allowance for every bare first step and 18 for every marked first step outside R. For first steps in R the aggregate cost is at most
$\sum_A k(2b+h-4)-6\rho$,
since the subtracted oriented codegrees total at least $6T_R$. The finite vertex inequality checked by `local.py` is

$$
16b+(2b+h-4)k+18(h-k)-L(d,b)
\le6-11(k-8)-(k-8)(k-9)-6(h-k)-(13-d).
$$

In the sum, $6\sum_A(h-k)=12i+6m$. Each orientation of an internal marked edge outside R has a middle of marked degree at least nine, bare degree at most four and $\tau\ge1$. Its cost is at most 15, saving three per orientation and **six more per edge**. This gives $18i$ in (1). At an inactive low the cost of a marked first step is at most 16, saving two. A bare first step through a low saves at least eight, giving $8b_{AI}+8\sum_A p(y)$ in total.

A high x of degrees b,h contributes at most the following excess over the allowances, prior to clipping,

$$
g_0=2(b-9)p(x)+(2b+h-20-\epsilon)j(x)
$$

where $\epsilon=1$ only in the reduced case at $h=5$. Then the marked link is a five-cycle and each marked edge has codegree two.

## Clipping at the high endpoint

For $b\ge10$ let T be the b bare neighbours of x. This is independent. A root in A outside T adjacent to x has no neighbour in T. For all roots of A outside T let B and M be the bare and marked counts into T. The uncapped contribution through T to endpoint x equals $2(B+M)$ whenever it is positive. All such paths end with a bare edge. The cap of four saves at least $2(B+M-2)_+$, so the total saving at x is at least

$$
2\left(8p(x)-\sum_{A\setminus T}(2-B)_+\right)_+ .
$$

Indeed $\sum M\ge8p(x)$ by the R-neighbours of the active members of T, all outside T. These savings refer to disjoint root and endpoint pairs for different x. The paths counted here were all included in the uncapped middle allowances.

At most $Z_b=17,8,3,0$ active vertices outside T can have $B=0$ at $b=10,11,12,13$ respectively. An independent $14-b$ of them would extend T safely, using the standard Ramsey bounds $R(4,4)=18,\ R(4,3)=9$ and $K_4$-freeness. This proves the first bound $a-p(x)+Z_b$ for the deficit sum. For $B=1$ the group at each sole bare anchor in T is independent by bareness. It has size at most $14-b$ by adjoining the other members of T, and at an active anchor y it has size at most $p(y)$. Thus a second bound is

$$
(14-b)(b-p(x))+2Z_b + J(x),\qquad J(x)=\sum_{y\in T\cap A}p(y).
$$

Here $2\sum_x J(x)\le8\sum_A p(y)$, since any y with $p(y)>0$ has at most four bare neighbours among the highs. Spend the internal active bare savings on this term exactly once. The remaining net high excess is bounded by

$$
g=g_0-2\big(8p(x)-\min(a-p(x)+Z_b,(14-b)(b-p(x))+2Z_b)\big)_+
$$

for $b\ge10$, and $g=g_0$ otherwise. The checker tests every feasible degree and incidence count, allowing all $0\le p\le b$, $0\le j\le h$. It proves $2g\le2C+2vp+wj$ for the stated triples. Summation proves (1).

## Local projection

For fixed $a,e,D$ try $0\le u\le D-e$, with $m=D-e-u$. Use $0\le 2b_{AA}\le 5a-D$ and the coverage rows. In (1) insert $b_{AB}=5a-D-2b_{AA}-b_{AI}$ and $m_{AB}=m-m_{AI}$. After doubling, the additional charges for $(b_{AA},b_{AI},m_{AI})$ are $(4v,2(8+v),4+w)$, all nonnegative. The exported projection keeps the first charge and relaxes the last two.

At fixed E the balanced distribution of $k-8$ minimises $S_2$. With $E=qa+s$, $0\le s<a$, the minimum is $a q(q-1)+2sq$. The code minimises $11E+S_2+9(e-E)$ over even E from its floor to e and charges $6\rho\ge6$ at a=24. The independent table recheck uses monotonicity in E and directly tests every internal bare count. Additional rank and degree restrictions can be imposed for a finer search.
