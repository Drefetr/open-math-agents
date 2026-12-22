# Degree trade-off from the active contact budget

In the signed, saturated noncolourable obstruction define

$$Y=\sum_v(b_v-10)_+=n_{11}+2n_{12}+3n_{13}.$$

Then $Y\ge24$. In particular at least eight vertices have bare degree above ten. This rules out the all-ten case regardless of the number of tens. It also rules out **any two contributors by themselves**, adjacent or otherwise, including all four proposed pairs. This is a separate short route to those contradictions. It does not require an imported lower bound on $X$.

Use [the reduction and local estimates](../integration/MiddleAudit.md). The column rank hypothesis on the whole marked graph matters here. A signing is a nonempty partial assignment of signs to marked edges with both signs in each triangle it meets. The reduction removes such signings and completes by bare insertions. It preserves all minimal noncolourable subgraphs, and can increase $H$ and $X$. All parameters below are measured **after** reduction.

Write $R$ for the union of the edge-minimal noncolourable graphs, $A$ for its support, $a=|A|$, $k_v=\deg_R(v)$ and $E=\sum_A(k_v-8)$. Use $D=\sum_A(5-b_v)$, $w=d+b$ and $W=\sum w$. Every active has $8\le k\le h$, hence $E\le D\le5a$. There are $r=67-H-a$ inactive lows.

## Active paths

The doubled contact floor $L(d,b)$ in [CoreCharge](../../Order67G11CoreCharge.lean) is implemented by `contact` with the recurrence in [StrongContact](../../Order67G11StrongContact.lean). For an outsider it counts $\min(4,2B+U)$, where $B$ counts bare contacts into the neighbourhood and $U$ counts common neighbours nonisolated in the common graph.

Let $p_v$ count bare neighbours in $A$. A bare first step through $v$ can contribute at most $2(b_v-1)$. A marked first step through $v$ has allowance $w_v-1$ less the edge codegree. For oriented edges of $R$ subtract at least $3\sum k_v$ in all. Indeed every triangle internal to $R$ removes six orientations, and there are at least as many such triangles as edges of $R$. A kernel vector of the triangle-edge incidence matrix would sign its support. Restricting this signing to a minimal witness containing a signed edge and colouring the remaining proper subgraph gives a contradiction. For other marked first steps use at most 18. At $h=5$ the link is a five-cycle, and for $h\ge6$ one closure suffices.

Charge 16 per bare first step from an active root and put the difference at the middle vertex. For $v\in A$, $e=k_v-8$, the local check gives

$$
 V=16b+(w-4)k+18(h-k)-L(d,b)\le 6-11e-e(e-1).
$$

Consequently, for $C$ any lower bound on the doubled contact lost to clipping on paths from actives,

$$
11E-6a+2(E-a)_+\le\sum_v 2(b_v-9)p_v-C. \tag{1}
$$

Here $\sum e(e-1)\ge 2(E-a)_+$. A continuation ending at a pure outsider is counted exactly before clipping.

For $b_x\ge10$ set $p=p_x$, $z=(17,8,3,0)_{b_x}$ in increasing degree order and

$$
 f=\min(195-14b_x,(14-b_x)(b_x-p)+2z),\quad
 g(b_x,p)=2(b_x-9)p-2(8p-f)_+ .
$$

This is a conservative version of [Agent 4's reverse contact cut](../active_contacts/Interface.md). To see it, put $T=N(x)$. For each active outsider $v$ write $B_v,M_v$ for its bare and marked incidences to $T$. The paths in the direction from $v$ to $x$ give doubled clipping $2(B_v+M_v-2)_+$. All $R$-edges out of $T\cap A$ end outside $T$, hence $\sum M_v\ge8p$. The reverse deficit $\sum(2-B_v)_+$ is at most $195-14b_x$ by the cap-two floors $61,73,82,93$. At most $z$ outsiders have zero bare contacts and at most $14-b_x$ are private at any one position. For private users at active positions use instead $J_x=\sum_{y\in T\cap A}p_y$. Thus the deficit is at most $f+J_x$ and half the clipping plus $J_x$ is at least $(8p-f)_+$.

Summed over such $x$, the $2J_x$ terms cost at most $2\sum_{y\in A}(b_y-r_y)p_y$, where $r_y$ counts all bare low neighbours. A vertex with $p_y>0$ has $b_y-r_y\le4$, so its negative term in (1) covers this cost. We may therefore replace the right side of (1) by $\sum_{b\ge10} g(b,p)$.

For the four degrees the individual maxima of $g$ are $12,16,18,8$, and $g\le2p+8(b-10)$. Use $\sum_v p_v=5a-D\le5a-E$ to get

$$
 11E+2(E-a)_+\le6a+12H+4Y,\qquad
 13E+2(E-a)_+\le16a+8Y . \tag{2}
$$

## Width upper estimates

Use the two rank sums $\sum P,\sum M\ge0$ of [MiddleAudit](../integration/MiddleAudit.md), where

$$
 P=h-k-5[h>0,k=0]-5[h=5],\quad
 M=5(h-k)[h\ge8]-5[h=5]-4[h=6]-[h=7].
$$

For $P$ remove all marked stars of degree five. Their five-cycle links give invertible diagonal blocks on the affected rows. No two such centres are adjacent since nine columns would meet only eight rows. The remaining matrix stays injective and no other positive degree can fall below five, since each removal costs at most one there and a bipartite link gives an alternating kernel. For $M$, the links at degrees 5,6,7 have at most 5,7,10 edges respectively and maximum degree at most four by the shortest odd cycle. If these vertices have $i$ internal and $c$ crossing marked edges, rank requires at least $i+c$ incident triangles. Their corner count in the class plus $4c$ is at least $3(i+c)$, since each outside corner is covered by a crossing incidence and each crossing edge occurs in at most four triangles. This proves $M$ after charging $5c$ to the other endpoints.

The pointwise tests for $6w+P$ and $25w+4P+M$ in `local` sum to

$$
\begin{aligned}
6W&\le121H+111r+108a-6E-5(D-E)+12Y-\lceil Y/3\rceil,\\
25W&\le500H+502r+450a-25E-16(D-E)+50Y.
\end{aligned} \tag{3}
$$

At least $\lceil Y/3\rceil$ highs contribute the one-unit improvement in the first row.

## Width lower estimates

Freeze $R$. After $j$ deletions let $B$ be the union of surviving witness supports and use $R[B]$ for the current $a,E,k$. A witness of a restriction is already a witness in the original graph. Retain all inherited edge labels when computing width. Use [embedded order 24](../critical_transfer/README.md), [the 106-edge floor at order 24](../critical_transfer/Frontier.md) and [strict density, section 2](../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/Order67Lower30.md). Every nonempty state has $24\le a\le34$ and even $E>a/2$, with $E\ge20$ at order 24. For density take a witness spanning $B$ if possible. Otherwise a witness through an omitted vertex intersects the first. Its cut gives eight additional degrees on the first side, and all omitted vertices have degree at least eight. This more than covers the difference of at most ten in the support orders.

The three deletion choices below are separate guaranteed lower bounds. Take their maximum. In each option a vertex with $k\ge8+q$ is deleted and at least $c_0$ vertices leave the support if a nonempty child remains.

1. Use $q=\lceil E/a\rceil$, $c_0=1+[E<a]$. For $E<a$ the connected union of intersecting critical witnesses contains an edge between an eight and a higher degree. Delete the higher endpoint. Otherwise delete a maximum-degree vertex.
2. Use $q=0$, $c_0=1+\max(0,\lceil8-4E/a\rceil)$. Each eight designates all its neighbours and each nine four neighbours whose deletion precludes survival, by [StrongerDeletion](../../order67_lower/StrongerDeletion.md). There are at least $8a-4E$ designations. Delete a most designated vertex. The nine proof applies to $R[B]$ since survival after losing a neighbour requires all remaining eight spokes in one witness, whose link tests persist in $R[B]$.
3. Use $q=0$, $c_0=1$ and delete a vertex of maximum remaining width in $B$. The remaining bare debt on $B$ is at most $D+5j$, with $D$ the original debt. Thus $w\ge18-\lfloor(2(D+5j)-E)/a\rfloor$ at this choice, by averaging $w\ge k+2b$.

Each deletion costs twice the selected width, at least $16+2q$. Also $13-b-k$ is nonnegative and sums over $B$ to at most $D+5j-E$, so the cost is at least $26-2(D+5j-E)$. Losing $c$ vertices from the support costs at least $8c+2q-2\lfloor c^2/3\rfloor$ excess by summing their degrees and using Turán on the lost part. See also [Cut.lean](../integration/Cut.lean). Minimise the remaining cost over all allowed nonempty children and the terminal comparison, adding the immediate cost each time. This is `need`.

When colourable, add all bare edges to each colour to get two triangle-free comparisons with independence number at most 13. The remaining width is twice their combined number of edges. Use [the edge floors](../../order67_lower/Order67LowerOverlap.md) and [the order-12 inputs](../../order67_lower/Order67LowerFloors.py). For $n=67-j$ and comparison degree $i$, set $f_n(i)=2(i^2+T_{12}(n-1-i))-ni$. Deleting each closed neighbourhood in turn gives $\sum f_n(i)\le0$ because the deleted edges number exactly the degree sum of the neighbours. For each $35\le c<70$ the checker finds $d,z$ with $f_n(i)+ci\ge d+z(i-10)_+$ on all degrees. An original lower bound $Y\ge y$ leaves excess above ten at least $(y-5j)_+$ in **each** comparison, since each deleted active costs at most five bare incidences at the contributing highs. Hence either comparison has at least $\lceil(nd+z(y-5j)_+)/(2c)\rceil$ edges.

Run `python3 -B Width.py`. First use $y=0$ to exclude $Y\le21$ everywhere. With $y=22$ the terminal floors at orders 66,65,64 rise to 325,311,297. At each proposed upper threshold on $Y$, (2) bounds the even excesses and (3) bounds width for every integer $D$ from $E$ to $5a$. Both bounds weaken monotonically as the threshold rises. The minimum of the larger of the two integer gaps is strictly positive at one below each reported floor.
