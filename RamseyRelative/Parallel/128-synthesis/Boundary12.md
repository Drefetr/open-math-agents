# A seven-rank gain of 37

For $M(t)=R(3,t+1)-1$ we have
$$
\boxed{M(t+7)\ge M(t)+37\quad(t\ge8).}
$$

In [the simultaneous configuration](Simultaneous.md), $t=q-5$, $m=M(q)$ and $M(t+7)=m+8$. The independent five-set $D$ extends every independent set of $Z$, so
$$
m-16-r=|Z|\le M(t)\le m-29.
$$
Thus **$r\ge13$**. The proposed common graph at twelve has one vertex too many, independently of all choices of the 48 maxima and their exchange paths. This does not preclude the traces on a graph outside the window.

At thirteen, $M(t+7)=M(t)+37$, $\delta_5=29$, $|Z|=M(t)$ and $q\ge15$ since $R$ accepts 1 and 2. In general the slack $s=r+16-\delta_5$ is at most $q-15$. These are necessary conditions only.

## 1. Forcing three edges and four anchors

Put $n=M(t)$ and suppose $M(t+7)\le n+36$. At eight, $M(15)\ge81$ forces $n\ge45$, whereas $R(3,9)\le45$ by the elementary recursion $R(3,k)\le R(3,k-1)+k$ starting from $R(3,2)=3$.

For $t\ge9$ write $t+7=16+16a+p$, $0\le p<16$. Use the [ordinary merge and one-step gain](../111-synthesis/Bridge.md), the [orders at ranks 9 through 16](../111-synthesis/Domains.md), and [the gain of 36](Boundary11.md). Each rank-sixteen merge adds at least $91+17=108$. Hence $n\ge55+108a+g_p$ with the following residual gains.

| $p$ |0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $g_p$ |0|4|8|12|18|23|28|36|44|49|56|64|73|80|88|97|
| $55+g_p$ |55|59|63|67|73|78|83|91|99|104|111|119|128|135|143|152|
| $B(9+p)$ |54|58|62|66|72|78|84|90|96|102|108|114|120|126|132|138|

Here $B(t)=4t-2+\max(20,2t-4)$. For the first three positive gains repeat the four-point step. At four through six merge with orders $13,17,21$ respectively, using the [thirteen-cycle construction of 125 §3](https://github.com/Drefetr/open-math-agents/blob/1fa5475c4851b7c477fbe5bb1d705007c79c9f21/RamseyRelative/Parallel/125-gains/README.md) and two successive four-point steps. At seven use the previous comparison. From eight use the ordinary merge with order 35 at eight and the displayed Domains orders thereafter. Since $B(t+16)-B(t)\le96$, we have $n>B(t)$ except possibly at $t=14,15$, where $n\ge78,83$ respectively.

Take a triangle-free graph of order $n$ and cap $t$. Suppose it contains no induced $3K_2\sqcup4K_1$. Choose an edge and discard the union of its open endpoint neighbourhoods, which includes both ends and costs at most $2t$. The remainder has cap $t-1$ and more than $t-1$ vertices. Repeat there at cost at most $2(t-1)$. Among induced pairs of edges choose one maximizing the order $f$ of the set $F$ missing all four ends. We have
$$
 f\ge n-4t+2,\qquad s_F=\alpha(F)\le t-2.
$$
Here and below a vertex set also denotes its induced graph. The next counts specialize [111 Width, the private-row argument](../111-synthesis/Width.md).

There is no induced edge with four isolated anchors in $F$. For a maximum independent set $L$ of $F$, each point outside $L$ in $F$ therefore sees at least $s_F-3$ members of $L$. Otherwise take an edge to $L$ and four untouched members. For $s_F\le5$ the elementary recursion gives $f\le20$. For $s_F=6$ count into $L$ to get $3(f-6)\le36$. For $s_F\ge7$ any two supports intersect, so $F-L$ is independent and $f\le2s_F$. This proves $n\le B(t)$.

### The remaining counts at fourteen and fifteen

Take $t=14,15$ in that order throughout. Then $f\le24,26$, so $D_0=n-f\ge54,57$. The four endpoint neighbourhoods cover $D_0$ vertices with at most $4t$ incidences. At least $2D_0-4t\ge52,54$ vertices occur exactly once. Call the four sets of singly covered vertices private rows. Each is independent of size at most $t-1$ since it accepts an endpoint of the other pair. Some pair has private rows $X,Y$ of sizes $x\ge y$ with $x+y\ge26,27$. Thus $x=t-1$ and $y\ge13$ in both cases.

Delete the neighbourhoods of the other pair, leaving $H=F\cup X\cup Y$. Every edge of $H$ has degree sum in $H$ at least $x+y$, since a smaller sum would leave more than $f$ vertices when used in place of the chosen pair. The endpoint defining $X$ has degree $x$ in $H$ and sees all of $X$. Thus each member of $X$ has degree at least $y$ in $H$. There are at most $x(t-y)\le13,28$ edges from $X$ out of $H$.

Outside $H$ are the two disjoint independent neighbourhoods of the other pair, together of size at least $D_0-2(t-1)\ge28,29$. Within either class the points seeing at most one member of $X$ cover at most two members in total. Three distinct singleton contacts would give an induced three-edge matching with at least ten untouched anchors in $X$. The low-contact points together with the untouched part of $X$ are independent, so at most $t-(x-2)=3$ points per class have low contact. Thus at least $2(28-6)=44$ or $2(29-6)=46$ edges respectively leave $X$ for these classes. Both bounds contradict the corresponding upper bounds. This forces the exposure.

## 2. The width-three merge

Use the same 27-vertex graph as in [Boundary11](Boundary11.md), record 318794 of [McKay's graph6 file](https://users.cecs.anu.edu.au/~bdm/data/r38_27.g6.gz), counting records from one and vertices from zero. The new right anchors are $0,1,15,24$.

| Copy | Endpoints | $R_i$ | $S_i$ |
|---|---|---|---|
|0|3, 5|15, 24, 26|0|
|1|8, 10|24|1, 15|
|2|19, 20|15|0|

These are data for [106 §2](https://github.com/Drefetr/open-math-agents/blob/43a761f6e77e9e31eb297e48a1c09564e4df1df8/RamseyRelative/Parallel/106-unequal/README.md). Use the site table and matching/refill rule of [Boundary11](Boundary11.md) with three copies and four matches. Between every $i<j$ join local sites $(0,3),(1,2),(2,0),(3,1)$ in that order of copies. The gain is
$$
27-12+18+4=37.
$$

[boundary12.py](boundary12.py) checks the graph, the two independent extra rows per copy, all six offer tests and triangle freedom of the construction using symbolic left endpoint rows. It also checks the cap directly. For any independent site selection $I$, let $a(I)$ count copies using at least one left endpoint row. After setting the sites aside and forgetting matching edges, return each selected refill to its left mate if absent, otherwise to its right mate. No retained original neighbour of either mate was chosen. Left endpoint rows blocked by sites stay blocked because anchors miss all ends. One left endpoint can therefore be restored per counted copy, so the refilled left count is at most $t-a(I)$.

In the right exterior $E$ take the union of the selected right rows and discard from this union any anchor whose left mate is not blocked by a selected site. The resulting $B'$ stays missed because restoring a right anchor requires its left mate already present. For all 2,137 independent site selections the replay checks
$$
 |I|+\alpha(Q[E-B'])\le7+a(I).
$$
This proves the simultaneous cap $t+7$ and contradicts the assumed order bound. Run `python -B boundary12.py` with assertions enabled. The standard library suffices.
