# The eleven-point boundary is impossible

Write $M(t)=R(3,t+1)-1$. The seven-rank comparison improves by one.

$$
\boxed{M(t+7)\ge M(t)+36\qquad(t\ge8).}
$$

In [the simultaneous configuration](Simultaneous.md), take $t=q-5$ and $m=M(q)$. The final two fours give $M(t+7)=m+8$. The common graph $Z$ accepts the independent five-set $D$, so $\alpha(Z)\le t$. Hence
$$
 m-16-r=|Z|\le M(t)\le m-28.
$$
Thus **$r\ge12$**. At eleven even the common vertex set exceeds the maximum order by one. This rules out simultaneous realization of all 48 maxima and their paths under the window, without any restriction on which matchings they use. It does not exclude those traces on a rank-$t$ graph in isolation.

At twelve equality requires $\delta_5=28$, $M(t+7)=M(t)+36$ and $|Z|=M(t)$. In particular $q\ge14$ since $R$ accepts both 1 and 2. In the notation of (3), $0\le s\le q-14$. Also for any anticomplete split of $Z$ after deleting $c$ vertices with ranks $i\le j$ and $j\ge i+7$, $i\ge8$, the earlier two-merge count now gives $r+c\ge20+i$ by first adding 36 to $M(i)$ and then merging with rank $j$. No realization at twelve is asserted.

## Left input

Let $n=M(t)$. If $n\le4t+12$, use the [order 81 at rank fifteen](../111-synthesis/Domains.md) and the [one-rank gain of four](../111-synthesis/Bridge.md) to get
$$
M(t+7)\ge81+4(t-8)=4t+49\ge n+37.
$$

Otherwise take any triangle-free graph of order $n$ and cap $t$. Choose an edge, discard the union of its endpoint neighbourhoods, then repeat in the remainder. Each discard includes both ends. The first costs at most $2t$ by triangle freedom. The remainder has cap $t-1$ by appending an endpoint and more than $t-1$ vertices, so a second edge exists and costs at most $2(t-1)$. At least fifteen vertices remain. They contain five independent vertices by the elementary Ramsey recursion $R(3,k)\le R(3,k-1)+k$ starting at $R(3,2)=3$. We have an induced $2K_2\sqcup5K_1$. This works even with the first edge prescribed.

## Right input

Use the width-two construction of [106 §2](https://github.com/Drefetr/open-math-agents/blob/43a761f6e77e9e31eb297e48a1c09564e4df1df8/RamseyRelative/Parallel/106-unequal/README.md). The new input is record 318794 counting from one in [McKay's order-27 graph6 file](https://users.cecs.anu.edu.au/~bdm/data/r38_27.g6.gz), also catalogued by the [Ramsey Graph Repository](https://www.ramseygraphs.org/dataset/mckay-r38_27). The exact record is embedded in [boundary11.py](boundary11.py). No database completeness claim is needed.

This triangle-free graph $Q$ has 89 edges, cap seven and anchors $3,8,15,19,23$ numbered from zero. The ends and four independent rows are

| $i$ | $(u_i,v_i)$ | $R_i$ | $S_i$ | offered for $R_i,S_i$ respectively |
|---|---|---|---|---|
|0|$(0,6)$|$8,19,22$|$3,16$|$1,13$|
|1|$(1,13)$|$3$|$8,19$|$6,0$|

Write $E$ for the right exterior after removing the four ends, $L_i,D_i$ for the two endpoint neighbourhoods there. The ends and anchors induce the required exposure. Each row $W$ misses $L_i,D_i$ and the neighbourhood of the unoffered end of the other pair. The two rows at each index are disjoint. In all four cases with offer $c$,
$$
 \alpha(Q[(E-(L_i\cup D_i\cup W))\cup\{c\}])=5.
$$
These are the joint tests of 106. The resulting gain is $27+2\cdot2+5=36$.

## Direct simultaneous verification

Here is a second cap check that avoids the offer argument. Remove the eight ends in total. Denote left endpoint rows by $A_i,B_i$. Match the five left anchors bijectively to the right anchors and insert the matching edges. For each match $xy$ with $x$ on the left add a refill vertex seeing precisely the retained original neighbours of both mates. For a right set $W$ let $X_W$ consist of the left mates of its anchors.

Add two copies of these sites, with the same index on every row in a copy. No refill sees a site or another refill.

| Site | Left | Right | Within-copy neighbours |
|---|---|---|---|
|0|$A_i$|$R_i$|125|
|1|$B_i$|$S_i$|034|
|2|$X_{S_i}$|$L_i$|03|
|3|$X_{R_i}$|$D_i$|12|
|4|$A_i$|$L_i$|15|
|5|$B_i$|$D_i$|04|

Number the second copy 6 through 11 and add $(0,9),(1,8),(2,6),(3,7)$. The order is $n+27-8+5+12=n+36$. The matching creates no triangle and each refill sees an independent set since no original neighbour of an anchor is an anchor on its side. For the sites the replay checks triangle freedom, independence of the rows, avoidance of matched edges within each site neighbourhood and disjointness of rows across each site edge. On the left it uses only anchor avoidance and disjointness of opposite endpoint rows in the same pair.

Fix any independent selection and let $I$ be its sites. Remove the sites and forget the matching edges. Replace every selected refill by its left mate if absent, otherwise by its right mate. At most one mate was originally selected, and all their old neighbours are excluded. This preserves size in the disjoint exteriors. Let $a(I)$ count copies in which a selected site uses a left endpoint row. Those rows stay missed since no left anchor belongs to one. Restore one such endpoint per counted copy, simultaneously by the induced matching. Thus the refilled left count is at most $t-a(I)$.

Let $B$ be the union of the selected right rows. From $B$ remove every anchor whose left mate is **not** in a selected left anchor row, obtaining $B'$. The refilled right selection misses $B'$ because inserting a right anchor requires its left mate already present. The checker verifies for all 209 independent $I$ that
$$
 |I|+\alpha(Q[E-B'])\le7+a(I).
$$
Adding the left bound proves the cap $t+7$. Each independence calculation branches on omitting a vertex or taking it and deleting its closed neighbourhood. Run `python -B boundary11.py` with assertions enabled. Only the standard library is needed.
