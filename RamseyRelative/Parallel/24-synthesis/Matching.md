# Exponential obstruction on all eight orders with linear room for extension

This paper theorem combines the protected matching of [16](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Separation.md) with the individual-demand question of [21](https://github.com/Drefetr/open-math-agents/blob/50414e359ec3c5f801335f228e443a14757b42da/RamseyRelative/Parallel/21-search/README.md). We modify the sampling restrictions of 16 and prove a signed equality case.

## Theorem

For arbitrarily large $C$ there is a connected K₄-free host of exact safe cap $C$, all labels terminal, with one good signing and an alternating boundary. Each of the four outside minima is two with no independent outside top transversal. On **each** of the eight choices of sign, shore and order the following hold.

* Delete $xv$, fix both anchors, and require $T=\varnothing$. With $Y$ empty or free, there is a **unique inclusion-minimal infeasible subset of original hit requirements**. Its size is $2^k$ with $k/C\to0.3745$. It consists entirely of near tests for $xvt$. Each can be the sole missed requirement.
* With $Y$ still empty one point in $T$ suffices. It can be chosen from the actual row $E$ of $p$. With all five rows available a single assignment also works before deletion and after any one of the nine deletions.
* On both signs every triangle-free seven-site graph of independence three works on the induced exterior. Both unchanged sides admit a common choice of added independent vertices and their incident edges, gaining $\lfloor(C-34)/2000\rfloor$ vertices at cap $C$.

The exponential statement counts original requirements. A matching is already a short refutation. There is no active deletion debt in this example.

## 1. Construction and eligibility

Use 16, Separation §§2–5 except for the following exclusions at sampling. Recall
$$
 n=h^{20},\quad b=2n+33,\quad C=b+1,\quad f=\lfloor n/4\rfloor,\quad
 d=9\lfloor n/9000\rfloor,\quad r=n-f-d+11,\quad k=r+1 .
$$
Here $r$ counts private pairs and $d$ counts helpers per link and sign. In each of the four $F_j$ of size $n$, reserve two points. Forbid sampling any edge among the eight reserved points or from one of them to any $H_i^s$ or $B_i$. No such edge was prescribed.

These exclusions remove $O(n)$ eligible pairs in total, harmless in test 1 of §4. In test 2, expansion into the two $F$ pools, every source loses at most eight destinations, even when the source is reserved. Tests 3 and 4 have destinations in $S_i$ and $D_i^s$ respectively, so are unaffected. Thus the same sampling and triangle removal proof works with all four tests and the same degree bound. The marking, K₄, ambient cap and outside arguments of 16 still apply. The planted tops attain $b$ in the exterior and project to the two singleton ends of $q_0q_1$ off their shore. The root raises the size to $C$. Core points, $F,S,D$ and $B$ touch links. The $q$ points and each private pair point lie outside some $R_j$ and reach $S_j$ by test 3, proving connectivity.

## 2. Equality in the signed near count

Fix a sign $s$ and a link $i$ to go at $z$. Its mate $a$ goes at $x$. Write $A=L_a^s$, $A'=L_i^s$ for their rows. Write $\mathcal M$ for the $r$ pairs of $H_i^s$ together with $B_i$. In this exterior they induce a matching of $k$ edges disjoint from both rows and with no edges to $A'$. Each
$$
 I_\epsilon=A'\cup\{\text{one endpoint of each pair of }\mathcal M\}
$$
is an independent near missing $A$, of size $b-1$. Let $V_0$ be the six reserved points of the three pools $F_j$ with $j\ne i$.

**Claim.** The $I_\epsilon$ are exactly the independent nears missed by $V_0$.

In the top case of 16 §5 a near loses at most one point from the two $F$ pools of its shore. At least one pool has two points of $V_0$. In the link case equality at $b-1$ forces no outsiders, no points of the other private class and no missing points of the dominant $F_j$ by the unused losses in §3 there. Hence $j=i$.

Let $\sigma$ index the dominant private class $H_i^\sigma$. If $\sigma\ne s$, each of its $2(d+6)$ guarded pairs and two associated guards gives at most two instead of three. The four guard-to-pair edges have sign $s$. Even taking all $d+6$ opposite contacts cannot restore equality. So $\sigma=s$. The unused loss of at least $g/2$ in 16 §3 forces all helpers in $D_i^s$ present. No opposite contact can then occur, as each sees four of those helpers on this sign. All budgets must be full, including both guards and one endpoint in each guarded group. This proves the claim.

## 3. Individual requirements

Keep row independence, edge disjointness, the two anchors and the empty $T$ fixed. An individual requirement is one independent site mask of size $m=2,3,4$ paired with one independent exterior trace of size $C+1-m$, requiring an intersection with the union of its rows.

Since $zv$ remains, $V$ misses $A'$. Since $V$ is independent, each pair in $\mathcal M$ has an endpoint outside $V$. Taking those endpoints gives a missed requirement at $xvt$, independently of $Y,U,W$. Conversely, designate any one $I_\epsilon$. Take $V$ to consist of $V_0$ and the endpoint **outside** $I_\epsilon$ on each matching edge. By the extra protection this is independent and misses $A'$. It hits every top and all other nears. Set $Y=T=\varnothing$ and use $U=W$ consisting of three nonreserved points of every $F_j$, jointly independent. These constant choices exist greedily by the $O(h^3)$ added degree bound and absence of prescribed exterior edges at the pools. They are disjoint from $V$ and hit all three ranks by 16 §6.

All pairs use an anchor, $V$ or $U,W$. All triples except $xzt,xvt$ use $U$ or $W$. The shore union pays $xzt$. The sole four-set uses both $U,W$. Hence the designated requirement is the only miss. Every infeasible sublist must include every designated requirement and that list alone suffices, proving uniqueness and the count.

For a positive repair take $V=V_0$ and put in $T$ the distinguished point of $S_i$ attached by a bare edge to $p$. This hits every $I_\epsilon$ through $A'$, and is disjoint from $U,W,Y$. All other tests pass as above. For the nine-edge and all single-deletion assertions use 16 §7 unchanged. Its choices need only the existing degree bound and top protection.

## 4. Where the other methods succeed

Give each of seven sites its own two points from every $F_j$, all 56 points distinct and jointly independent in both exteriors. The same greedy count works since all exterior edges at $F$ are bare. Each row hits every top and near by §2's two cases. A triangle-free site graph with independence three requires only those two ranks, so all nine types work.

For the stronger assertion put $t=\lfloor n/1000\rfloor$ and add $t$ independent vertices to the **entire** old side. For each new vertex choose four points of each $F_j$ as its only neighbours. All chosen points are distinct across rows. Require independence only within each row. This is possible simultaneously for both signs, since fewer than $4t$ points of a pool have already been used at the start of a row, and the other points in this row exclude only $O(h^3)=o(n)$ points. There is no new triangle.

Consider an independent set taking $l\ge1$ new vertices, with old exterior part $I$. The six old boundary vertices contain a perfect matching on either sign, so contribute at most three. For $|I|\le b-t-3$ we are done. Above this threshold the two complete lists of present classes in 16 §5 still exhaust the possibilities. Indeed the proper-sublist bound $n+r+2(d+6)+0.01n$ is below $b-t-3$ for large $h$, and the bounds on the number of outsiders used for expansion are unchanged.

In the top case with $j$ outsiders the loss of $F$ points is at least $\max(10j,4l)$. Hence
$$
 |I|\le b+j-\max(10j,4l)\le b-3l.
$$
In the link case the $4l$ missing points of the dominant $F$ have not been used for any other charge, so with $j,u$ as in 16 §5,
$$
 |I|\le b-1-9j-4u-4l .
$$
Either estimate gives $|I|+3+l\le b+1=C$. This proof uses a single fixed sign throughout each independent-set bound. The added rows are identical on the two signs.

The finite checks in [cube.py](cube.py) cover only matching logic, site masks and scalar inequalities. The existence argument is asymptotic and on paper.
