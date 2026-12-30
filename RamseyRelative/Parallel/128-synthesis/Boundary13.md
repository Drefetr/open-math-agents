# A seven-rank gain of 38

Write $M(t)=R(3,t+1)-1$. Then
$$
\boxed{M(t+7)\ge M(t)+38\quad(t\ge8).}
$$

For [the simultaneous configuration](Simultaneous.md), put $t=q-5$ and $m=M(q)$. The last two fours give $M(t+7)=m+8$. Every independent set of $Z$ extends by $D$, so
$$
m-16-r=|Z|\le M(t)\le m-30.
$$
Thus **$r\ge14$**. At thirteen the common graph for all 48 maxima would exceed the permissible order by one. No choice of alternating paths can change this. The argument uses the window and does not prohibit the maximum-set traces in isolation.

At fourteen one needs $\delta_5=30$, $|Z|=M(t)$ and $M(t+7)=M(t)+38$. Also $q\ge16$ since $R$ accepts both 1 and 2. In general $0\le r+16-\delta_5\le q-16$. Existence at fourteen is open here.

## 1. Three edges with four isolated anchors

Suppose $n=M(t)$ and $M(t+7)\le n+37$. For $8\le t\le11$ the lower orders $81,91,95,99$ at $t+7$ force $n\ge44,54,58,62$ respectively, exceeding the [108 ceilings](https://github.com/Drefetr/open-math-agents/blob/b21e31e471d1c687c4cdd3a1b88537fe13abcd0d/RamseyRelative/Parallel/108-nine/Endpoints.md) $36,43,51,59$. For $t\ge12$ use the [residual gain table of Boundary12 §1](Boundary12.md), subtracting one more. Explicitly $t=9+16a+p$, $0\le p<16$, gives $n\ge54+108a+g_p$ with
$$
(g_p)=(0,4,8,12,18,23,28,36,44,49,56,64,73,80,88,97).
$$
Hence $n\ge6t-8$, and $n\ge66$ at twelve.

In a triangle-free graph of order $n$ and cap $t$ we first force an induced $3K_2\sqcup4K_1$. This step adapts the [private-row count of 111](../111-synthesis/Width.md). Suppose there is no such configuration. Choose two induced matching edges maximizing the order $f$ off their four open endpoint neighbourhoods. Such edges exist since deleting the first two neighbourhoods costs at most $2t$ and leaves cap $t-1$.

The residual $F$ has cap $t-2$ and contains no edge with four isolated anchors. Write $s=\alpha(F)$. Every vertex outside a maximum independent set in $F$ meets at least $s-3$ of its members, since it has a neighbour and cannot miss four others. For $s\le5$ the elementary Ramsey recursion gives $f\le20$. For $s=6$ counting contacts gives $3(f-6)\le36$. For $s\ge7$ the supports intersect pairwise, so the outside is independent. Thus $f\le2t-4$ in every case.

Write $D_0=n-f\ge4t-4$. At least $2D_0-4t\ge4t-8$ vertices occur in exactly one of the four neighbourhoods. These private rows each have size at most $t-1$, since each accepts one end from the other pair. Some pair has private rows $X,Y$ of sizes $x\ge y$ with $x+y\ge2t-4$. Thus $x\ge t-2$ and $y\ge t-3$.

Deleting the other pair's neighbourhoods leaves $H=F\cup X\cup Y$. Every edge in $H$ has degree sum there at least $x+y$, by maximality of $f$ and triangle freedom. The endpoint defining $X$ has degree $x$ there and sees all of $X$. Consequently at most $x(t-y)$ edges leave $X$ for the outside of $H$.

That outside splits into two independent neighbourhoods. In either, the vertices with at most one contact in $X$ together cover at most two positions. Three distinct singleton contacts would give three induced edges and $x-3\ge4$ isolated anchors. Hence at most $t-x+2$ such vertices occur per class, by adding the untouched positions. Counting the others yields
$$
 x(t-y)\ge2(D_0-x-y-2(t-x+2))\ge4t-16+2(x-y).
$$
If $y\ge t-2$ the left side is at most $2(t-1)$. Otherwise $x=t-1,y=t-3$ and the inequality requires $3(t-1)\ge4t-12$. Both fail for $t\ge12$.

## 2. Paths on the same three pairs

Use the idea of [106, Sixteen §3](https://github.com/Drefetr/open-math-agents/blob/43a761f6e77e9e31eb297e48a1c09564e4df1df8/RamseyRelative/Parallel/106-unequal/Sixteen.md). We claim one of the following induced graphs occurs, each with **three more isolated vertices**.

| Case | Eight ends |
|---|---|
|0|$4K_2$|
|4|$P_4\sqcup2K_2$|
|6|$P_6\sqcup K_2$|

Fix the three matching edges from §1. Redefine $F$ to be the vertices missing their six ends, and take a maximum independent set $L$ in $F$, with $s=|L|$, $u=|F-L|$. Thus $4\le s\le t-3$. Among vertices meeting exactly one end, including the ends themselves, let $z$ miss $L$ and let $p$ meet $L$. Suppose all three cases fail.

Two zero-contact private vertices of different pairs cannot be adjacent. Such an edge would connect those pairs into the six-vertex path, with the third pair untouched and three anchors in $L$. Neither vertex could be an original end in such an edge. Choose one zero-contact row per pair and add $L$, then take the opposite choices with $L$. Both sets are independent, so $z+2s\le2t$. Counting the six neighbourhoods gives
$$
 2(n-s-u)\le6t+z+p,\qquad 2(n-4t)\le p+2u.
$$

Every positive-contact private vertex sees at least $s-2$ members of $L$. Otherwise one neighbour gives the fourth edge and three missed points give the anchors of case 4. Every vertex of $F-L$ also sees at least $s-2$ by maximality and case 0. Therefore
$$
 (s-2)(p+u)\le ts,\qquad 2(n-4t)\le ts/(s-2)+u.
$$
For $s=4$, counting just inside $F$ gives $2u\le16$, so $2(n-4t)\le2t+8$. This fails for $t\ge13$ by $n\ge6t-8$, and at twelve by $n\ge66$. For $s\ge5$ the supports of $F-L$ intersect pairwise, so $u\le s$. Now $4t-16\le5t/3+t-3$, impossible for $t\ge12$. This proves the claim.

## 3. Three finite right inputs

Use the [path merge of 106 §§1–2](https://github.com/Drefetr/open-math-agents/blob/43a761f6e77e9e31eb297e48a1c09564e4df1df8/RamseyRelative/Parallel/106-unequal/Sixteen.md) with four copies. The new data in [boundary13.py](boundary13.py) use two graphs from [McKay's graph6 archive](https://users.cecs.anu.edu.au/~bdm/data/r38_27.g6.gz). Records count from one, vertices from zero. Each row below lists ordered pairs in copy order. The script contains both graph strings and the extra rows $R_i,S_i$.

| Case | Record | Right pairs | Right anchors | Independent site selections |
|---|---:|---|---|---:|
|0|318794|$(3,5),(8,10),(19,20),(1,26)$|0,15,24|19,617|
|4|318794|$(6,2),(4,17),(25,18),(14,13)$|7,11,21|18,040|
|6|41720|$(15,5),(2,17),(7,21),(19,13)$|8,10,16|16,551|

Label the left pairs $a_i,b_i$ for $0\le i<4$. The only extra edges are $a_0a_3$ in case 4 and $a_0a_1,b_0a_3$ in case 6. Remove the eight ends on each side. Match the three anchors on each side bijectively, adding each matching edge and a refill vertex adjacent to the union of the original exterior neighbourhoods of its two mates. Use the [six-site table of Boundary11](Boundary11.md) in each copy, with no site adjacent to a refill.

Between copies in order use the local site pairs
$$
 C=((0,3),(1,2),(2,0),(3,1)),\qquad
 J=(\{0,4\}\times\{0,4\})\cup\{(3,1),(1,3)\}.
$$
Default to $C$ in increasing copy order. In case 4 replace the relation on copies $(0,3)$ by $J$. In case 6 use order $1,2,3,0$ and replace the relations on $(1,0)$ by $J$, on $(3,0)$ by $\{(b,a\mathbin{\mathrm{xor}}1):(a,b)\in J\}$, and on $(1,3)$ by $C$ without $(0,3)$.

The output order is $n+27-16+24+3=n+38$. The replay checks triangle freedom of both right graphs, their caps and exposures, and the site graph and row conditions. A left endpoint row misses all anchors. Two such rows at adjacent sites come from adjacent ends and hence are disjoint. The converse check is essential here. **Sites requesting adjacent left ends are always joined**, including across copies. The matching and refill vertices create no triangles by independence of the anchor lists and of each original neighbourhood.

For an independent site selection $I$, let $a(I)$ count copies requesting left ends. Set sites aside, forget matching edges and replace each selected refill by its left mate if absent, otherwise its right mate. This preserves size and independence in the disjoint exteriors. No anchor blocks a requested left end. The converse check allows all $a(I)$ distinct ends to be restored together, so the refilled left count is at most $t-a(I)$.

In the right exterior $E$, take the union of selected right rows and remove from this union any anchor whose left mate is not blocked by a selected site. The resulting $B'$ stays missed because restoring a right anchor requires its left mate already present. For every independent $I$ the replay checks
$$
 |I|+\alpha(Q[E-B'])\le7+a(I).
$$
This proves cap $t+7$, contradicting the assumed order bound. The checker enumerates selections by excluding the least remaining site or including it and excluding its remaining neighbours. It computes independence numbers by the analogous recursion. Run `python -B boundary13.py` with the standard library. The rank and contact counts above are paper proofs.
