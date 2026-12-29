# 104 · A strict deficit at twelve

**Theorem.** In any finite simple $K_4$-free graph, an induced domain of ambient safe rank at most twelve with no good edge signing has **at most 59 vertices**. A checked triangle-free graph gives $M(12)\ge60$. Thus the unrestricted comparison holds through twelve, and an unsignable domain at this budget has order at most $M(12)-1$. The proof gives ceilings 36 and 48 at budgets ten and eleven as well.

**Rank thirteen update.** The [continuation](Thirteen.md) extends the common rows through slack five and proves an absolute ceiling of **71** at thirteen. The checked 66-point graph leaves a full-order domain possible only at orders 66–71. The first unresolved failure order is 67.

No edge optimization, first failure or inductive hypothesis is used for the ceilings. A first failure now has $C\ge13$. In such a failure two anticomplete unsignable shores require at least **16** other vertices. Four mutually anticomplete nontrivial marked components in a minimum-marked first failure require at least **58** distinct outside neighbours for every tuple of tops. Section 7 separates the latter strengthening from the small-rank proof.

## 1. Inputs and conventions

An edge in a triangle is marked, every other edge bare. A safe set avoids bare pairs and triangles. A signing gives each edge one of two signs and must split every triangle. Keeping all bare edges and either sign of the marks then gives a triangle-free graph in which every independent set is safe. Write $M(r)=R(3,r+1)-1$, $M(0)=0$. In a domain $D$ the rank $\rho(D)$ uses the host markings. **For the absolute bounds work in the graph induced on $D$ and recompute all markings there.** Its intrinsic cap is at most $\rho(D)$ because losing a triangle witness can only add a bare prohibition on the retained pairs. Unsignability concerns triangles alone. In particular a vertex with exactly one marked neighbour is impossible in this working graph.

Use the following pinned papers. The bounds below use the small-slack extension estimates of 83, with a new joint bound for its half requests. The second count extends the exchange argument of 84 and 85, retaining surplus at exterior points.

* [78, Returns](https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Returns.md) gives the distinction between intrinsic and ambient returns.
* [83 §§1–4](https://github.com/Drefetr/open-math-agents/blob/c30c53012ec90dea256fc8fc9713293cc11dc0eb/RamseyRelative/Parallel/83-deficit/README.md) gives the witness, extension table and simultaneous exchanges.
* [84, Rank](https://github.com/Drefetr/open-math-agents/blob/96bbc2fa43f0dc7b7ca443b39daf380518e9a474/RamseyRelative/Parallel/84-rows/Rank.md) and [85, RankEleven](https://github.com/Drefetr/open-math-agents/blob/6e1828b8c932a7ea9dfe78d028384400a4f92ad6/RamseyRelative/Parallel/85-critical/RankEleven.md) count exchanges at a top and at an unextendible row.
* [94, Bridge](../94-synthesis/Bridge.md) supplies the earlier small-rank inputs, merge and separator arguments.

Put $N=|D|$. Fix the **same** edge-minimal unsignable subgraph $Q$ for every row. Write $S$ for its support, $q=|S|$, $Y=D-S$. On $S$ put

$$
 P_v=N_Q(v),\quad h_v=|P_v|,\quad m_v=|E(Q[P_v])|,\quad
 e_v=h_v-8,\quad E=\sum_S e_v .
$$

Use $d_v,b_v,p_v$ for actual degree, bare degree and marked degree in the working graph. Write $\delta_v=r-d_v$, $g_v=p_v-h_v$ on $S$, and $w_v=d_v+b_v$ everywhere. Every neighbourhood is safe, so $d_v\le r$. Every $Q$-edge has at least two triangle witnesses in $Q$ by restoring one edge in a signing. Thus the link has minimum degree two, $m_v\ge h_v$, and $p_v\ge h_v$. The small-link argument in 83 §1 gives $h_v\ge8$. We use

$$
 q\ge19,\qquad E\ge16,\qquad E\text{ even},\qquad
 q\le27\ \Longrightarrow\ 2q<3E,\qquad
 I=\sum_S(2m_v-3h_v)\ge0. \tag{1}
$$

Indeed $Q$ padded with isolates on the working vertex set is precisely a [Witness](../../../Cap18Research/Lean134/sources/Baseline.lean). Use [project_intrinsic16 and the small field of projectWitnessInputs](../../../Cap18Research/Lean134/sources/WitnessProject.lean). The first takes clique freedom and this witness. The second uses clique freedom and edge minimality of $Q$, the bound $d_Q\le15$ everywhere and $0<q\le27$. Parity is the degree sum. For $I$, the real triangle versus edge matrix of $Q$ has independent columns. A nonzero kernel vector signs every touched triangle with both signs, and the remaining proper edge set is signable by minimality. Hence at least as many triangles as edges, giving (1).

## 2. Eliminating the independent-set loss

For a fixed $v$ abbreviate $P=P_v,h=h_v,s=r-h$. For each $x$ outside $P+v$ let $a,t$ be its bare and marked contact counts into $P$. Let $\ell$ count those extending $P$ safely, $z$ those with zero contacts. We use exactly the following bounds $J(s,b_v)$ on $\ell+z$ from 83 §2, in increasing order of $b_v$.

| $s$ | $b=0$ | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
|0|0|||||
|1|4|4||||
|2|13|10|10|||
|3|26|20|18|16||
|4|46|36|31|27|26|

In particular at $s=b=2$ **five** extensions are allowed, including the bare pentagon of 94 §1. For the no-contact set alone $z\le M(s)\le(0,2,5,8,13)_s$, since it can take $P$ and has no unsignable subgraph by (1).

Use the requests of 83 §3. A single contact requests one at that point. With no bare contacts, two marked contacts spanning an edge request one at each end, three forming a path request one at the middle, and three spanning just one edge request half at each end of that edge. The last type has an isolated third contact $y$. All other requests are zero. Let $j_x$ be total requested units.

**Group lemma.** Through budget twelve, for each fixed $v$ the sum of actual simultaneous assignment sizes is at least $\sum_x j_x$. No loss allowance per spoke is needed.

For each $y$ separately make a multigraph on $P$ with one edge between the two other contacts of each last-type requester. Its underlying graph is triangle-free. Its number of edges is $n\le r-3\le9$, since $y$ already sees $v$ and at least two $Q$-link neighbours, none requesters. For each endpoint $u$ take a largest host-independent group of the incident requesters, of size $\alpha_u$. We claim $\sum\alpha_u\ge n$.

If all multidegrees are at most four, each group gives at least half by triangle freedom in $N(u)$. Otherwise take $u$ of degree $d\ge5$. We have $\alpha_u\ge2$. Each neighbour $w$ can take the whole parallel class $uw$ because two adjacent requesters there would form a $K_4$ with $u,w$. Thus the neighbours supply at least $d$ in total. They have degree sum at most $n$ by triangle freedom of the underlying graph. So $u$ and its neighbours supply at least half their total degree since $2d+4\ge d+n$. Every other degree is at most $n-d\le4$. This proves the claim, including multiplicities.

At $u$ take all the integral assignments and all the selected groups there. The family lies in $N(u)$, hence is safe. Each assigned point separately works with $P-u$. A triangle with two assigned points and an old point requires that old point to miss $u$ by clique freedom. Only an isolated third contact can do this, and the corresponding group was independent. Thus the actual size at $u$ is at most $s+1$. This proves the lemma.

Define $R_v$ by summing the point slacks

$$
 3a+t+j_x+2[P+x\text{ safe}]+2[a+t=0]-4
 \ \ge\ 2(a-1)_+ .
$$

For $a\ge2$ use $3a-4\ge2(a-1)$. One bare contact alone gets the single assignment. For $a=0$ the extension indicators and the marked cases above suffice. The total bare contacts equal $\sum_{u\in P} b_u$, and all contacts together are at most $\sum_{u\in P}(d_u-1)-2m_v$. Doubling and adding gives the row

$$
 8N+4m_v+2R_v
 \le 8+2(4+r+s)h+4(\ell+z)+\sum_{u\in P}(4b_u-2\delta_u).
$$

Independently one can take the smaller of this upper bound on $8N$ and
$8+4(r+1)h+4(\ell+z)-8m_v+4\sum_{u\in P}(b_u-\delta_u)-4\sum_x(t_x-2)_+$
by 83 (6), counting $2a+t$ instead. We use the first only. The two contact savings cannot be added.

For $y\in Y$ put $k_y=|N_{\rm bare}(y)\cap S|$, $D_y=\sum_{v\in S}(a_{v,y}-1)_+$, $D_*=\sum_Y D_y$. Here $a_{v,y}$ counts bare contacts to $P_v$ also when $y$ is adjacent to $v$. Each bare contact $yu$ contributes $h_u$ times and none of the $k_y$ bare neighbours can be a row with a positive count. Thus

$$
 D_y\ge 9k_y-q,\qquad
 8Nq+4D_*+2I\le
 \sum_S [8+2(1+2r-h_v)h_v+4J(r-h_v,b_v)+h_v(4b_v-2\delta_v)].
 \tag{2}
$$

This uses $2\sum R_v\ge4D_*$ and reverses every neighbour sum on $Q$ just once. Here are the maxima by degree and the slope giving the upper bound $Aq-\lambda E$ on the right.

| $r$ | $A$ at 8 | 9 | 10 | 11 | 12 | $\lambda$ |
|---:|---:|---:|---:|---:|---:|---:|
|10|320|276|228|||44|
|11|408|372|324|272||36|
|12|512|468|428|376|320|42|

At twelve the slope bound is strict if $G_*=\sum_S g_v>0$. These small tables follow by substitution over $h\le d\le r,\,0\le b\le d-h$.

At twelve there is a second constraint. For each $v$, at most $M(12-h_v)$ points of $Y$ can miss $P_v$. Summing and using at most $12-h_u$ exterior neighbours per $u$ gives

$$
 q(N-q)\le\sum_S [h_v(12-h_v)+M(12-h_v)]\le45q-10E. \tag{3}
$$

## 3. The opposite count

Here $10\le r\le12$. Start at each $v\in S$ with its whole working neighbourhood $U_0$ and extend it to an inclusion-maximal safe set $U$ of size $t$. It cannot contain $v$, because the link has an edge. For each point outside $U+v$ count two per bare contact and one per marked contact into $U$. Denote the weight by $w_U(x)$.

**Exchange lemma.** The total of $(4-w_U(x))_+$ is at most $2t(r+1-t)$. If $t=r$, one may first ignore marked contacts to points isolated in $U$.

Every such $x$ is blocked. At weight below four send the deficit to positions whose removal admits $x$. A single bare contact receives two units if alone and one with a single mark. Two marks making a triangle with $x$ give one to each end. Three marks give one at a path middle or half at each end of a lone edge, as in §2. There is no other case by clique freedom. At a fixed position the integral requesters and the independent groups work simultaneously as before. A requester with a bare edge to the position is isolated in its neighbourhood. For each group of size $j\le12$ independence is at least $j/4$ by triangle freedom (use the independent pair at three, triple at six and four-set at nine). Thus the charge at a position is at most twice the number that can be taken together, hence at most $2(r+1-t)$. For the optional pruning at $t=r$ ignored edges cannot block an individual exchange. Two nonadjacent requesters at a position could replace it together. So the requesters form a clique of size at most two in a triangle-free link and a bare requester stands alone. This last argument only prunes at a full row.

Write $T_v$ for the bare neighbours of $v$. Define
$\eta_u=2r-8-w_u=e_u+g_u+2\delta_u$ on $S$ and
$\gamma_y=(w_y-(2r-8))_+$ on $Y$.
Count contacts into $U$ from outside $U+v$.

* The $P_v$ part supplies at most $(2r-9)h_v-\sum_{u\in P_v}\eta_u-2m_v$.
* Each other marked neighbour supplies at most $2r-2$, since it loses at least its spoke and has a marked edge.
* Each point in $T_v$ supplies at most $2r-10$, plus $\gamma_y$ if it is in $Y$, since it loses the bare spoke.
* Each added point supplies at most $2r$.

Let $F_v$ be the sum of $(w_U(x)-4)_+$, using the same pruning as for the charge. Add the exchange bound and $4(t+1)$ to these supplies to bound $4N+F_v$. The size-dependent terms satisfy
$4t+2t(r+1-t)+2r(t-d_v)\le6r+2r\delta_v$.
Substituting $b_v=d_v-h_v-g_v$ gives

$$
 4N+F_v \le 4+6r+r(2r-10)+h_v-2m_v-\sum_{P_v}\eta_u
       +8g_v+10\delta_v+\sum_{y\in T_v\cap Y}\gamma_y .
$$

Reverse the neighbour sum and use $2e_v+h_v e_v\ge11e_v$ (integral $e_v\ge0$). With $C_r=2r^2-4r-12$ this gives

$$
 (4N-C_r)q+11E+I+6\sum_S\delta_v+\sum_S F_v
 \le\sum_Y\gamma_y k_y. \tag{4}
$$

**Pure exterior points.** Call $y$ pure if $b_y=r$. Its neighbourhood is an independent top. Every $v\in S-N(y)$ needs a bare contact there, since no triangle can block it. At most $r$ such points have a single bare contact, by the unique bare exchange at each position. Thus there are at least $2(q-k_y)-r$ paths of two bare edges from $y$ to those $v$. In particular $y$ cannot be an added point at any such $v$. There are also $\sum_{u\in N(y)\cap S}h_u\ge8k_y$ paths with second edge in $Q$. They end outside $N(y)$ by bareness. These paths are distinct from the first ones. Each path gives weight two **into the row at its endpoint** from $y$. None is pruned. Subtract $4(q-k_y)$ to see that $y$ alone contributes at least $(16k_y-2r)_+$ to $\sum F_v$.

Since a nonpure point has $w_y\le2r-2$, its contribution on the right of (4) is at most $6k_y$. The net at a pure point is at most $8k_y-(16k_y-2r)_+\le 8$. Thus in either case the net is at most $\tfrac23(\max(q,21)+D_y)$ by (2). We obtain the common test

$$
 3[(4N-C_r)q+11E]\le2[\max(q,21)(N-q)+D_*]. \tag{5}
$$

The two uses of the paths are compatible. Equation (2) bounds the excess over one contact in the $P_v$ rows. Equation (5) bounds a different count on enlarged rows. We eliminate $D_*$ between inequalities, never claiming both discounts in a single row.

For $q\ge21$ this gives
$4q^2+28Nq+(66+\lambda)E\le(6C_r+A)q$ by (2).
At $r=10,N\ge37$ or $r=11,N\ge49$, (2) first forces $q\ge30$ or $q\ge36$ respectively. The displayed quadratic fails already there at $E=16$ and its excess increases with $q$. Thus the respective ceilings are **36, 48**.

At $r=12,N\ge60$, (3) gives $q\ge23$. For $N\ge61$ we get $q\ge28$ from (2) and $4q^2-172q+1728\le0$, impossible. For $N=60$ we get $4q^2-200q+1728\le0$, so $23\le q\le38$. The next two sections exclude exactly this order.

## 4. Bare contacts at order sixty

Set $r=12,N=60$. Let $l_u$ be the bare degree into $S$ at $u\in S$, $L=\sum_S l_u$ (oriented). Let $H$ count the points in $Y$ with $b_y\ge11$ and let $A_H$ be their total $k_y$. These points are either pure or have $d_y=b_y=11$. Let $P_1$ count pure exterior points with $k_y=1$.

We claim

$$
 A_H+P_1\ \ge\ B+2G_*+3L,\qquad B=15E/2-2q. \tag{6}
$$

To see this, use a refinement of (4). If $d_v=12$ then $U=U_0$. Ignore marked contacts into $T_v$, all isolated in $U$, by the full-row clause of the exchange lemma. An internal bare neighbour in $S$ supplies at most $2(4-1)=6$ in place of 14. An exterior bare neighbour with $b_y\le10$ supplies at most 18 in place of $14+\gamma_y$, so an allowance of four over 14 suffices. If $d_v<12$ keep the original count. Each such exterior allowance can be reduced to four by paying at most two, since $\gamma_y\le6$ on nonpure points. Also charge two per internal bare neighbour. This costs at most $2b_v\le6\delta_v$ on this row. The pure-point saving in §3 is intact, with $8k_y-(16k_y-24)_+\le6k_y+2[k_y=1]$. Thus, putting $K=\sum_Y k_y=4q-E-G_*-\sum_S\delta_v-L$,

$$
 12q+11E+2L\le 6A_H+4(K-A_H)+2P_1 .
$$

This proves (6). We will also use the individual fact that a degree-twelve point of $S$ cannot have its whole neighbourhood in $S$. Otherwise the full-row calculation with 14 for every non-$Q$ neighbour (a marked non-$Q$ neighbour in $S$ has $w\le15$) gives $240\le244+h_v-2m_v$, whereas $m_v\ge h_v\ge8$.

**Paths in the other direction.** Fix a counted $y$ with $d_y=b_y=11$, put $U=N(y)$ and $k=k_y$. In $S-U$ let $K_0$ consist of the points with no bare contact to $U$ and let $j$ count points with just one. Here $U$ is independent. Two nonadjacent members of $K_0$ could join $U$, so $K_0$ is a clique of size at most three. Among the singles at each $u\in U-Y$ there are at most $l_u$. At each $u\in U\cap Y$ there are at most two, since they are independent bare neighbours of $u$ and can replace it together. Thus

$$
 2|K_0|+j\le28-2k+\sum_{u\in U\cap S} l_u-i_y . \tag{7}
$$

One can take the following simultaneous savings $i_y$ (use the largest applicable value).

* Always take zero. Take one if $k\le2$, two if $k=0$.
* If $G_*=0$ take two for $k\le2$.
* If $G_*\le3$ take one also for $k=3$.

Indeed if $|K_0|\le2$ the saving is already two. Otherwise each pair of its triangle needs a witness in $U$ to prevent joining that pair to $U$. These three witnesses are distinct by clique freedom. If $G_*=0$ they all belong to $S$, so $k\ge3$.

Call a position in $U\cap Y$ double if it receives two singles. Every $x\in K_0$ must see at least one of each such pair. Otherwise drop the position and take $x$ and the two singles together, giving thirteen. In addition $x$ sees its two mates and two distinct witnesses in $U$. There are therefore at most eight double positions. This saves at least $11-k-8$ when positive. At $k=3$ equality with eight doubles would give degree twelve at each $x$, with all neighbours in $S$ apart from possibly the two witnesses. Each $x$ needs an exterior witness by §4's individual fact. At least two of the three witnesses are then exterior, contributing at least four distinct marked spokes outside $Q$ at points of $S$. This proves the last saving.

Let $t\in\{2,3,4\}$ and $X=\sum_Y(k_y-t)_+$. Count two-bare-edge paths from these $H$ points into $S$. For degree eleven (7) gives at least $2q-28+i_y-\sum_{u\in U\cap S}l_u$. For a pure point the single-contact count is at most $12-k+\sum_{u\in U\cap S}l_u$ and there are no zero contacts, giving at least $2q-12-k-\sum_{u\in U\cap S}l_u$. Middle points in $S$ together with these subtracted terms cost at most $6L$, since $l_u>0$ leaves at most three bare exterior neighbours. Middle points in $Y$ contribute at most
$t(11H-A_H+\#\{\text{pure exterior points}\})+(11-t)X$.
Indeed first allow $t$ per incoming path step. A middle point with $k_y>t$ has at most $12-k_y\le11-t$ such incoming steps.

Hence, with $a=2q-28-11t$,

$$
 aH+tA_H+J_*+(13-t)P_1\le6L+(11-t)X,\qquad A_H\le tH+X. \tag{8}
$$

Here $J_*$ sums the savings $i_y$. For pure points the saving after the extra incoming step is $16-k_y-t$, which is nonnegative. Reserve $13-t$ for $k_y=1$ and use the remainder in $J_*$, so the list after (7) also applies to these points. Finally for $\nu=\min(9,9(t+1)-q)>0$, (2) yields

$$
 4\nu X + 42E+[G_*>0]\le32q. \tag{9}
$$

Indeed $D_y\ge \nu(k_y-t)_+$, and we retained the strict slope test.


## 5. Closing order sixty

Here is the entire numerical reduction. Use the least even $E$ allowed by (1), giving $B_0$ by (6) and $X_0=\lfloor(32q-42E)/(4\nu)\rfloor$ by (9). Take $c=\max(a,0)/t$. In (8), bound a negative $aH$ below by $a(60-q)$, and a positive one by $c(A_H-X)$. The coefficient $t+c$ lies between 2 and 5, so (6) pays for $6L$ and the reserve $(13-t)P_1$ pays for the loss at $P_1$. Consequently the following margin must be nonpositive, even after **adding** $2(t+c)G_*+J_*$.

$$
 \min(a,0)(60-q)+(t+c)B_0-(11-t+c)X_0 .
$$

| $q$ | least $E$ | $t$ | $X_0$ | margin |
|---:|---:|---:|---:|---:|
|23|16|2|4|−36|
|24|18|2|1|93|
|25|18|2|5|125|
|26|18|2|19|59|
|27|20|3|0|57|
|28|16|3|7|−24|
|29|16|3|9|21|
|30|16|3|12|54|
|31|16|3|16|60|
|32|16|3|22|26|
|33|16|4|10|−16|
|34|16|4|11|27|
|35|16|4|12|66|
|36|16|4|13|101|
|37|16|4|16|87|
|38|16|4|19|68|

* At 23, $J_*\ge H-X$ because at most $X$ counted points have $k>2$. If $G_*=0$ use $2(H-X)$. Apply this **before** bounding $H$ above. The margin increases by at least $37-4=33$ plus $4G_*$, or by 66 when $G_*=0$.
* At 28, if $G_*\le3$ use $J_*\ge H-X$, increasing the margin by $32-7=25$. Otherwise $6G_*\ge24$ and (9) gives $X\le6$ by strictness.
* At 33, $G_*\ge4$ suffices directly. Otherwise $3J_*\ge4H-A_H$ by (7) and the pure savings. Use coefficients $-6+4/3$ on $H$ and $4-1/3$ on $A_H$ in (8). The latter still pays for $6L$. This increases the margin by $(4\cdot27-54)/3=18$.

All three give contradictions. Thus **$N\le59$**. This argument uses no conclusion about the signs on different restrictions.

## 6. Returns at other ranks

**Reusable lemma.** Suppose $U(k)$ is any absolute ceiling for unsignable induced domains of ambient rank at most $k$. Let a domain of order $N$ and ambient rank at most $r$ contain an unsignable subgraph $Q$. Consider any family of returns of $j$ points, with deleted sets $F_i$ including the roots. It suffices that each intrinsically safe set in $H_i=D-F_i$ lifts with those roots to an ambient-safe set. For every $i$,

$$
 |F_i|\ge N-U(r-j)\quad\text{or}\quad
 H_i\text{ is signable and } F_i\text{ hits every unsignable subgraph of }D .
 \tag{10}
$$

Indeed the intrinsic cap on $H_i$ is at most $r-j$. Apply the ceiling there with that graph as host. An untouched unsignable edge set contradicts a signing by restriction. If $M(r-j)$ bounds all orders at that budget, also $|F_i|\ge N-M(r-j)$, independently of signability. In particular, writing $e=M(r)-N$, the lower bound on $e+|F_i|$ is $\Delta_j(r)$, increased by $M(r-j)-U(r-j)$ when a witness survives and this increase is positive.

For an explicit test at **any** $x$ outside a fixed witness support, suppose no ambient bare neighbour of $x$ in $D$ is on that support and its supported neighbours are independent. Let $f$ be the maximum size of an independent set of ambient marked neighbours in $D$ containing all those supported neighbours. Delete $x$ and its neighbours in $D$ except such a maximizing set. The remaining selections can take $x$, since all retained spokes are marked and their ends independent. The entire witness survives. Hence

$$
 1+d_D(x)-f\ \ge\ N-U(r-1).
$$

The same test must pass for every witness on the **same** domain. With the intrinsic triple hits of 78 §1 one may instead minimize the total loss subject to missing the support. If that minimum exists it satisfies the same lower bound. This uses the recomputed markings on the remainder.

At twelve the earlier strict threshold $|F_i|<N-49$ improves to **$|F_i|<N-48$**. At 58 even loss nine is covered, at 59 even loss ten. Smaller losses are included. Every supported point has three independent marked neighbours, and some have four by (1) and the nine-point bound. Thus at 59 all the one-point returns retaining a maximum independent marked row give signable restrictions. At 58 all those with $h_v\ge9$ do. At rank eleven use $|F_i|<N-36$. These statements allow independent choices of retained rows.

Separate signings need not glue. For example, in the edge-minimal $Q$ itself all one-vertex deletions are signable and together cover every triangle. Compatible signs on shared edges would sign $Q$. More generally, for given signings of restrictions covering the triangles, allow a global flip per restriction. On each pair with common edges the relative sign must be constant on them, and these relative signs must multiply to $+1$ on every cycle of the overlap graph. These conditions suffice by propagating flips along a spanning forest, assigning uncovered edges arbitrarily. Thus for cheap returns covering every triangle of $Q$ at least one consistency test must fail on restriction to $Q$, for every choice of signings. We obtain the strict order gain from the common rows and both directions of the path count, without inferring a numerical loss merely from inconsistent signs.

## 7. Comparison and equality consequences

The graph in [sixty.txt](sixty.txt) is given by upper-neighbour lists, with the row label first. It is the graph of Nagda, Raghavan and Thakurta ([paper](https://arxiv.org/abs/2603.09172), [adjacency data](https://www.ramseygraphs.org/graph/3-13-60-1)). The checks below prove directly that it is triangle-free with independence twelve. This gives $M(12)\ge60$. The easier comparison just needs $N\le M(12)$ for unsignable hosts, since a signable host supplies a triangle-free comparison graph. Here we proved a strict unit of slack even at full order. Combining with 94 proves comparison through twelve. For a least failure the new deficit vector is

$$
 d(9)=14,\quad d(10)=9,\quad d(11)=4,\quad d(12)=1,\quad d(r)=0\quad(r\ge13).
$$

These are guaranteed deficits at smaller budgets, using the lower examples of 94 for $9,10,11$. The new absolute ceilings also apply before any least failure is chosen. A first failure has $C\ge13$, $n=M(C)+1$ and still $\Delta(C)\le C-4$ by the one-point return. Smaller-cap induction only transfers orders.

For the following extra equality exclusions use a second explicit example. On $\mathbb Z/150$ join differences
$\pm\{5,15,18,24,25,26,32,60,68,70,74\}$. The steps come from the complement of the first row of the [Coniglio et al. data](https://github.com/fabiofurini/ramsey-number-lower-bounds/blob/main/lower-bounds/certificates/R_3_24_graphSize_150.clq) for [this graph](https://www.ramseygraphs.org/graph/3-24-150-1). The verification uses these literal steps only. It proves $M(23)\ge150$, hence $M(24)\ge154$ and $M(25)\ge158$. No database verdict or exact Ramsey value is an input.

**Two shores.** By 94 (1), with $m$ the lesser actual rank, $j$ the unused rank and $a,b$ the two ranks, the separator has size at least

$$
 m+2+4j+\lfloor j/3\rfloor+d(a)+d(b)+[j=0].
$$

First omit the last unit to see that there is a separator label. At $j=0$ every separator label is blocked on at least one shore, since increasing both ranks would give a safe union. The blocked enlargement keeps an unsignable subgraph, earning the last unit. Thus at $m=9,10,11,12,\ge13$ the respective floors are $26,22,18,16,m+3$. **Fifteen is impossible**, with no restriction on separator marks. At sixteen $j=0$, the merge is exact, $m=12$ or 13 and exactly one shore has one more unit of deficit than prescribed. It blocks every label. For $m=12$ the other rank is at least 13, and $M(12)=60$ is forced, enlarging the smaller shore if necessary. The other rank cannot be 13. Indeed $M(13)\le M(12)+14$ by deleting a closed neighbourhood in a triangle-free extremizer, so $M(25)=M(12)+M(13)+13\le147$ would contradict the second example.

**Four components.** Only the application to whole nontrivial marked components requires minimizing marks globally at fixed $n,C$, to ensure unsignability by 94 §3. Neither secondary bare objective is used. In 94 (2) the weights for four anticomplete pieces are $0,1,1,2$. The new minima of $wa+d(a)$ are $0,13,13,25$. Including the prepared merge and one blocking unit gives $|X|\ge4+1+1+51=57$ for the joint outside neighbours of **any** tuple of tops. Equality would require zero unused rank, unit total slack over the new deficits, and descending ranks $a_0\ge13$, $a_1,a_2\in\{12,13\}$, $a_3=12$. Again $M(12)=60$ by blocking. The merge of the last two ranks would need to cost exactly the ordinary gain 13, with at most one extra unit available if we give up the prepared bonus in the final merge. But

$$
 M(12+a_2)>M(12)+M(a_2)+14
$$

by the two lower bounds at 24 and 25 and $M(13)\le74$. To see the contradiction directly, merge the first pair ordinarily, use a fresh extremizer for the last pair and merge the results ordinarily. The last gain is at least $a_2+a_3+1$, and the strict improvement more than pays for the single lost bonus. Thus even 57 is impossible and **$|X|\ge58$**. No argument here forces four pieces or a separator.

**Six crossing constraints.** Under the specific balanced residual hypotheses of 94 §6, $p=12$ is now impossible. The shifted triple argument at thirteen in 83 §5, as applied in 94 §6, gives $M(12)\le63$ under those hypotheses. Then $M(24)=2M(12)+13\le139$, contrary to 154. Hence $p\ge13$ and $C\ge27$ there. This uses the shifted estimate as a paper input only for this corollary.


## 8. Reproduction and hand-off to 111

**Paper scope.** Sections 1–5 prove the absolute ceilings by inequalities. The conversions from graphs to those inequalities, the returns and the transfers in §§6–7 are paper results. No signing choices are identified across deletions. No search for hosts or graph edits is involved.

**Finite checks.** [check.py](check.py) recomputes the row maxima over actual degrees and bare counts. It uses (2), (3) and (5) before the margin elimination, leaving 34 scalar rows at sixty. The range of orders ends before $A/8$ by $E>0$. It varies $H$ and uses the minimum $G_*$ in each of the three saving regimes, since increasing it only raises the demand in (6) and weakens the allowance in (9). It drops $L$ using $3t\ge6$ and uses the smallest possible $A_H+P_1$, then the smallest $P_1$. For the 33-point support, increasing $A_H$ by one can lower the rounded saving by at most one, less than its coefficient. The printed margins instead implement §5 directly.

For the 60-point lower bound one check tests every edge for common neighbours and counts all independent sets by increasing next vertex, keeping just the larger non-neighbours. A second parse tests every triple and enumerates maximal independent sets by Bron–Kerbosch in the complement. At each pivot, a new maximal clique must take the pivot or a non-neighbour of it, else it can be enlarged or was already covered. Both counts give **106,246** sets of size twelve and none larger, with 349 original edges.

Only the extra exclusions at sixteen, at 57 joint contacts and at $p=12$ in §7 use [large.cpp](large.cpp). Each of its two constructions checks triangle freedom at zero, sufficient by translations. The first fixes zero and seeks 23 further independent vertices among 127 candidates. It orders candidates by a greedy partition into cliques, branching on the last selected candidate. A prefix meeting fewer cliques than the remaining demand cannot suffice. Independently, rotate a shortest cyclic gap of a putative 24-set to start at zero. Its length $g$ is at most six, with five forbidden. The other 22 labels lie between $2g$ and $150-g$, miss both ends and have pairwise cyclic spacing at least $g$. The second check branches on including or excluding the largest label. Every disjoint forbidden pair forces a distinct omission. These searches reject all possibilities in 116,095,366 calls and 129,939,967 nodes respectively.

**Lean scope.** [Deficit104.lean](Deficit104.lean) imports only Init. In Erdos151.RamseyRelative.Deficit104, the theorem group_total proves the large-degree arithmetic of the group lemma. Theorem coarse proves the order and support reduction at twelve from the scalar inequalities. Theorem no_sixty excludes the entire residual system (6), (8), (9) with the stated savings, parity and small-support density. Its input Residue spells out those hypotheses. Lean does not extract them from the graph or check the Ramsey examples. No earlier Lean chain was rebuilt. The axiom reports contain only propext, Quot.sound and, for the last two theorems, Classical.choice.

From the root with Python 3.12, GCC 14 and Lean 4.33.1 run

~~~bash
set -eu
p=RamseyRelative/Parallel/104-deficit
out=$(mktemp -d)
python3 -B "$p/check.py"
g++ -std=c++17 -Wall -Wextra -O3 -march=native \
    -fsanitize=bounds,shift,builtin -fno-sanitize-recover=all \
    "$p/large.cpp" -o "$out/large"
"$out/large"
cp "$p/Deficit104.lean" "$out/"
(
  cd "$out"
  export LEAN_PATH=.
  lean -j2 -DwarningAsError=true -o Deficit104.olean Deficit104.lean
  leanchecker -v Deficit104
  leanchecker -v --fresh Deficit104
)
~~~

**First open implication and hand-off.** Use absolute ceilings $(25,36,48,59)$ and deficits at least $(14,9,4,1)$ at budgets nine through twelve. Replace the fifteen-cut and four-piece equality analyses as in §7. The next comparison case is thirteen. At its first failing order $N=M(13)+1\ge67$, (10) forces every one-point return of loss $<N-59$ to hit every unsignable subgraph. In particular loss at most seven already suffices. This does not force such a return missing one witness, nor a cut. The [rank-thirteen extension](Thirteen.md) excludes ten-edge groups and counts the no-contact set against every assignment. Its last two sections give the updated open cases and checks. Unrestricted comparison above twelve remains open.

**Provenance.** The isolated checkout uses the refreshed research/rr-94-synthesis commit 87c8681278f2e15bf684953322c1deff75651eba. At the source recheck it still matched the reference. The four historical inputs were read at the pins in §1. Direct Git transport failed TLS verification, so the GitHub connector supplied remote checks and publication. All additions are confined to RamseyRelative/Parallel/104-deficit/ on research/rr-104-deficit.
