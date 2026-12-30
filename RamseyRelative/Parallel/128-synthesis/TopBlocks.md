# Joint return blocks on one maximum safe set

**Result.** The proposed mean bill is exact. There is a computable sufficient bound using just forced owners and the common tips of outsider pairs. It constructs one family of blocks before averaging. Choosing the returned subset and its blocks together gives a stronger test with an exact independent-set formulation. Maximum-set exchanges determine the entire possible singleton contribution to the fixed-family average. The gap between the two averages can grow without bound.

Use [successive returns](SuccessiveReturns.md) with the original conflicts frozen in one minimum-marked first failure $G$ of order $M(C)+1$. Write $M(b)=R(3,b+1)-1$. Fix one maximum safe $T$ of size $C$ and $O=V(G)-T$, $n_O=|O|$. Safety excludes original bare edges and triangles. No graph edges are changed.

## 1. Exactly which blocks preserve the other pivots?

For each outsider $w$ put
$$
 F_w=\{i\in T:iw\text{ is bare}\}\ \cup
      \bigcup_{\{i,j\}\subseteq T:\ ijw\text{ is a triangle}}\{i,j\}.
$$
This is nonempty since $T+w$ is unsafe. For distinct outsiders $w,z$ put $D_{wz}=\{i\in T:iwz\text{ is a triangle}\}$. Specify the owners $A_w\subseteq T$ of $w$. The block of $i$ consists of $i$ and exactly the outsiders it owns.

The exact conditions for hitting every conflict through each pivot outside that pivot, while preserving the other pivots, are
$$
 F_w\subseteq A_w,\qquad D_{wz}\subseteq A_w\cup A_z.                 \tag{1}
$$
The first constraint includes **both** ends of a top edge with tip $w$. The second is the only choice left. This exhausts all forbidden sets meeting the top. No individually cheapest unrestricted cover is assumed to preserve $T$.

Keep $B\subset T$ of size $b=C-d$ with $1\le d<C$. Return $T-B$ by deleting its blocks. The remaining vertices are
$$
 B\ \cup\ X_B,\qquad X_B=\{w:A_w\subseteq B\}.
$$
Every ambient safe subset there can take all of $T-B$ back together by (1). The ambient rank is exactly $b$ since $B$ itself is safe. The intrinsic rank is at most $b$. Hence in a first failure
$$
                 |X_B|\le K_b:=M(b)-b.                              \tag{2}
$$
A violation leaves order at least $M(b)+1$, or equivalently costs at most $\Delta_d(C)=M(C)-M(b)$. This extends [the private neighbourhood calculation](PrivateRestoration.md) by allowing incident outsiders to stay when another outsider covers the conflict.

For a uniform $B$ write $p_j=\binom{b}{j}/\binom{C}{j}$, zero for $j>b$. With $m(w)=|A_w|$, the expected bill is
$$
 d+n_O-\sum_w p_{m(w)}
 =d+\sum_w\left(1-\frac{\binom{C-m(w)}d}{\binom Cd}\right).
$$
In fact **strictly less than $\Delta_d(C)+1$** suffices by integrality. Equivalently it suffices that the mean survivor count exceed $K_b$.

## 2. One common choice of blocks with a calculable guarantee

Discard a pair requirement at $i$ if either outsider already has $i$ as a forced owner. Write
$$
 E_{wz}=D_{wz}-(F_w\cup F_z),\qquad f_w=|F_w|.
$$
Choose one uniformly random ordering of all outsiders. Assign **all** residual requirements of each pair to the later endpoint. The resulting blocks satisfy (1) for all $B$ at once.

For $p_{f_w}>0$ define
$$
 \lambda_w=\sum_{z\ne w}\left(1-\frac{p_{f_w+|E_{wz}|}}{p_{f_w}}\right).
$$
Then a first failure must satisfy
$$
             L_b:=\sum_{w:p_{f_w}>0}\frac{p_{f_w}}{1+\lambda_w}
                       \le K_b.                                      \tag{3}
$$
Indeed condition on $F_w\subseteq B$. For fixed $B$, $w$ survives exactly when it precedes every $z$ with $E_{wz}\not\subseteq B$. With $h$ such neighbours the chance is $1/(1+h)$. The conditional mean of $h$ is $\lambda_w$, since the residual labels are disjoint from $F_w$. Convexity gives (3) after averaging over $B$ and the order. Thus if $L_b>K_b$ some **fixed** ordering has mean bill below $\Delta_d(C)+1$. This argument needs no independence between different tips or different outsiders.

There is a sharper obstruction using the same orders. Before ordering, give each outsider an independent exponential clock of any positive rate $r_w$ and order by increasing clock. The first clock in a set belongs to $w$ with probability its rate divided by the sum of the rates, by integrating the exponential densities. The proof of (3) now weights each summand of $\lambda_w$ by $r_z/r_w$. The inequality must hold for every common rate vector. This permits favouring outsiders with few forced owners.

## 3. Choose one subset and its blocks jointly

Put $V_B=\{w:F_w\subseteq B\}$. On $V_B$ form $J_B$ with edge $wz$ whenever $D_{wz}\not\subseteq B$. Then
$$
                \max_{\text{blocks satisfying (1)}}|X_B|=\alpha(J_B).
                                                                         \tag{4}
$$
Every surviving pair must avoid an edge of $J_B$. Conversely give an independent set in $J_B$ only owners in $B$ (give it all of $B$ if necessary), and give every other outsider all of $T$. Conditions (1) hold. Unnecessary owners can be discarded. One winning $B$ supplies a single valid block family. No claim is made that different optimizers agree.

This yields a stronger contact price. Define
$$
 W_b=\sum_w p_{f_w},\qquad
 H_b=\sum_{\{w,z\}\subseteq O}
   \left(p_{|F_w\cup F_z|}-p_{|F_w\cup F_z\cup D_{wz}|}\right).
$$
These are the mean vertex and edge counts of $J_B$. Every first failure satisfies
$$
                  2H_b\ge W_b(W_b/K_b-1).                           \tag{5}
$$
In fact the vertices earlier than all their neighbours in a random ordering form an independent set. Thus $K_b\ge\alpha(J_B)\ge\sum_w 1/(1+\deg_{J_B}w)$ over its vertices. Cauchy gives $|V_B|^2\le K_b(|V_B|+2|E(J_B)|)$, and averaging proves (5). A violation finds an affordable subset by (4). Unlike (3), a pair here costs nothing if the other outsider is already excluded by a forced owner.

Equivalently, for **every** $X\subseteq O$ put
$$
 U(X)=\bigcup_{w\in X}F_w\ \cup\ \bigcup_{\{w,z\}\subseteq X}D_{wz}.
$$
When $0<|U(X)|<C$ one needs $|X|\le M(|U(X)|)-|U(X)|$. This is equivalent to all the tests (4) with threshold $K_b$, by taking $B=U(X)$ in one direction and using monotonicity of $M(b)-b$ in the other. It is the precise obstruction for this block construction.

## 4. What actual top exchanges allow

A forced singleton $F_w=\{i\}$ is exactly a bare edge $iw$ with $T-i+w$ safe. For each pivot $i$ there is at most one such $w_i$. Indeed any two distinct one-point completions of $T-i$ must be adjacent, since otherwise both could be added. The three completions $i,w_i,z$ would give a triangle on the bare edge $iw_i$. Thus a bare swap excludes **every** other swap at that pivot.

Form a graph $Q$ on the existing $w_i$, joining two when they have a nonempty $D_{w_iw_j}$. No such tip can be $i$ or $j$ by bareness. The largest number of simultaneous actual multiplicities one is exactly $\alpha(Q)$. Two adjacent candidates cannot both remain singletons by (1), and any independent family can retain its forced singletons while all other outsiders take all owners.

For example take the [fixed erasure witness](CrossingErasures.md) $S_e$ for a mark $e=xy$, and use the single top $T=S_e-x$. Its actual marked swap at $y$ excludes a bare swap there. The forced owners of $x$ are exactly $y$ and all common tips of $x,y$ in $S_e$. If there is only one such tip $t$, replacing $t$ by $x$ also gives a top, excluding a bare swap at $t$. These statements do not combine different witnesses into one top.

For $b\ge1$ the mean survivor count of any fixed family is at most
$$
 n_O p_2+\alpha(Q)(p_1-p_2)
       -\sum_{w:f_w>2}(p_2-p_{f_w}).                                \tag{6}
$$
This follows by splitting off the multiplicity-one terms and charging forced multiplicities above two. In particular if (6) is at most $K_b$, the **fixed-family mean** cannot prove descent at this $b$ even with optimal covers. A successful individual subset is still possible. In the opposite direction, for every safe $X\subseteq O$ one has $|\bigcup_{w\in X}A_w|\ge |X|$, since $X$ can be combined with all nonowners. Thus for every competing top $T'$ the outsiders $T'-T$ match into $T-T'$ by ownership. For the restricted Hall condition combine any subset of those outsiders with $T\cap T'$ and all their nonowners in $T-T'$.

### An upper bound on the active contacts

Write $s_w=|N_G(w)\cap T|$. For adjacent outsiders $w,z$ there is always a point of $F_z$ **outside** $N_G(w)$. A bare neighbour of $z$ cannot see $w$. Otherwise take a top edge forcing $z$. Both ends cannot see $w$, by $K_4$ exclusion. This uses maximality of the same $T$ to ensure $F_z$ is nonempty.

Consequently a contribution of $wz$ to $H_b$ requires $B$ to contain $F_w$ and at least one specific additional point outside $N_G(w)$, while missing some point of $E_{wz}\subseteq (N_G(w)\cap T)-F_w$. Its probability is at most $p_{f_w+1}-p_{s_w+1}$. There are at most $\deg(w)-s_w$ possible neighbours. Applying this at both ends gives the two-sided test
$$
 W_b(W_b/K_b-1)\ \le\ 2H_b
 \le\sum_w(\deg(w)-s_w)(p_{f_w+1}-p_{s_w+1}).                       \tag{7}
$$
Here $\deg(w)\le C$ because its entire neighbourhood is safe. Also $\sum_w s_w\le C^2-2|E(G[T])|$ by counting top degrees. If the outside terms of (7) are reversed strictly, a reduction follows without constructing any $J_B$. When most outsiders already have many forced owners, $W_b$ itself can be too small for this comparison to give information.

One can keep the bound vertex by vertex. Write $a_w=p_{f_w}$ and let $h_w$ be the sum of the probabilities in $H_b$ on pairs incident to $w$. Conditional on $w\in V_B$, its expected degree in $J_B$ is $h_w/a_w$. Applying convexity separately at each vertex yields
$$
 K_b\ \ge\sum_{w:a_w>0}\frac{a_w^2}{a_w+h_w}
 \ \ge\sum_{w:a_w>0}
 \frac{a_w^2}{a_w+(\deg(w)-s_w)(p_{f_w+1}-p_{s_w+1})}.               \tag{8}
$$
The first sum dominates the bound in (5) written as $W_b^2/(W_b+2H_b)$ when $W_b>0$, by Cauchy. It also dominates (3) with uniform rates since $h_w/a_w\le\lambda_w$. The last sum is a sufficient test using only the triples $(f_w,s_w,\deg(w))$ and Ramsey order. If it exceeds $K_b$, some $B$ works. This conclusion allows the blocks to be chosen for the winning subset.

## 5. The two averages can differ by an unbounded amount

Use $h$ disjoint copies of the following graph. The top points are $i,j,k$, the outsiders $w,z$, and the only edges are bare $iw,jz$ and the triangle $kwz$. The bare edges give cap at most three per copy, attained by the displayed top. Here $F_w=\{i\}$, $F_z=\{j\}$, and $k$ must own at least one outsider. The best fixed mean per copy is $p_1+p_2$ with $C=3h$. By (4) the adaptive mean is $2p_1-p_2+p_3$, subtracting one precisely when $i,j$ are kept and $k$ is not. The total gap is
$$
 h(p_1-2p_2+p_3)=h\,\Pr(i\in B,\ j,k\notin B).
$$
For $b=\lfloor C/2\rfloor$ this is asymptotic to $h/8$. This control is excluded by order since $5h<2C\le M(C)$.

The missing step is a sufficiently strong universal upper bound on forced ownership or on the pair contacts that remain active after forced exclusions. Neither follows here from the matching condition. A surviving first failure must obey (3) and (5) at every depth on the same top and the exact expansion following (4) on every outsider subset. No general contradiction is proved.

[Local verification](top_blocks.py) checks these reductions. The symbolic results are paper proofs.
