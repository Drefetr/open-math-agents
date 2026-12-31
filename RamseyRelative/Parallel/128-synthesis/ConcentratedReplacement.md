# Replacing a concentrated region at its Ramsey price

[FractionalColumns](FractionalColumns.md) gave a real-valued order gain when all large selections concentrate on one small region. Here is an **integer** replacement test. Install a Ramsey graph on that region, keeping selected contacts to its exterior. The template bounds how much of the region can be used. The old concentration theorem then gives a uniform margin against *every* possible excess. The remaining issue is how much of this margin is consumed when contacts compete.

## 1. The opening and the margin

Use a maximum-order graph $G$ at the least failing cap $C$, with $n=L(C)>M(C)$. Write $V=N\sqcup T\sqcup X$. Suppose every originally safe $S$ avoiding $N$ satisfies
$$
          |S\cap T|\le h\quad\Longrightarrow\quad |S|\le C-D-1.       \tag{1}
$$
Assume $0\le D<C$. Safety excludes original bare edges and triangles. In the failed-column application take exactly the sets of [FractionalColumns, Section 1](FractionalColumns.md#1-a-uniform-bound-including-at-full-demand) and $h=r/8$. Choose
$$
  |T|\le M(h),\qquad 1\le d\le D+1,\qquad |N|< n-M(C-d).
$$
Take any triangle-free $F$ on $T$ with $\alpha(F)\le h$, for instance by restricting an extremizer and permuting its labels. Set
$$
               c=C-d,\qquad g=D+2-d.
$$
At the linear pool scale and sufficiently small fixed $\kappa$, the order condition on $T$ holds by $|T|\le5\kappa n$ and Ramsey growth. Since $|N|\le2(C+1)$, one may take $d=O(\sqrt{C\log C})$ with $M(d)>2(C+1)$ by the same growth and use disjoint union. This choice needs $D+1\ge d$. In particular a linear failed allowance leaves a linear margin $g$. At other scales use the actual jump.

Keep $G[X]$, replace $G[T]$ by $F$, and choose crossing edges from the original contacts subject to
$$
       K_x\subseteq A_x=N_G(x)\cap T,\qquad K_x\text{ independent in }F
                  \qquad(x\in X).                                    \tag{2}
$$
Here $K_x$ is the new neighbourhood in $T$. All template edges are bare. There is no four-clique using two template vertices, and one using just one would already have existed. Original bare edges in $X$ and retained original bare crossing edges stay bare. The output has order greater than $M(c)$, so by smaller-cap comparison it contains a safe set $U\sqcup J$ of size $c+1$ with $U\subseteq X$ originally safe and $J\subseteq T$ independent in $F$.

For **every** such pair of sets of total size $c+1$, even before choosing the contacts, the original conflicts in $U\cup J$ have transversal number at least $g$. Indeed removing fewer than $g$ points leaves more than $C-D-1$ points using at most $h$ labels, contradicting (1) if safe. In particular $g\le |J|\le h$. This is why an arbitrary failed installation here must lose many constraints at once.

## 2. The two ways to spend the margin

For such a pair draw $B$ on $J$ by taking one pair of labels from every original conflict in $U\cup J$ containing at least two labels. Include no other edges. The projection is arbitrary. Draw $L$ between $J$ and $U$ using **missing** original contacts $tx$ with $t\notin K_x$ that participate in some original conflict there having just one label.

For every installation there is one pair as above for which, simultaneously for every projection and every $I\subseteq J$,
$$
       \boxed{\quad |J-I|+\tau(B[I])+\nu(L[I,U])\ \ge\ g .\quad}         \tag{3}
$$
Here $\tau$ denotes vertex cover and $\nu$ matching number. Use the actual output excess. Every old single-label conflict there has lost a contact, since otherwise a bare edge or a whole triangle survives. Delete $J-I$, a cover of $B[I]$ and a minimum bipartite cover in $L[I,U]$. This hits all original conflicts. Apply the margin and König's theorem.

In particular one can take $I=J$ or any independent set of $B$. The matching uses distinct exterior points and distinct labels of that same excess. Under inclusion-maximal choices in (2), each lost $tx$ has an actual rival $t'\in K_x$ adjacent to $t$ in $F$, necessarily outside $J$. Thus if the old multiple-label conflicts can be hit at cost $a<g$ in $J$, at least $g-a$ distinct exterior points must simultaneously support competition. A rival may be shared.

## 3. A product test for making the choices simultaneously

There is a product formula for the crossing tests of an individual excess, including support loss. For each $x$ orient each edge of $F[A_x]$ independently with arbitrary biases, also independently across $x$. Keep the sinks, including isolates. Optionally thin the retained contacts by independent coins of arbitrary biases. This always gives (2). Every deterministic choice (2) is attainable by orienting towards its retained vertices and thinning the others away.

For each $t$ let $P_t=N_G(t)\cap X$. Its random row $R_t=\{x:t\in K_x\}$ has independent memberships with probabilities
$$
   p_{tx}=\Pr(\text{pass thinning at }tx)
       \prod_{s\in A_x\cap N_F(t)}\Pr(s\to t\text{ at }x)
                        \qquad (x\in P_t).
$$
Crucially **the entire rows for all labels of one independent $J$ are independent**. An orientation coin shared by two such rows would be the edge between their labels. This does not assert independence between different candidate excesses.

For a row $R\subseteq P_t$ let $I_X(R)$ be the isolated vertices of $G[R]$. Write $b_t(U)$ for the probability that
$$
           U\cap I_X(R_t)=\varnothing,\qquad
           U\cap R_t\text{ is independent in }G.                     \tag{4}
$$
This is a single-row polynomial, summing $\prod_{x\in R}p_{tx}\prod_{x\in P_t-R}(1-p_{tx})$ over passing rows. For $U$ originally safe there is one more issue. An edge of $G[U]$ with no tip in $X$ needs a retained tip in $T$, **possibly outside $J$**. Drop this requirement for an upper bound. When every edge of $G[U]$ has a tip in $X$, the probability that $U\cup J$ is safe is exactly $\prod_{t\in J} b_t(U)$. Indeed a crossing edge has no tip in $T$, so (4) tests exactly its bareness and selected crossing triangles.

For each independent $J$ in the size range above take the originally safe $U\subseteq X$ of size $c+1-|J|$. Retain just one representative per distinct vector $(U\cap P_t)_{t\in J}$. Within a vector all tests (4) are identical, including the isolation test using unselected points of $P_t$. We obtain for **every** template and bias choice
$$
          \boxed{\quad 1\ \le\
             \sum_{J}\ \sum_{U\ {\rm representative}}
                    \prod_{t\in J} b_t(U).\quad}                    \tag{5}
$$
A strict reverse inequality constructs a smaller-cap recovery by the union bound. One may first delete entire vectors for which no member can pass (3), using all potentially missing contacts for $L$. Alternatively, for any $t$, disjoint single-label witnesses at $t$ give
$$
 b_t(U)\le \prod_{Q}\left(1-\prod_{x\in Q}p_{tx}\right),
$$
where $Q$ ranges over disjoint singletons of original bare neighbours in $U$ and pairs in $U$ forming original triangles with $t$. This estimate can lose the new bare edges detected by (4).

### Counting each label set once

There is a stronger version without a sum over overlapping exterior events. For a fixed $J$ write $\mathcal U_J$ for its representatives, and $b_t(\mathcal A)$ for the single-row probability of passing (4) for every $U\in\mathcal A$. In (5) replace the entire inner sum by
$$
   \sum_{\varnothing\ne\mathcal A\subseteq\mathcal U_J}
    (-1)^{|\mathcal A|+1}\prod_{t\in J} b_t(\mathcal A).             \tag{6}
$$
This is inclusion-exclusion on the same independent rows. In particular it lies in $[0,1]$ even when the first-moment sum is enormous. It is the exact probability of passing the crossing tests for at least one exterior choice. For independent $X$ it is the exact probability of an excess with label set $J$.

A cheaper upper bound on (6) subtracts just the pair intersections on any forest on $\mathcal U_J$ from the original inner sum. At each realization the induced forest on passing events has at most their number minus one edges if nonempty. Thus any one forest per $J$ suffices, with arbitrary overlap between different forests. None of these identities requires independence between different exterior choices.

## 4. Keeping internal edges as well

We can remove the automatic charge for discarded internal conflicts. In this variant fix $F$ as before and work on $X\cup T$. Keep $G[X]$ and all template edges. On the remaining original edges (those touching $T$ and not already in $F$) perform two operations.

* Forbid an edge whose ends have a common neighbour in $F$. These are compulsory losses.
* On the remaining edges form a graph $Q$ with one vertex per edge. Join two edges if they meet and their other ends are adjacent in $F$. Keep any independent set in $Q$.

These rules are exactly what is needed to keep every template edge bare. A triangle with two template edges is excluded by the first rule, one with a single template edge by the second. The two other edges of such a triangle both touch $T$. All surviving triangles are original, hence there is no four-clique and retained original bare edges stay bare.

Take a maximal independent set in $Q$. In any output excess $W=U\cup J$ of order $c+1$ as above, form $L_W$ from all missing original edges inside $W$. Every original conflict there loses an edge. Thus
$$
             \tau(L_W)\ge g,\qquad \nu(L_W)\ge\lceil g/2\rceil.       \tag{7}
$$
Indeed a cover of the missing edges kills every old conflict, and the endpoints of a maximal matching form a cover. Each matched edge $ab$ has an actual outside point $z\in T-J$ making a triangle if $ab$ were restored. Either $az,bz$ are both template edges or one is a template edge and the other is retained original, by maximality. The point lies outside since $J$ is independent in $F$. Points $z$ may repeat. Thus the earlier internal cost now also needs witnesses.

There is a uniform version allowing an adversarial choice of which old edges to protect. For any independent set $P$ of $Q$, extend it to a maximal one. Delete from the candidate list of losses all protected edges and all edges neither compulsory nor incident in $Q$ to a possible retained competitor. In **some** candidate $W$ the remaining list must still support (7), including the outside-point condition. For example if $Q$ has no edges and the compulsory losses have matching number below $\lceil g/2\rceil$, the replacement pays. One need only check matching number on independent template selections together with their exterior, even if globally there are many compulsory losses.

### A probability bound using all original conflicts

Orient the edges of $Q$ independently with arbitrary biases and keep its sinks. For a vertex $e$ of $Q$ write $p_e$ for the product of inward probabilities. Set $p_e=0$ for compulsory losses and $p_e=1$ on $G[X]$. For any candidate $W$ the retention indicators of **all** original edges inside $W$ are independent. Indeed none belongs to $F$, and a clash between two would require an edge in $F[J]$. Thus no orientation coin is shared inside $W$.

Let $\mathcal D_W$ be the family of original conflicts inside $W$, regarded now as sets of edges. Write $E(A)$ for the union of edge sets in $A\subseteq\mathcal D_W$. With $W$ ranging over all size $c+1$ candidates with $U$ originally safe and $J$ independent in $F$, we have
$$
  1\le\sum_W\ \sum_{A\subseteq\mathcal D_W}
          (-1)^{|A|}\prod_{e\in E(A)}p_e
    \ \le\ \sum_W\exp\left(-\sum_{B\in\mathcal P_W}
                                 \prod_{e\in B}p_e\right),          \tag{8}
$$
for arbitrary edge-disjoint subfamilies $\mathcal P_W$ of original conflicts. The middle term counts in expectation candidates retaining no whole original conflict, necessary for output safety. Newly bare edges can reject further candidates. The right inequality uses independence on the disjoint subfamily. Each $W$ admits even a vertex-disjoint family of size at least $\lceil g/3\rceil$, by the margin and maximal packing. The products can nevertheless be small.

In fact the middle expression **minimized over all biases** vanishes exactly when some independent retention meets every candidate by a whole original conflict. One direction uses deterministic orientations towards protected vertices, extending to a maximal independent set. For the other direction, zero expectation leaves no missed candidate. This equivalence concerns the old-conflict certificate only. It does not discard the distinction between that certificate and intrinsic output safety.

## 5. A separation and the outstanding problem

Take independent $T$ of size $2h$, independent $X$ of size $h$, and all crossing edges, with $h\ge3$. Then $C=2h$, $N=\varnothing$, $D=h-1$, and (1) holds. Put a perfect matching on $T$. Number the pairs and the exterior points from $1$ to $h$. At point $i$ keep the first end of pair $i$ and the second end of every other pair. The output is triangle-free. With one exterior point an independent set can take $h$ labels. With $u\ge2$ exterior points there are just $h-u$ pairs with an available end. Thus the new rank is **exactly $h+1$**, optimal for this template since one exterior point always leaves one end of each pair. Always keeping the same ends instead gives rank $2h$. Every exterior point had competition on every template edge, yet a simultaneous choice saves $h-1$ ranks at unchanged order. This control is below Ramsey order and does not meet the smaller-cap order hypothesis.

The open question is whether an actual failed column permits a template and contact choices preventing every excess. With internal retention, every failure needs the simultaneous matching of losses in (7). Fractional gain alone has not excluded these matchings. [Checks](concentrated_replacement.py) verify the construction, products and margin on finite controls.
