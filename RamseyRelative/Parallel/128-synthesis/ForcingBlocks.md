# Forcing joint witnesses from a prescribed family

The previous [exterior bound](ExteriorLosses.md) applies once a joint witness exists. Here the starting data are just disjoint constraints, without an assumed common completion. One Ramsey test forces their completion. Another forces a whole batch of additional bare pairs. A separate test can force a new triangle as well as a pair. All tests use the same graph. They give sufficient conditions, not a guarantee that some family meets them.

## 1. Reverse the order test

Work in the [fixed relaxation](JointWitnesses.md) at a minimum-marked first failure of order $n=M(C)+1$. Its constraints $\mathcal H$ are the original bare pairs and the retained triangles. Its rank is $C$. Write $s$ for rank in this system. For any $D$ with $s(D)<C$, smaller-cap comparison gives $|D|\le M(s(D))$. All combinatorial arguments below also apply to the original unthinned system at its actual rank.

Choose any family $P$ of $b$ bare pairs and $q$ retained triangles whose union $U$ contains exactly these constraints, all disjoint. Allow the empty family. Set
$$
               r=b+2q,\qquad h=C-r,\qquad p=b+q.
$$
We have $s(U)=r$ so $h\ge0$. At $h=0$ the family is already jointly witnessed. Assume $h>0$.

Outside $U$ discard each vertex forming a constraint with points of $U$ alone. On the remaining vertices form a graph $L$ joining two points if they form a retained triangle with a point of $U$. Allow **any** independent set $A$ of $L$. Equivalently, no constraint in $U\cup A$ crosses the split. No restriction is placed on constraints inside $A$.

**Completion theorem.** For all such $A$, $s(A)\le h$. The family $P$ is jointly witnessed if and only if some such $A$ has $s(A)=h$. In particular it suffices that
$$
                        \alpha(L)>M(h-1).                         \tag{1}
$$
Indeed the ranks add on $U\cup A$. A size-$h$ independent set $K$ there on the exterior gives exactly $P$ on $U\cup K$, of order $C+p$. Conversely take the points outside $U$ of any joint witness. Finally every $M(h-1)+1$ vertices of $A$ contain an originally safe $h$-set by smaller-cap comparison. In deletion language the exact cost for this sufficient test is $n-\alpha(L)$, affordable up to $\Delta_{r+1}(C)$.

This costs one more rank step than the threshold for a direct contradiction $\alpha(L)>M(h)$ when $h<C$. It can therefore produce witnesses where the direct bound has no force. It gives a choice of core even after any prescribed $|A|-M(h-1)-1$ points of a qualifying $A$ are excluded.

## 2. Forcing further blocks in one completion

Fix such an $A$ and any independent $K\subseteq A$ of size $h$ in $\mathcal H$. For $z\in A-K$, count the constraints in $K+z$. There is at least one. Call $z$ a candidate if there is exactly one, denoted $f_z$. It may be a bare pair or a retained triangle. Let $Z$ be all candidates.

**Batch theorem.** A subset $Y\subseteq Z$ gives exactly $p+|Y|$ blocks on $U\cup K\cup Y$ if and only if there is no constraint there using at least two points of $Y$. In particular every independent set of $G[Z]$ works.

For the nontrivial direction the list of constraints is precisely $P$ and the $f_z$ for $z\in Y$. They are automatically disjoint. Otherwise one can hit them all with at most $p+|Y|-1$ points, leaving more than $C$ independent points. This uses actual coexistence on one enlarged set. It explains why no extra matching of the supports in $K$ is required. The reverse implication follows by counting the constraints. In the sufficient graph test, every pair within a constraint is adjacent in $G$.

For a quantitative version put $a=|A|$, $D=\max_{x\in A}\deg_{G[A]}(x)$, and $E_K=|E_G(K,A-K)|$. At least
$$
                        2(a-h)-E_K                                \tag{2}
$$
points have only one neighbour in $K$, hence are candidates with a bare pair. Indeed all remaining points need at least two incidences each. For $j\ge1$, put
$$
              B_j=(j-1)(1+\min\{D,M(j-1)\}).
$$
More than $B_j$ candidates of a chosen kind force $j$ new simultaneous blocks of that kind. Otherwise the candidate graph has independence at most $j-1$. Each neighbourhood is triangle-free, so has size at most $M(j-1)$. The closed neighbourhoods of a maximal independent set cover the graph, giving the stated bound.

**A test before the core is known.** If $a>M(h-1)$, sort degrees in $G[A]$ as $d_1\le\cdots\le d_a$ and put $l=M(h-1)+1$. There is a single completion satisfying
$$
                      E_K\le D_*:=\sum_{i=l-h+1}^l d_i.
$$
Take an originally safe $h$-set among the first $l$ vertices. Thus
$$
                    2(a-h)-D_*>B_j                               \tag{3}
$$
forces a joint witness with $b+j$ bare pairs and $q$ triangles. This is an existence test using only the seed, the free exterior and Ramsey orders. For example, writing $L_0=(C+\beta)/2$ with $\beta$ the maximum bare degree, (3) contradicts a first failure whenever
$$
 (b+j)(L_0-1)+q(2L_0-1-3(C-2)/8)>C(L_0+1)-M(C)-1
$$
by [the exterior incidence inequality](ExteriorLosses.md#4-a-global-ramsey-order-test).

## 3. A stronger test for the first additional block

There is useful extra structure at degree two. Suppose there is no candidate at the chosen $K$. Every exterior point of $A-K$ has at least two neighbours in $K$, and **those of degree exactly two have two bare contacts**. Two neighbours can supply at most one triangle, and a triangle edge cannot be bare. Thus there is no other way to supply two constraints.

In fact let $Z_i$ be the points with exactly $i\ge1$ neighbours in $K$, all contacts to $K$ bare. For every $0<t\le1$,
$$
              \sum_{z\in Z_i}
             \frac{t^i}{1+t^i\deg_{G[Z_i]}(z)}\le ht.              \tag{4}
$$
Choose each core point for deletion independently with probability $t$. Activate $z$ if all its core neighbours are deleted. In a uniform random ordering of the active points keep those preceding all their active neighbours. This is an independent set of $G$ which can be added to the surviving core, hence its size cannot exceed the number deleted. Adjacent points of $Z_i$ have disjoint core neighbourhoods by bareness. Conditional on activation of $z$, each neighbour is therefore active with probability $t^i$. The expected reciprocal of one plus the active degree is at least the reciprocal at the conditional mean by convexity. Summing proves (4). No mutual independence among the neighbours is needed.

At $i=2$ take $t=1/\sqrt{\max(1,D)}$. Then $|Z_2|\le 2h\sqrt{\max(1,D)}$. Consequently **absence of any additional block** implies
$$
                  3(a-h)\le E_K+2h\sqrt{\max(1,D)}.               \tag{5}
$$
Every point not counted by $Z_2$ now costs at least three incidences. If (1) is witnessed by $A$, substitute $D_*$ for $E_K$ in (5). Strict failure forces a new block, possibly a triangle. The numerical threshold is stronger than (2) when $a-h>2h\sqrt{\max(1,D)}$.

## 4. The residual obstruction

Take an inclusion-maximal joint family allowing both types of block. For every free $A$ as above and every constraint $f$ internal to $A$,
$$
                         \alpha(\mathcal H[A]-f)\le h .
$$
Otherwise an $(h+1)$-set with $f$ as sole constraint could be adjoined to $U$. In particular if $s(A)=h$ every top in $A$ must pass (5). For any $x\in A$ one may instead remove $x$ and a set hitting all but at most one constraint through $x$ outside $x$. The remaining order is at most $M(h-1)$, since an independent $h$-set there together with $x$ would have at most one constraint. This gives a direct forcing test even without knowing a top of $A$.

### One extra rank at a split

More generally split a free exterior region into nonempty parts $A_i$ with no constraint internal to their union crossing the split. For $s_i=s(A_i)$ put $\epsilon_i=1$ if deleting some internal constraint raises $s_i$, and zero otherwise. At a maximal joint family,
$$
                     \sum_i s_i+\max_i\epsilon_i\le h.
$$
Indeed combine a best one-constraint deletion in one piece with independent maxima in all others. Only one extra unit is justified without further information. For example a single bare pair as one piece charges two units and a lone retained triangle charges three. Thus for $h\ge2$ and any bare edge $xy$ in $A$,
$$
                   |A|\le\deg_{G[A]}(x)+\deg_{G[A]}(y)+M(h-2).
$$
The common nonneighbours in $A$ have rank at most $h-2$ and the two open neighbourhoods are disjoint. The same argument uses $M(h-3)$ outside the closed neighbourhood of a retained triangle when $h\ge3$.

### A batch before its constraints are known

The following counting argument applies when the rank of the remainder is known. Its order-only version needs the correction below. Choose **any** nonempty $J\subseteq A$ of size $j$ and $R\subseteq A-J$. Count once each constraint contained in $R\cup J$ meeting $J$, and suppose the count is at most $j$. The constraints need not be preassigned to vertices of $J$. If $s(R)=h$, adjoining $J$ to **any** independent $h$-set of $R$ gives $j$ further joint blocks. Indeed the enlarged selection in $A$ has size $h+j$, so hitting its constraints requires at least $j$ points. All $j$ records must occur and they must be disjoint. Every point of $J$ lies in one of them, since each meets $J$. Each therefore uses exactly one point of $J$ and its other one or two points are compulsory in every such $h$-set.

**Correction.** The earlier order-only proposal $|R|>M(h-1)$ cannot supply two or more new blocks. Under that hypothesis the preceding argument forces $J$ independent and the records disjoint. Delete one point in $R$ per record. All of $J$ can then return, so $|R|\le M(h-j)+j\le M(h-1)$ for $j\ge2$, a contradiction. See [the sharp batch boundary](BatchBoundary.md) for the attainable threshold, the common-maximum test and the counterexample to simultaneous occurrence at equality. For $j=1$ the old threshold remains attainable.

If no seed can be enlarged by these tests, there can still be many private witnesses on different sets. The unresolved obligation is to force one sufficiently large simultaneous family, or to use this residual resistance to reduce the original cap. [Checks](forcing_blocks.py) verify the local mechanisms on below-order graphs. The order implications are paper proofs.
