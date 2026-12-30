# Returning six roots after paying only two pair rows

Use the minimum-marked first failure and ambient pair rows of [Surrogates §1](Surrogates.md). The following paper argument rules out **three disjoint edges of ambient loss nine in a single link**. It allows chords, weak edges and any multiplicity of a crossing. The replacement itself does not need a price bound on the third pair.

On the alternating cycle $x,u,y,v,w,l,x$ keep the four private tips of $ux$ in the exterior. A tip is a common neighbour of the ends of an edge. The key choice is to assign **every** surviving tip of $vw$ to the same class, including any that are also tips of $ux$. When this class is used, the choice of which end of $vw$ to omit can depend on which of $u,x$ is being restored. This recovers $4+15=19$ vertices without requiring any particular triangle witness to disappear.

## 1. A test on the union of two rows

Take two disjoint marked edges $yv,wl$ with ambient rows $X_j,X_k$. Write
$$
 X=X_j\cup X_k,\qquad R'=V(G)\setminus X,\qquad L=|X|.
$$
Suppose the only possible active crossing in this two-pair test is $vw$. In other words, a triangle on a vertex in $R'$ and one endpoint of each pair must use $v,w$. Choose any two further distinct vertices $u,x$ in $X$ such that all six roots together are safe in $G$.

For $ab$ write $T_{ab}=N_G(a)\cap N_G(b)$. Form four disjoint exterior classes
$$
\begin{aligned}
 H &= R'\cap T_{vw} &&\text{if }vw\text{ is an edge, and }\varnothing\text{ otherwise},\\
 Q &= (R'\cap T_{ux})\setminus H,\\
 A &= (R'\cap N_G(u))\setminus(H\cup Q),\\
 B &= (R'\cap N_G(x))\setminus(H\cup Q).
\end{aligned}
$$
Here the two last classes are disjoint by the definition of $Q$. In particular the common neighbours of $u,x$ on the opposite crossing belong to $H$ alone.

**Theorem.** Suppose $A,B,Q$ are independent and every edge from $u$ or $x$ to $H$ is marked in $G$. Then $L\ge16$.

The set $H$ is automatically independent by $K_4$-freeness. When $ux$ is an edge the same holds for $Q$. No restriction on bare contacts in $A,B$ is needed.

## 2. The fifteen sites

Keep $G[R']$ and install a triangle-free graph $F$ on sites $0,\ldots,14$. The full symmetric neighbour masks in order, using bit $i$ for site $i$, are

~~~text
23058 9505 6472 18052 8641 706 17460 2104 16406 8233 4170 8325 1029 2578 329
~~~

For each exterior class join it completely to the indicated sites. There are no other new edges.

| Exterior class | Sites | Site mask |
|---|---|---:|
| $A$ | 1, 6, 7 | 194 |
| $B$ | 4, 5 | 48 |
| $H$ | 8, 9, 10, 11 | 3840 |
| $Q$ | 12, 13, 14 | 28672 |

Each group of sites is independent. The classes are disjoint and independent, so no triangle uses a site. In particular the graph is $K_4$-free, every new edge is bare and the old marks are precisely those on the induced remainder. This is the same projection as in [Reopening §1](Reopening.md). Here we choose the restored roots after seeing the exterior selection.

For an intrinsically safe exterior selection $E$ say it hits a class when their intersection is nonempty. Delete from $F$ the site groups of all hit classes. The allowed independent site count is bounded as follows.

| Condition | Upper bound |
|---|---:|
| Neither $H$ nor $Q$ hit | $6-$ number of classes hit among $A,B$ |
| $Q$ hit and $H$ missed | 4 |
| $H$ hit and $Q$ missed, at least one of $A,B$ missed | 4 |
| $H$ hit and both $A,B$ hit | 3 |
| Both $H,Q$ hit | 3 |

For the finite check, the independence numbers after deleting the groups of a hit mask on $A,B,H$ in increasing mask order are $6,5,5,4,4,4,4,3$. Deleting $Q$ alone gives four and deleting $H,Q$ gives three. [private.py](private.py) tests the graph and all sixteen hit masks by enumerating independent sets and by a separate deletion recurrence. Run `python3 -B private.py` in this directory. No search or optimality assumption is needed.

**Sharpness for this profile.** With the four groups pairwise disjoint, no larger triangle-free site graph satisfies the table. After deleting the groups $A,B,H$, the independent group $Q$ remains, so it has size at most three. After deleting $A,B$, the independent group $H$ remains, so it has size at most four. Deleting $H,Q$ leaves at most eight vertices. Indeed a triangle-free graph on nine vertices with no independent four-set would have maximum degree at most three and at most five nonneighbours per vertex, since any six nonneighbours contain an independent triple. A cubic graph of odd order is impossible. The three bounds sum to fifteen. This argument concerns only the displayed table with disjoint site groups.

## 3. Restoring the roots

The exterior part $E$ of a safe selection is ambient-safe in $G$. Each of the two paid pairs returns to $E$ individually. They can return together whenever $H$ is missed. If $H$ is hit, omitting either $v$ or $w$ still returns three roots. This already pays the cases with $Q$ hit, and the case when all of $A,B,H$ are hit.

When neither $H$ nor $Q$ is hit, return both pairs. Also return $u$ if $A$ is missed and $x$ if $B$ is missed. Each extra root returned has no neighbour in $E$ and the six roots are safe together.

It remains to pay four roots when $H$ is hit, $Q$ is missed and one of $A,B$ is missed. Choose the extra root $r$ corresponding to a missed class, $u$ for $A$ or $x$ for $B$. Its selected exterior contacts all lie in $H$. They are independent and their spokes to $r$ are marked. No point of $H$ can see $y$ or $l$, since it would be a common neighbour of an original pair outside that pair's row. Hence a two-root conflict through $r$ and $E$ can use only $v$ or $w$ among the original roots. As $vw$ is an edge, $r$ cannot see both by safety of the six roots. Omit the one it sees, or either one if it sees neither. Return the other three original roots and $r$.

In each case $E$ accepts at least as many roots in $G$ as there are selected sites. This proves the original safe cap for the replacement. The new order is $n-L+15$ and the number of marks strictly decreased, since the original marked pairs have disappeared and no marks were created. If $L\le15$, restricting to $n$ vertices contradicts minimum marks. This proves the theorem.

## 4. Excluding the alternating six-cycle of loss nine

Suppose three disjoint pairs in one link have ambient loss nine. The structure needed from [Surrogates §3](Surrogates.md) also follows by a short argument avoiding the eighteen-site graph. Fix a minimum ambient row for each pair. Their six roots are safe since they share a neighbour. Each two-pair test needs at least one active crossing, since the rows share the hub and $17<1+\Delta_4$. Every active crossing forces the reciprocal endpoint memberships proved in Surrogates.

If every two-pair test has two active crossings, all three rows contain the hub and all six roots. Their union costs at most $7+3\cdot 2=13$. In the three-pair test the graph of active edges is triangle-free on six roots, hence has a vertex cover of size three. The three isolated sites of [Surrogates (3)](Surrogates.md) force cost at least $4+\Delta_3\ge17$, a contradiction.

Thus some two-pair test, say $yv,wl$, has just one active crossing $vw$. By [Reopening §2](Reopening.md) the union costs $15$ and the intersection is precisely the hub and $v,w$. Both rows must hit the third pair $ux$ by the other two-pair tests. These hits are disjoint and hence singletons, so those tests have only one active crossing each, at opposite ends of $ux$. Their endpoints in the other two pairs lie in $X_j\cup X_k$. The construction needs no further constraint on which endpoints these are.

Applying the unit exclusive parts from [Reopening §2](Reopening.md) to those tests gives
$$
 X_i\setminus (X_j\cup X_k)=T_{ux}\setminus (X_j\cup X_k).
$$
Indeed $X_i$ has the two ends, five tips and two exclusive labels, and the exact intersections from the two tests put only the hub among the tips in $X_j\cup X_k$. Thus $R'$ is obtained from the three-pair exterior $R$ by reopening **all four** private tips of $ux$. In the notation of §1, $A,B$ lie in $R$, where each root neighbourhood is independent and all its spokes are marked by the original ambient return. On the reopened tips both spokes to $u,x$ are marked by the edge $ux$. This verifies the marked-spoke condition even for tips in $H$. Finally $Q$ is independent as a subset of $T_{ux}$. The replacement keeps the whole three-pair exterior, including every edge there, and has order
$$
 |R|+4+15=|R|+19=n.
$$
It respects the cap and loses marks. This contradicts minimality, or equivalently the theorem would require $15\ge16$.

Consequently the loss-nine edges in each link have matching number at most **two**. Under the additional hypotheses giving a three-edge expensive matching in [103 §1](https://github.com/Drefetr/open-math-agents/blob/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence/Pairs.md), at least one of those three edges has ambient loss at least ten. The single-pair floor $1+\Delta_2\ge9$ is used here. This gives no upper bound on which prices occur in an arbitrary first failure.

## 5. What Lean verifies

The namespace is `Erdos151.SixCycle`.

* [Fifteen.lean](Fifteen.lean) verifies the actual adjacency masks, triangle freedom and separation of the groups. The lemma `sound` justifies the independent-set recursion. The finite bounds used in §2 are evaluated by `decide +kernel`.
* [SixRoots.lean](SixRoots.lean) proves `pay` for every intrinsic exterior selection and every compatible site selection. It uses [JointRepair.lean](JointRepair.lean) to transfer safety. The proofs of `repair_free`, `repair_cap`, `old_marks` and `lost_mark` apply to the graph on the chosen exterior and the fifteen sites.
* [Cycle.lean](Cycle.lean) uses $D=R'$ for the two-row exterior and $R$ for the three-row exterior. The hypothesis `Rows` requires a $K_4$-free input, six distinct safe roots outside $D$, the edges $yv,lw,ux$, ambient returns of the first two pairs on $D$ and of $ux$ on $R$, and every point of $D$ outside $R$ to be a tip of $ux$. A triangle with two of the four base roots and a point of $D$ must use $vw$. For a same-pair triangle this exclusion follows by applying its return to the singleton tip. The lemma `Rows.input` derives the local hypotheses for restoration.

Given those rows, the original cap $C$, enumerations of $R,D$ and $|D|=|R|+4$, **`recover_nineteen`** proves that the output has exactly $|R|+19$ vertices, is $K_4$-free, satisfies the safe-set bound $C$ and has strictly fewer marks. The output cap uses separate lists of old vertices and sites. The mark inequality counts ordered pairs, so enumerating each marked edge in both directions gives the usual strict inequality. The derivation of the rows, $|R|=n-19$ and the minimum-marked contradiction in §4 remain paper steps. The repaired graph can still contain triangles.

[Checks.txt](Checks.txt) records the fresh kernel replay. In addition to the finite profile check, [witnesses.py](witnesses.py) builds one 31-vertex host with all three original ambient losses nine. Each of the three opposite crossings has eight tips. In each rotation one reopened tip also witnesses the opposite crossing, and edges at two other reopened tips have surviving triangle witnesses in the smaller exterior. The test checks all sixteen hit patterns in each rotation, totalling 47,628 intrinsic exterior selections. The example tests the local assumptions alone.

## 6. A consequence for counting tips

Let $J_a$ consist of the edges of ambient loss nine on $N_G(a)$, with $d_a=|N_G(a)|$. By §4 its matching number is at most two. Either all its edges can be covered by at most two vertices, or its nonisolated part is exactly a five-cycle.

Indeed, in the bipartite case take a maximum matching. From unmatched vertices on the left follow unmatched edges to the right and matched edges back. No unmatched right vertex can be reached, since that would augment the matching. The unreached left vertices and the reached right vertices cover all edges and pick one endpoint of each matched edge. In the nonbipartite case a shortest odd cycle has length five by triangle freedom and the matching bound. It has no chord. Any further edge would be disjoint from two matching edges of the cycle, even if it met one cycle vertex.

For two nonadjacent covering vertices there are at most $2d_a-4$ edges. Adjacent covering vertices have no common neighbour, giving at most $d_a-1$ edges, which also bounds a single star. Summing over all hubs gives the uniform incidence inequality
$$
 \sum_{e:\,\lambda_e=9}|T_e|=\sum_a|E(J_a)|\le\sum_a\max\{5,2d_a-4\}.
$$
Each edge is counted once for each of its tips. This controls only the loss-nine contribution.
