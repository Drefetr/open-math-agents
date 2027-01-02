# When the eligible actions already buy order

The distance hypothesis of [PhysicalHall](PhysicalHall.md) can itself yield a contradiction, before using a single blocker cover. A matching of actions can gain one vertex per pair at unchanged cap. Adjacent source points are allowed. The exact test for an arbitrary matching has just two types of obstruction, even for unbounded schedules.

## 1. An order-independent criterion for a matching

In a four-clique-free graph $H$ let $s(H)$ be the maximum size of a set avoiding triangles and bare edges (edges in no triangle). Take any matching $P$ of pairs of vertices at distance at least four, allowing infinity. These pairs are nonedges. Use [distance gluing](DistanceRecovery.md) in the current graph at each pair $ab$. Add $ab$ and a fresh point adjacent to the union of the two pre-step neighbourhoods. The operation requires current distance at least four.

**Theorem.** Some ordering succeeds if and only if every ordering succeeds. This happens exactly when both lists below are empty, with distances and edges measured in $H$.

* Two distinct pairs $ab,cd$ with
  $\min(d(a,c)+d(b,d),d(a,d)+d(b,c))\le3$.
* Three distinct pairs forming an alternating six-cycle with three old edges. Thus after naming the pairs $ab,cd,ef$ one has $bc,de,fa\in E(H)$.

A successful schedule gains $|P|$ vertices at cap at most $s(H)$. The matching restriction matters for order independence, as seen in [StarOrder](StarOrder.md).

**Proof.** At a legal step the two neighbourhoods are disjoint and anticomplete. Each is triangle-free. There is no new four-clique or promotion of an old bare edge. A safe set taking the fresh point misses at least one endpoint since the added pair is bare. Replace the fresh point by a missing endpoint. Its bare contacts were copied as bare contacts and every pair blocking it by a triangle was also blocked at the fresh point.

For two unprocessed pairs, gluing the first shortens the second to distance at most three precisely by the first test in the pre-step metric, provided the second was far. Indeed a short path using the new edge between the endpoints has an old step on either side. For a path via the fresh point replace its two incident steps by contacts at the two owners. The owners must be opposite or there was already a short walk. Conversely use the fresh point to connect the final steps of the two paths realizing the distance sum.

A bad pair therefore precludes every order by monotonicity. In an alternating six-cycle, after one of its pairs is processed, its fresh point gives distance two between the two neighbouring endpoints of the other pairs. Their opposite endpoints are adjacent. Hence these two pairs now fail the first test, if still far.

Conversely consider the first step that makes a pending pair too close. In the distance sum one term is one, necessarily an original adjacency since the pending and current pairs have untouched endpoints. The other term must be two if the initial pair test passed. A two-step path via an original vertex uses only original edges because neither endpoint has yet been processed. A fresh intermediate point must have acquired both contacts at creation, through original adjacencies to the pair then processed. The same owner for both would already have given distance two in $H$. Opposite owners give precisely the alternating six-cycle. This exhausts the possibilities.

**Common deletion.** With the endpoints protected, one can also start with a matching of nonedges at arbitrary distance. Delete the interiors of short paths by a common transversal. More precisely, take as records the interior sets of all length-two and length-three paths within a requested pair. For two requested pairs with an old edge between them, also record the interior of each path of length one or two between the opposite ends. Remove protected points from records. Include an empty record for any alternating six-cycle. With $\tau=\infty$ for an empty record, $\tau$ is the exact minimum deletion enabling this matching. Every record has size at most two. In particular at order slack $k=L(C)-|H|$ and cap at most $C$,
$$
                         |P|-\tau\le k.                              \tag{1}
$$
Here $L(C)$ is maximum four-clique-free order at this cap. This generalizes the matching case of the independent-terminal test.

## 2. Choosing distinct partners without a logarithmic loss

Take $t\ge1$ rows with lists of at least $a\ge t$ columns. On the allowed cells specify conflicts **only across distinct rows and distinct columns**, of maximum degree $D$. If
$$
                         a-t+1\ge4D,                                \tag{2}
$$
there is a conflict-free injection. Moreover under the uniform law on all such injections each cell has probability at most $2/(a-t+1)$.

**Proof.** Induct on the number of rows, the one-row claim being immediate. Write $b=a-t+1$. Remove an arbitrary row and draw a uniform feasible injection on the others, available by induction. For a column $j$ on the removed list, condition on $j$ being unused when this has positive probability. This is the uniform problem with that column deleted. Its list bound is $a-1$ and its margin is still $b$. Thus at most $2D/b$ of the conditional probability can forbid this cell by a conflict. At least $b$ listed columns are unused in every realization. By summing the individual conditional estimates the expected number of legal extensions is at least $b(1-2D/b)\ge b/2$. Every full injection arises once, whereas at most one extension per partial injection uses any specified cell of the removed row. This gives existence and the marginal bound for every row. Conditioning on an **unused** column is what avoids charging the column collisions twice.

## 3. Consequence for the previous opening

Take $G$ at maximum order $n=L(C)$ at the least failure. Open $m$ sources and $s$ independent targets and delete $Y$ as in PhysicalHall. Write $R$ for the remainder, $U$ for the physical blocker points, $N=|U|$, and $B_j=N_G(j)\cap R$ for the target rows. At each $v\in U$ list at least $a$ targets with $d_R(v,B_j)\ge3$. For distinct points $v,w$ and distinct targets $j,l$ retain just these conflicts between cells $(v,j),(w,l)$:
$$
 v\in B_l,\qquad w\in B_j,\qquad
 (vw\in E(R)\ \text{and}\ B_j\cap B_l\ne\varnothing).
$$
Any one suffices. Write $D$ for the maximum degree in this reduced graph. Define
$$
             t=\min\{N,a-\max(0,4D-1)\}.
$$
For $t>0$ choose any $t$ points and apply (2). Let $J$ be the distinct assigned targets. Delete the sources and $Y$, and among the unassigned targets delete only those adjacent to at least one chosen point. Call this last set $Z$.

Every chosen point now misses **all** remaining targets. For its assigned target a path of at most three steps would therefore have all its interiors in $R$, since targets are independent. This violates eligibility. Between two matched pairs the crossed distances are both at least two. If the two points are adjacent their assigned targets have no common neighbour by the conflict rule and independence of targets. Thus the pair test passes. No alternating six-cycle is possible since matched targets have no old edge to any matched endpoint. Section 1 gains $t$ points, proving
$$
            \boxed{t\le m+|Y|+|Z|,\qquad 2t\le m+s+|Y|.}            \tag{3}
$$
It suffices in fact to delete from $Z$ only unassigned neighbours of a chosen $v$ that share a neighbour in $R$ with its assigned target. These are the only additional length-three paths. The matched endpoints still have no old cross adjacencies.

Now suppose the intended drop would pay, i.e. $m+s+|Y|<n-M(C-m)$, where $M(c)$ is maximum triangle-free order at independence at most $c$. Then $N>s$. Otherwise delete just the sources, $Y$ and $U$, keeping all targets. Every safe remainder set takes all sources back. Their surviving blockers and every common tip with another opened pivot in $R$ were covered, and the opened union was safe. This would already contradict smaller-cap comparison. Thus the $N$ truncation cannot bind.

For example with full lists $a=s$ and $s\ge2$, no chosen point sees any target. Then (3) gives
$$
                    s-m\le |Y|+\max(0,4D-1).
$$
Consequently the near-balanced full-list regime of PhysicalHall with $s=\lceil(1+\delta)m\rceil$, $D=o(m)$ and $|Y|=o(m)$ is excluded at a funded opening for fixed $\delta>0$ and large $m$. This conclusion needs no hypothesis on $D\log(2N)$. The order gain uses the very same graph and no individual Ramsey jump. A common deletion large compared with the column surplus, sparse eligibility, or substantial interference can still prevent this argument.

## 4. Controls

Take arbitrary disjoint graphs on the two shores, the first a path on $t$ vertices and the second $t$ isolated vertices. Match across them. Every order gains $t$ although the first endpoints have many adjacencies. For the necessity of the triple test take just three disjoint old edges $bc,de,fa$ with proposed pairs $ab,cd,ef$. All pair tests pass. Every order fails at the last step. The [checks](far_schedules.py) also compare transversal prices with explicit deletions and the injection bound with exact conditional counts. These controls test the mechanisms below extremal order.
