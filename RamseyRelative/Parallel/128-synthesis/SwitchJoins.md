# Switching before a smaller-cap join

We can choose an entire family of switches and a return cover together by 2-SAT. A common deletion has an exact price for this test. With a prescribed cover there is a polynomial-size fractional test within a factor four of that price. The output is a single graph of smaller cap.

## 1. A family with no triangle tie-break

Let $G$ be four-clique-free, with safe rank at most $C$. Safety forbids triangles and bare edges (edges in no triangle). Marks are the remaining edges. Use distinct pivots $x,y$, exterior $W=V(G)-\{x,y\}$, common neighbours $D$ and private neighbours $A,B$ of $x,y$ respectively in $W$. Write $P=A\cup B$. A bit at each private point transfers its unique pivot contact when set. Everything else stays.

Combine the two local rules of [PivotBalance](PivotBalance.md) and [PrivateCuts](PrivateCuts.md) as follows.

* Tie the bits of a crossing edge $ab$ from $A$ to $B$ if any of $xa,ab,by$ is bare, or if $a,b$ have a common neighbour in $P\cup D$.
* For each $d\in D$ with exactly one bare pivot contact, tie all its private neighbours together. They are nonempty and all belong to the marked side, since $xy$ is absent and $d$ has no neighbour in $D$.

An edge internal to $A$ or $B$ is persistent if it has a tip in $W$, sole otherwise. No internal ties are required yet. The graph stays four-clique-free. A new mixed-side triangle at one pivot uses an untied crossing, so there is no third neighbour there completing a four-clique. A clique using only one old side and common points would already exist at the old owner. Both-pivot cliques are unchanged.

An old bare private contact stays bare at its new owner by the crossing rule. At a common point a single bare contact follows the flip of the private neighbours, and two bare contacts stay bare. A newly coalesced crossing was already marked. Thus marks cannot increase, and every exterior selection safe after switching was safe with the original statuses. In particular a split sole edge becomes bare.

Finish the ties using exterior sets safe in $G$, with support frozen before moving.

1. For each such $C$-set, ignore a bare singleton common to both owners or a contained edge of $D$ that blocks both. Otherwise choose one blocker per owner contained in the set, either a bare neighbour singleton or a link edge. Both exist by the cap. Represent each by a private endpoint, using any private neighbour for an asymmetric common bare singleton. For a chosen persistent internal edge tie its ends too. Tie the two representatives together. The blockers follow opposite owners unless a sole edge splits, which forbids the exterior set outright.
2. If $xy$ is bare stop. Otherwise consider safe exterior $(C-1)$-sets, skipping those meeting $D$ when $xy$ is present. Skip any containing a bare singleton at either owner, a link edge meeting $D$, or a sole internal edge. Each already precludes taking both pivots, including after a switch. Every remaining set contains a persistent internal edge, since otherwise both pivots could originally return. Choose one such edge and tie its ends.

Let $\mathcal J$ be the equality classes. **Every assignment of one bit per class gives a graph $G_f$ of cap at most $C$.** Indeed an excess truncated to size $C+1$ has zero, one or two pivots, all excluded above. The choices work for every projection of the lists. No sparse list assumption is needed for validity.

In a minimum-marked graph at maximum failure order every assignment retains the mark count. In particular no exterior mark is lost. This also gives an odd-cycle restriction. In $G[A\cap J]$ take a component $K$ containing a marked private contact and with no edge to $D$. Either $K$ contains an odd cycle or some other class has neighbours of $K$ in **both** its old sides. Otherwise keep $J$ fixed and put every outside-class neighbour at $y$. The component is isolated in the link of $x$. A singleton loses its mark. For a nontrivial bipartite component erase the contacts to one shore. The retained contacts to the other shore become bare, blocking every lost triangle, so this strictly reduces marks at the same cap. The same argument applies on $B$.

## 2. A simultaneous choice and its exact deletion price

Take $z\in W$, delete $x,y,z$ and $Y\subseteq W-\{z\}$, and write $R=G[W-(Y\cup\{z\})]$. Switch **before** deleting, keeping the original classes even when their witnesses disappear. For $p\in R$ let $l_p$ mean adjacency to $x$ after switching. It is true on $D$, false outside $P\cup D$, and respectively $\neg f_J,f_J$ on $A\cap J,B\cap J$.

Give each surviving neighbour $t$ of $z$ in $R$ a bit $h_t$. Impose

* $h_t$ for every originally bare $zt$,
* $h_t\ne h_u$ for every edge of the surviving link of $z$,
* $\neg h_t\vee\neg l_p$ for each path from $t$ to $p$ of length zero, one or two in $R$.

In the first two rules the neighbours are those of $z$ before deleting $z$. The formula works whenever switching preserves exterior marks, in particular under minimum markedness. More generally one may force every isolated surviving link point into the cover if statuses are uncertain.

A solution chooses an independent cover $X=\{t:h_t=1\}$ of the surviving blockers of $z$ and separates it by distance at least three from $F=N_{G_f}(x)\cap V(R)$. Conversely every such choice satisfies the formula. Install all contacts $X\times F$ in $R$ as in [ReturnJoins](ReturnJoins.md). No old common neighbour can complete a new edge. Every new triangle uses one point of $X$ and an edge of $F$, already marked by $x$ in $G_f$. Since $X$ is independent and $F$ triangle-free, there is no four-clique. Output-safe sets were safe in $G_f$. Those missing $X$ can add $z$ there. Those meeting $X$ cannot contain an edge of $F$ or a bare neighbour of $x$, since the latter is isolated in $F$ and the new contact to it is bare. They can add $x$. Thus the output has cap at most $C-1$.

At the least failure let $n=L(C)>M(C)$ be maximum order and minimize marks there. Here $M(c)$ is the maximum triangle-free order with independence at most $c$. Put
$$
                       b=n-M(C-1)-3 .
$$
Build the formula at $Y=\varnothing$. Label each clause by its physical source, respectively the point, the two link endpoints, or **all vertices of the path**. Keep alternative sources separately. A contradiction consists of implication paths from a literal to its negation and back. Its support is the union of their labels. Then
$$
         \boxed{\tau(\text{contradiction supports})\ \ge b.}             \tag{1}
$$
Indeed deleting $Y$ removes exactly clauses whose labels meet it, with unused variables harmless. A unit implies itself from its negation. In the absence of a contradiction, order the strongly connected components topologically and set each literal true if its component comes later than its opposite. Contraposition shows every implication holds. Thus the transversal number is exactly the least deletion for this construction with the fixed classes. Any cost below $b$ gives order greater than $M(C-1)$ at smaller cap. This test includes the cost of making the link bipartite.

## 3. Bounded records and fractional pricing

After preliminary deletion $Y_0$ fix any independent blocker cover $X$ of the remaining link of $z$. Use its restriction after further deletions. In the current $R$ record

* each path of length at most two from $X$ to $D$,
* the union of any two paths of length at most two from $X$ to points of $A\cap J$ and $B\cap J$ for the same $J$.

Overlap is allowed, including equal starts. Hitting all records is necessary and sufficient for a switch separating the surviving cover. Each reached class then exposes at most one side, which we place at $y$. Write $q=b-|Y_0|$. The record cover number is at least $q$. In particular after also removing $D\cap R$ there are at least $\lceil(q-|D\cap R|)/6\rceil$ vertex-disjoint paired records by maximal packing. The sum over classes of the smaller **reachable** side sizes after that removal is at least $q-|D\cap R|$, since deleting those smaller sides suffices.

Give each physical vertex nonnegative cost variable $w_v$ and minimize $\sum w_v$ subject to weight at least one on each record, counting repeated vertices once. Denote the optimum by $\lambda$. There are polynomially many records for fixed classes and cover. Then
$$
                q\le \tau\le 4\lambda .                              \tag{2}
$$
For the upper bound choose a threshold uniformly in $(0,1/2)$. For $i=0,1,2$ let $d_i(v)$ be the least total vertex weight of a walk of at most $i$ steps from $X$ ending at $v$, counting visits, with infinity for no walk. Delete $v$ once if the threshold lies in any finite interval $(d_i(v)-w_v,d_i(v)]$. At points of $X$ all three values are $w_v$. Else only two can be finite. The deletion probability is at most $4w_v$.

Along a surviving path each prefix has $d_i$ below threshold at its endpoint, by induction using $d_i(v)\le d_{i-1}(u)+w_v$ on the last step. No reached endpoint belongs to $D$, and two opposite reached endpoints in one class would have walks of combined weight below one. Shortening to paths and counting shared vertices once contradicts feasibility. This proves (2), also by trying the finitely many threshold intervals. By LP duality a failure requires fractional packing weight at least $q/4$ on these records with unit physical capacities. For disjoint records the integral bound above still applies.

### Linear-size implementation after the classes are fixed

The threshold proof only needs the **sum** of the two walk lengths to be at least one. Hence we can use a weaker fractional relaxation, allowing a shared vertex to contribute on each walk. Use variables in $[0,1]$ for $w$, potentials $s_0,s_1,s_2$ on $R$ and a real $g_J$ for each class (also in $[0,1]$). Minimize $\sum_v w_v$ subject to
$
\begin{aligned}
 s_0(t)&\le w_t &&(t\in X),\\
 s_i(v)&\le s_{i-1}(v),\qquad
 s_i(v)\le s_{i-1}(u)+w_v &&(i=1,2,\ uv\text{ oriented either way}),\\
 s_2(D)&\ge1,\qquad
 s_2(A\cap J)\ge g_J,\qquad s_2(B\cap J)\ge1-g_J .
\end{aligned}
$
The carry inequality applies at every vertex. Set inequalities are pointwise on survivors. The greatest possible potentials for given weights are $d_i$ truncated at one. Thus a class parameter exists precisely when the two truncated side minima sum to at least one, with empty minimum one. The same rounding gives
$
           \tau\le4\lambda_{\rm compact}\le4\lambda .
$
In particular $|Y_0|+4\lambda_{\rm compact}<b$ suffices. The rounded solution itself can succeed even outside that range. The checker uses a sparse floating-point solver to propose weights only. It reconstructs the walks with rational weights and directly verifies separation, so no solver tolerance certifies a gain or an impossibility.

## 4. Unbounded separation on the same opening

Take three independent pivots and disjoint independent leaf sets $A_0,B_0,P_0,Q_0$ of sizes $m,m,m+1,m+1$ for $m\ge1$. The only edges are given by
$$
 N(x)=A_0\cup P_0,\quad N(y)=B_0\cup Q_0,\quad N(z)=A_0\cup B_0 .
$$
All edges are bare. The leaves give cap $C=4m+2$ by matching the three pivots into distinct leaves. The only exterior maximum is all leaves. Tie one $p\in P_0$ to one $q'\in Q_0$ there. There are no other required ties. With fixed contacts either opposite pivot requires at least $m$ deletions for separation from the forced cover at $z$, by the common neighbours alone.

Move $A_0$ to $y$ and $Q_0-\{q'\}$ to $x$. Both degrees are preserved. With no further deletion the join is complete bipartite between $A_0\cup B_0$ and $P_0\cup(Q_0-\{q'\})$, leaving $q'$ isolated. Its rank is $2m+2$, whereas the unjoined remainder still has rank $C$. This separates the two installation costs on the prescribed opening. The example is below failure order.

The unresolved case requires expensive simultaneous contradictions for every triple and projection, even when a cheap preliminary deletion makes the third link bipartite. We have no universal upper bound below (1). The finite [checks](switch_joins.py) are regressions, not a Lean proof.
