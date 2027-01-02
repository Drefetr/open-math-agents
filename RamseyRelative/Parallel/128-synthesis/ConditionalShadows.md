# Realizing all extensions of a safe set

A fixed six-vertex pattern controls exact realization after **arbitrary safe conditioning**. The local test uses the original graph once. It composes even for adjacent roots. This yields a region-wide packing theorem at first failure and a joint return and matching price. The linear packing uses the independence input of [LinearFrequencies](LinearFrequencies.md). The exact characterizations and a weaker packing are unconditional.

## 1. The local obstruction

In a four-clique-free graph $G$ call a set safe if it contains no triangle or bare edge (an edge without a common neighbour). Call those forbidden cliques. Fix a safe set $A$. We want the sets $S$ outside $A$ for which $A\cup S$ is safe **in $G$**.

Exclude the points $D_A$ that fail individually. They are the bare neighbours of $A$ and the common neighbours of adjacent members of $A$. On the remaining points project each forbidden clique by removing $A$, discarding cliques meeting $D_A$. Keep inclusion-minimal projections only. They are

* pairs from original bare edges and edges tipped by $A$,
* original triangles containing no such pair, called ordinary triangles.

On any further surviving set $W$ restrict this list to members contained in $W$. Make the graph $H_A(W)$ whose edges are the pairs and all sides of the ordinary triangles on the list in $W$. It is a subgraph of $G[W]$.

**Exact realization.** A graph on $W$ has precisely the required safe sets if and only if it is $H_A(W)$ and no listed pair is in a triangle of this graph. Indeed the minimal forbidden sets of any realizing graph are its bare edges and triangles, which determine every edge. In the proposed graph the ordinary triangles persist and any additional triangle contains a listed pair. The latter would make that pair safe, violating exactness.

Define a record rooted at $a$ on six distinct points $a,u,v,w,x,y$ by the four triangles
$$
                    auv,\quad uvw,\quad uwx,\quad vwy
$$
and the nonedges $ax,ay$. Four-clique exclusion also forbids $aw,vx,uy$. Only $xy$ is optional. Call $uvw$ the central triangle.

**Composition theorem.** If exact realization fails, there is a record with $a\in A$, central triangle in $W$ and $x,y\in W\cup A$. Conversely the presence of a record implies failure for the singleton $A=\{a\}$ on all individually available points. Thus exact realization for all singletons is equivalent to exact realization for all safe sets and every further restriction.

**Proof.** Take an offending triangle $uvw$ with listed pair $uv$. This pair cannot be originally bare, so choose an actual tip $a\in A$. For $uw$ choose a tip $x\in A$ if listed as a pair, and otherwise a tip of an ordinary triangle on $uw$ in $W$. In the former case $ax$ would exclude $u$ individually. In the latter it would make $ux$ a listed pair, impossible in an ordinary triangle. Thus $ax$ is absent. Likewise obtain $y$ for $vw$. The chosen ordinary triangles cannot be $uvw$ since $uv$ is listed, and a common tip $x=y$ would complete a four-clique. For the converse all five points are individually available at $a$. The triangles $uwx,vwy$ are ordinary and $uv$ is listed, forcing the offending triangle. This proves the theorem. An arbitrary record need not remain an obstruction after more roots are selected.

## 2. Paying one common deletion

Now take order $n>M(C)$ at the least failing cap $C$, with $M(c)$ the maximum triangle-free order at independence at most $c$. Put $B_r=n-M(C-r)$ for $1\le r\le C$. At smaller caps the same order bound applies to four-clique-free graphs of that safe rank or less.

Fix a preliminary deletion $Z$. Work with original bare status and records **entirely outside** $Z$. For each remaining $a$ choose $L_a$ containing its remaining originally bare neighbours and meeting the central triangle of every remaining record rooted at $a$. No restrictions on intersections of lists or on contact with other roots are necessary. Then every safe $A$ outside $Z$, of size $r>0$, satisfies
$$
 B_r\le |Z|+r+\left|\left(\bigcup_{a\in A}L_a\ \cup\
       \bigcup_{ab\in E(G[A])}(N(a)\cap N(b))\right)-(A\cup Z)\right| .       \tag{1}
$$
Indeed delete the indicated points. All individually excluded points are gone. Any obstruction in §1 would have both its extra tips outside $Z$ and its central triangle untouched, a contradiction. Exact realization on the remainder gives rank at most $C-r$. If every original safe set through $A$ has size at most $C-d+r$, the left side improves to $B_d$ for $r\le d\le C$.

This differs from covering every opposite edge having a second tip as in [IndependentPrices](IndependentPrices.md). We may pay its other tip $w$ instead, and need the two further triangles with the stated nonedges. One must not charge $x$ or $y$ locally as if deleting them from the output always killed a record. Either can itself be a chosen root. A deletion **before** choosing roots can charge any of the six points.

For example take $m$ disjoint edges $u_i v_i$, with two independent points $a,w$ both complete to their endpoints. Add private points $x_i,y_i$ seeing respectively just $w,u_i$ and $w,v_i$. This graph is four-clique-free. At $a$ the old opposite-edge cover costs $m$. Every record there has central triangle $u_i v_i w$, so one payment suffices at arbitrary width. Each $u_i v_i$ becomes a bare constraint. Without payment exactness fails. This comparison concerns the two list rules, not every possible way to reduce rank.

## 3. A packing in every large region

For any root region $P$ list the original bare edges incident with $P$ and the entire six-point records rooted in $P$. Let $z$ be the transversal number. If $Z$ is a minimum transversal, then on $P-Z$ **every independent set** $A$ has empty private lists in (1). Thus
$$
                  z\ge B_r-r\qquad(1\le r\le\alpha(G[P-Z])).         \tag{2}
$$
Only the roots need be in $P$. In particular, writing $p=|P|$, for $1\le r\le C$ we have the finite bound
$$
           z\ge\min\{p-(r-1)(C+1),\, B_r-r\}.                       \tag{3}
$$
Otherwise a greedy independent set supplies $r$ roots since degrees are at most $C$ (every neighbourhood is safe). A maximal disjoint packing has at least $z/6$ records including the roots. This proof also works starting with the union of any maximal packing in place of the optimal transversal.

For fixed $\eta>0$ and $p\ge\eta n$, (3) gives $\Omega_\eta(n/\log^2 C)$ disjoint records for large $C$. Indeed $n=\Theta(C^2/\log C)$ by classical [Ramsey growth](RankLoss.md) and the first-failure upper bound $n\le M(C-1)+1+C$ obtained by deleting a closed neighbourhood. Use $r=\lfloor p/(2(C+1))\rfloor$ and $B_r\ge M(r)+1$ by disjoint union.

**With the independence input** of [LinearFrequencies §1](LinearFrequencies.md), the packing has size $\Omega_\eta(n)$. If $z<p/2$, the induced graph on $P-Z$ has an independent set of size at least $\kappa(p/2)\log C/C=\Omega_\eta(C)$, so (2) gives $z=\Omega_\eta(n)$. This uses the cited [Davies et al. preprint](https://arxiv.org/pdf/2611.04297#page=5) only for this independence bound. The same conclusion holds after excluding $o(n)$ specified vertices by discarding the records they touch. In a positive-density region with no incident bare edges all the records are the indicated six-point configurations. A bare-edge contribution elsewhere cannot be used to infer this last conclusion.

### A direct way to select adjacent roots

Take $P=V(G)$ and any transversal $Z$ of the full records and bare edges. Write $K=G-Z$, always using **original** bare status for the bills. At any $v$ let $J$ consist of its neighbours in $K$ having at least $l\ge1$ common neighbours with $v$ in $K$. Put $r=|J|$. For $r>0$,
$$
                  B_r\le |Z|+r+1+C^2/l .                            \tag{3a}
$$
Indeed $J$ is safe in $G$. Suppose $xy$ is an edge of $J$ and $w\ne v$ tips $xy$ in $K$. Then $wv$ is absent. If $w$ misses some common neighbour of $v,x$ and some common neighbour of $v,y$, they give the two extra tips of a record rooted at $w$ with central triangle $xyv$. Thus $w$ sees at least $l$ neighbours of $v$. There are at most $C^2/l$ such points by counting incidences. This pays all internal-edge tips in (1), including $v$ separately. All private lists are empty.

This gives an unconditional global packing of size
$\Omega(n(\log\log C/\log C)^2)$, using classical Ramsey growth. To see this take $l=\lceil\sqrt C\rceil$. Split at $r=C/\sqrt{\log C}$. At or above this latter threshold, (3a) yields $|Z|=\Omega(n/\log C)$, which suffices. Otherwise each neighbourhood in $K$ spans at most $Cl+r^2=O(C^2/\log C)$ edges by separating the low and high link degrees. Assume $|Z|<n/2$. Sample vertices of $K$ independently with probability $p=c\sqrt{\log C}/C$ for a sufficiently small absolute $c$. The expected order minus triangle count minus edge count divided by $4pC$ is at least $p|K|/2$ since the original triangle count is $O(|K|C^2/\log C)$. Delete a point from each sampled triangle. The resulting graph for a good sample has order at least $p|K|/2$ and average degree at most $8pC$. Halving by degree gives a triangle-free graph of maximum degree at most $16pC$.

For clarity a triangle-free graph of order $b$ and degree bound $d$ large has independence at least $\Omega(b\log d/d)$. Sample a uniform independent set and a uniform vertex, exposing the set off its closed neighbourhood. With $j$ neighbours available the conditional inclusion probability is $1/(1+2^j)$ and the expected selected neighbour count is $j2^{j-1}/(1+2^j)$. If $j\le(\log_2 d)/2$ with probability at least half use the first bound. Otherwise the expected selected neighbour count is $\Omega(\log d)$ and at most $d$ times the overall inclusion probability. Applying this to the sample yields $\alpha(K)=\Omega(n\log\log C/C)$. Now (2) and $B_r\ge M(r)+1$ give the claimed packing by taking $Z$ to be the vertices of a maximal disjoint packing.

## 4. Joint payment with an arbitrary matching

The exact graph of §1 allows a further gain even when (1) stalls. Fix a safe $A$ of size $r>0$ and a matching $F$ on individually available points. Protect the endpoints and work on the rest of the available points. Make these deletion requirements before deleting anything else.

* For every triangle of $H_A$ containing a listed pair, include its three vertices and a witness for each side. A listed pair needs no extra point, and any other side requires a tip in an ordinary triangle. Use all simultaneous choices. These records have at most five points.
* Apply the three path and cycle tests of [RetainedSources §4](RetainedSources.md) on $H_A$, again with a listed pair witnessing itself and an ordinary triangle witnessing each other step. These records also have at most five points.

Remove protected points from each requirement. Let $\tau$ be the transversal number with an empty requirement costing infinity. Then
$$
                  \boxed{|A|+|D_A|+\tau\ \ge\ B_r+|F|.}             \tag{4}
$$
After deleting a transversal the new graph is rebuilt from surviving minimal projections. An adjacency survives exactly when some witness does. The first list is therefore exact for realization and the second is exact for the matching to pass [FarSchedules](FarSchedules.md). Gluing gains $|F|$ vertices at cap at most $C-r$. Conversely any common deletion achieving both requirements hits both lists. This test retains compulsory pairs even when neither endpoint is deleted. It need not preserve every success of a method allowed to forbid additional sets.

The outstanding case has many disjoint bare edges or rooted configurations and sufficient cover costs to resist the joint payment. The [checks](conditional_shadows.py) test exact realization, simultaneous choices and the joint schedule. These are paper results.
