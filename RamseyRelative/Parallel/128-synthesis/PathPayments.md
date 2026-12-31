# Paying for lost returns with an auxiliary graph

**Result.** Some incompatibilities can remain after adding exterior edges. A triangle-free auxiliary graph can pay for the remaining loss, using different independent vertices for different simultaneous path packings. The order test combines the gain from reducing cap with the order recovered from the auxiliary graph. A family separates this construction from forcing every conflict to be a bare exterior edge and from assigning each path a fixed member of one maximum independent set.

## 1. One graph and one directed system

Take a minimum-marked first failure $G$ of order $M(C)+1$, with [smaller-cap comparison](StructuralGuide.md). Use either original forbidden pairs and triangles or the fixed system of [Joint witnesses](JointWitnesses.md). Pair $2m$ points $D$ so that the zero alternatives are jointly independent in that system, and so are the one alternatives. Assume $1\le m\le C$. The pairing between these shores is arbitrary. Write $O=V-D$.

Ignore constraints containing both alternatives of one pair. Project each remaining internal constraint to a pair of opposite values in it. This is possible by the shore hypothesis. Forbidding one at $i$ with zero at $j$ gives an arc $i\to j$. For each constraint meeting $D$ and $O$ choose one point on each side. Selecting the exterior point requires avoiding the internal position, giving a unit on its variable. For $S\subseteq O$ let $A(S),B(S)$ be the forced ones and forced zeros from the selected points.

Let $p(S)$ be the maximum number of vertex-disjoint directed paths from $A(S)$ to $B(S)$, allowing a single doubly forced vertex as a path. Then **$m-p(S)$ pairs can return** with any system-independent $S$. Indeed by the [directed return theorem](DirectedReturns.md#1-keep-every-implication) there is a cut of $p(S)$ variables, terminals allowed. Omit these pairs and set to one precisely the positions reachable from surviving sources. This satisfies all remaining implications and units. Each original constraint was either excluded by the exterior, hit by an omitted pair, or prevented by its projection. The formula is exact for these projected restrictions. More choices may be feasible in $G$.

## 2. The combined order test

Delete any $Z\subseteq O$. On $O-Z$ add any edges to the induced graph, provided **every new edge is bare** in the result $H$. Thus $H$ is four-clique-free and every intrinsically safe $S$ in $H$ is originally safe. One may enforce part of the incompatibility graph of [Exterior edges](ExteriorEdges.md), or use other edges to prevent simultaneous activations.

Take any triangle-free graph $Q$ with independence number $q\le m$. Give each $x\in H$ an independent row $R_x\subseteq V(Q)$. Require disjoint rows at the ends of each edge of $H$. Attach $x$ to $R_x$. These two conditions prevent all crossing triangles, so the added contacts and the edges of $Q$ are bare. Write $R(S)=\bigcup_{x\in S}R_x$.

The key test is simultaneous:
$$
          p(S)+\alpha(Q-R(S))\le q\quad
                    \text{for every intrinsically safe }S\text{ of }H.     \tag{1}
$$
Whenever (1) holds, the output has cap at most $C-m+q$. In fact $|S|+m-p(S)\le C$ by section 1, while at most $q-p(S)$ sites of $Q$ can accompany $S$. Hence for $q<m$ a first failure requires
$$
              2m+|Z|-|Q|\ \ge\ \Delta_{m-q}(C)+1.                      \tag{2}
$$
For $q=m$ a strict order increase also contradicts minimality. If marks remain, trim a marked endpoint and then restrict to the original order to decrease marks. With no marks use Ramsey order. At equal order and cap, touching a mark in $D\cup Z$ suffices since no new triangle was created.

The empty $Q$ requires no active path. With nonempty $Q$ the price is paid only for paths that coexist. For fixed $H,Q$ and rows, (1) is equivalently the following collection of packing tests. For every independent $I$ of $Q$ and every intrinsically safe $S$ using only exterior points whose rows miss $I$, one must have $p(S)\le q-|I|$. This follows by maximizing over the possible $I$ for each $S$.

## 3. A sufficient condition using closed neighbourhoods

Give a path its two actual exterior triggers $x,y$, one at each terminal. It may use a vertex $v$ of $Q$ for payment if
$$
                           N_Q[v]\subseteq R_x\cup R_y.               \tag{3}
$$
Suppose every simultaneous packing with its actual triggers can choose **distinct, mutually independent** payment vertices, one per path. These vertices may depend on the packing. For any independent set in $Q-R(S)$, all payment vertices are absent and so are their neighbours. Adjoin all of them to that set to prove (1). Checking only individual paths would miss the independence requirement.

Here is a direct construction with one site for each index. Suppose the possible forced-one triggers at $i$ form $X_i$, and let $Y_i$ collect the forced-zero triggers of every index reachable from $i$, including $i$ itself. Take a triangle-free graph $Q$ on all $m$ indices. Require that for each edge $ij$ of $Q$, no safe exterior selection can meet both $X_i$ and $X_j$. For instance, complete bare joins between those sets suffice. Attach site $i$ to
$$
                        X_i\ \cup\ \bigcup_{j\in N_Q(i)}Y_j .          \tag{4}
$$
Check that each displayed set is independent in $H$ and adjacent sites have disjoint displayed sets. These are the same two crossing conditions as in section 2, viewed from the site side. Every path starting at $i$ can use $i$ by (3), because the first trigger sees $i$ and the last sees all its neighbours. Different paths in a packing have distinct starts. The simultaneous trigger hypothesis makes those starts independent. Thus (2) becomes
$$
                    m+|Z|\ge\Delta_{m-\alpha(Q)}(C)+1                \tag{5}
$$
when $\alpha(Q)<m$. In particular, with $Z$ empty, $\alpha(Q)\le3m/4$ is impossible under the inherited four-point step whenever all intervening steps have that bound. Without that range condition, disjoint edges alone exclude $\alpha(Q)\le m/2$.

### A matching test requiring only local checks

Fix $H$ and the directed projection. Make a graph on the $m$ indices. Allow $ij$ if no intrinsically safe exterior selection meets both $X_i$ and $X_j$, and
$$
                         X_i\cup Y_j,\qquad X_j\cup Y_i
$$
are disjoint independent sets of $H$. The first condition amounts to disjointness of the source sets and all edges between them being bare in $H$, since a singleton or a pair without a bare edge is safe. Let a matching have $\ell>0$ edges. Among the unmatched indices let $a$ count those for which **neither** $X_i$ nor $Y_i$ is independent in $H$. A first failure forces
$$
                         \Delta_\ell(C)<m+a+|Z|.                   \tag{6}
$$
Use the matching with all unmatched indices initially isolated. On each matched edge use the displayed rows. At an unmatched index having an independent side, attach its isolated site to that side. Either side blocks the site whenever a path starts there. Omit the other $a$ sites. Given a path packing, at most $a$ paths start at omitted indices. The rest have simultaneous payments as in (3). Thus
$$
 p(S)+\alpha(Q-R(S))\le a+\alpha(Q)=m-\ell
$$
for the remaining graph $Q$ of order $m-a$. The proof of (2) now gives (6), using the upper bound $m-\ell$ for the sum instead of $\alpha(Q)$ alone. In particular when all source sets are independent, $Z$ is empty and the four-point steps apply, the matching number is strictly below $m/4$. Even without the independent-side assumption, $a\le m-2\ell$ gives a strict bound $m/3$ under the same step and deletion conditions.

### A version for arbitrary return parts

There is also a direct rule without the two-shore assumption. Use any satisfiable base projection of [Exterior edges](ExteriorEdges.md#2-project-once-and-eliminate-the-return-variables), with total return $r$ from $D$. Delete the impossible vertices as part of $Z$. On the remaining exterior choose $H$ as in section 2. Discard from the required graph all pairs already bare in $H$ and call the remaining graph $E$. For each intrinsically safe $S$ of $H$ one can discard a minimum vertex cover of $E[S]$ and return the full $r$ with the rest. Thus (1) and (2) hold with $\tau(E[S])$ replacing $p(S)$, $r$ replacing $m$ and $|D|$ replacing $2m$ in the order cost. Here $q\le r$. This can save many losses when one exterior point triggers several paths.

The following construction avoids computing those covers. Orient $E$ arbitrarily, and let $X$ be the set of tails. Take any triangle-free $Q$ on a copy of $X$ whose edges correspond to bare edges of $H$. At the site indexed by $x$ attach the exterior row
$$
                    \{x\}\ \cup\ \bigcup_{w\in N_Q(x)}N_E^+(w).
$$
Require each row independent in $H$ and adjacent rows disjoint. Given $S$, the tails of its active edges form a vertex cover, and the sites indexed by those tails are independent since $S$ avoids bare edges. For an active edge $x\to y$, selecting $x$ forbids site $x$ and selecting $y$ forbids all its neighbours. Hence the whole cover can be added to any accompanying independent site set, proving the bound. Here the number of available sites is the number of tails, which need not equal the number of return parts.

## 4. A separation at unbounded width

Take any triangle-free $Q$ on $m$ indices and any positive width $t$. In the original graph make $m$ disjoint components. Component $i$ has the edge $u_iv_i$ and $t$ internally disjoint four-edge paths
$$
                  u_i-x_{ia}-z_{ia}-y_{ia}-v_i\quad(1\le a\le t).
$$
The input is triangle-free. Pair $u_i,v_i$, with $u_i$ zero. The two trigger sets $X_i,Y_i$ are the $x$ and $y$ vertices of that component. There are no arcs. Each component has cap $2t$: avoiding the pair permits all $x,y$, and choosing one endpoint permits at most $1+t$. Removing only the prescribed pairs leaves the same cap. Enforcing every required $X_i\times Y_i$ edge as bare by vertex deletion costs exactly $mt$ additional points, since there are $mt$ disjoint triangles through required edges after completing these joins, and deleting every $z$ suffices.

Instead add all $X_i\times X_j$ edges for $ij\in Q$. These are bare by triangle-freeness of $Q$ and privacy of the middle points. Apply (4). The displayed rows are independent since $X_i$ has no edge to any $Y_j$, and adjacent rows are disjoint by triangle-freeness. Thus the width disappears from the net order cost $m$. Every independent index set of $Q$ occurs as a simultaneous packing, by choosing one $x$ and one $y$ at every indicated index. Conversely all simultaneous packings use independent sets of indices. The construction illustrates (1) and the saving in order. It does not claim that other choices of added edges cannot reduce the cap more.

**Why fixed labels need not suffice.** To pay these same packings by one fixed label per index, reusing a label only on paths that cannot coexist, each label class must be a clique of $Q$. At least $\lceil m/2\rceil$ labels are necessary. For disjoint pentagons this already exceeds $q$ by a linear amount. More generally take $m=M(q)$ and $Q$ a triangle-free extremizer. Then the ratio to $q$ is unbounded by the [elementary growth argument](BatchBoundary.md#the-compatibility-problem-can-contain-the-entire-extremizer). The lower bound concerns fixed assignments only. In the graph construction the possible payment vertices are determined by the actual rows.

All controls lie below first-failure order by disjoint edges and pentagons (for $t=1$ the order is $5m$ and equality with the construction by pentagons suffices). [Checks](path_payments.py) verify the local path and site tests. These are paper proofs. It remains to force a choice satisfying the recovery budget in a first failure.
