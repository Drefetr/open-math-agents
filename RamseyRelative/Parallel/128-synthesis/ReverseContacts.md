# Reverse contacts for simultaneous returns

The connecting triangles in [SpineRefunds](SpineRefunds.md) need not be
destroyed. Keep them and bar the **opposite** choices in the old selection.
Implications determine which extra contacts are needed when some pairs
are empty. For a triangular array of contacts this gives a common deletion
test with no simultaneous row restrictions beyond the individual ones.

Use one maximum-order graph $G$ at the least failing cap $C$, then minimize
marked edges. It is four-clique-free. Safe sets avoid bare edges and
triangles. All assertions up to Section 3 work at any order as constructions.

## 1. A general return rule

Delete $Z$. Take disjoint originally marked pairs with all tips in $Z$.
Their union $P$ must be originally safe. For $a\in P$ write $\bar a$
for its mate. Give each pair $i$ a **single-pair** row $R_i$ as in
[SpineRefunds, Section 2](SpineRefunds.md), excluding $Z$ and its own pair
only. Thus the row is originally safe. For either endpoint its original
bare neighbours outside the pair and $Z$ must be row isolates. For each
original triangle on the endpoint and two such outside points, the outside
edge must lie in the row or meet a row isolate. These tests include points
of other pairs. The rows are fixed before seeing a selection.

Use a Boolean choice of one endpoint per pair. For endpoints $a,b$ of
different pairs forbid choosing both if $ab$ lies in a triangle surviving
deletion of $Z$. Draw the implications
$$
                         a\to\bar b,\qquad b\to\bar a .
$$
Require no endpoint to reach its mate. For **each** reachability $a\leadsto b$
include the contact $\bar a b$ in a set $D$, allowing paths of length zero.
The diagonal contacts are the original pairs.

In $G-Z$ first erase any desired originally marked edges with
no surviving tip. This cannot remove an original conflict disjoint from
$Z$. Add missing contacts of $D$ and one independent site per pair
with its row as neighbourhood. Require every edge of $D$ to be bare in
this output. This last test includes triangles using a site. Under these
conditions the output is four-clique-free and has cap at most $C$.

**Proof.** No triangle uses an added contact. The preliminary erasures
lost no surviving triangle or originally bare edge. A triangle through a site uses
an original row edge, which was already marked in $G$. Hence original bare
edges between survivors remain bare and no four-clique is created.

In an output safe selection let $A$ be its old points in $P$. Demand the
choices $\bar a$ for every $a\in A$. Their forward closure is consistent.
Indeed if $\bar a\leadsto u$ and $\bar b\leadsto\bar u$, reversal and
complementation of the second path give $u\leadsto b$. Thus $ab$ is a
required bare contact, impossible for distinct $a,b\in A$. Equality
would give a path to the mate. To complete the choice, close any unset
literal forward. It cannot reach both ends of a pair since that gives a
path to its own mate. It cannot reach the complement of an already chosen
literal since the previous closure would then contain its own complement.
Iteration gives a total choice missing $A$.

Remove the selected sites and insert the chosen endpoint at each removed
site. They are distinct and new. A conflict with one inserted point is
excluded by its single row, including when another pair has an old point
present. A triangle involving two inserted points would violate a Boolean
clause, and there are no original bare edges inside $P$. The resulting
set is originally safe and has the same size. This proves the assertion.

Thus $p$ pairs pay for $p$ sites. At $p>|Z|$ the order increases.
At equality the mark test (2) of SpineRefunds still applies, since the
extra contacts add no marks. This is a sufficient construction. Failure
of its bare-contact test need not preclude a different decoder.

## 2. A formula for ordered families

Take a vertex $z$ and $p$ usable pairs $x_i y_i$ in its link, each with
unique original tip $z$. Ignore off-diagonal edges on $P$ whose only tip is $z$. Require the
remaining edges on the endpoints to have the form
$$
                              x_i y_j,\qquad i\le j .                \tag{1}
$$
All diagonals are present. For reverse witnesses use the graph $H$ on
$V(G)-\{z\}$ obtained by erasing **all** edges whose unique original tip
was $z$, including diagonals. This loses no surviving triangle. We restore
diagonals later. For $i<j$ define
$$
 F_{ij}=\begin{cases} N(x_i)\cap N(y_j)-\{z\} & x_i y_j\in E(G),\\
                 \varnothing &\text{otherwise},\end{cases}
 \qquad B_{ij}=N_H(x_j)\cap N_H(y_i).
$$
Intersections are taken before subtraction. No point of $P$ occurs in $B_{ij}$ by (1).
In $F_{ij}$ no point of $P$ can occur, since $P$ lies in the link of $z$. For any exterior deletion
$Y$ avoiding $P\cup\{z\}$ draw $i\to j$ for $i<j$ when
$F_{ij}\not\subseteq Y$. Define
$$
 \boxed{\quad
 \kappa=\min_Y\{|Y|:\ B_{ij}\subseteq Y\text{ whenever }
                            i\leadsto j,\ i<j\} .\quad}             \tag{2}
$$
This can mix payments in both directions. Equivalently hit the unions
$\{w_1,\ldots,w_t,v\}$ for all increasing paths $i_0<\cdots<i_t$,
$t\ge1$, with $w_h\in F_{i_{h-1},i_h}$ and $v\in B_{i_0,i_t}$.
One point can serve in several positions. Feasibility of a proposed
deletion just needs reachability.

**The order gain is $p-1-\kappa$.** Delete $z$ and a minimizing $Y$.
Start from $H-Y$. Restrict each single row to points appearing in
surviving original blockers of its pair, namely original bare neighbours
and endpoints of surviving link edges. The tests persist because a
retained isolate stays isolated. In particular a row cannot retain an
endpoint from another pair solely via an ignored edge. Implications on $x$ run forward
in the index graph and those on $y$ run backward. There is no path to a
mate. Besides the diagonals the contacts required in Section 1 are
exactly $x_j y_i$ for strict reachabilities $i\leadsto j$.

No such contact has a surviving outside tip by (2). None acquires a tip
in $P$ since the augmented graph there is bipartite. Row $h$ meets $P$
only in $x_i$ with $i<h$ and $y_j$ with $j>h$. Thus no site tips a
reverse contact or diagonal. The diagonal edges had no other tip to start
with. This verifies the whole construction, even if different rows share
arbitrarily many points. In particular one may keep **every** forward
triangle when the reverse cells have no additional common neighbours.

## 3. Consequences in one first failure

Every ordered subfamily $J$ satisfies $\kappa(J)\ge |J|-1$, recomputing
paths on that subfamily with the same $H$. Untested endpoints cannot
tip a reverse cell by (1). At equality the sum of the restricted nonisolated
row sizes must at least match the number of original marks incident to
the deletion.

* For two disjoint usable pairs at $z$ there are at most two edges
  between them, forming a matching since the link is triangle-free.
  At least one edge must have a second tip by Section 2. Orient it
  forward. **The opposite cell must have a second common neighbour**
  besides $z$, whether or not it is an edge. Otherwise (2) costs zero
  after ignoring any singly supported opposite edge. If both edges have
  further tips, the conclusion already holds directly. These two witnesses are distinct
  by uniqueness of the diagonal tips. The first is outside $N[z]$.
  The second can lie in the link, in which case it closes a five-cycle
  through the four endpoints there. Both edges from this witness to
  the opposite cell must then themselves have tips outside $N[z]$,
  because they survived in $H$. In particular when both connecting
  edges exist both are multiply supported.
* For an ordered family one can simultaneously assign distinct reverse
  witnesses to all but one index, each witnessing a reverse cell incident
  to its assigned index. Indeed deleting all reverse witnesses internal
  to any $J$ is feasible for (2), so there are at least $|J|-1$ of them.
  Apply Hall with one universal dummy. The same argument separately
  gives forward witnesses. The two assignments need not be disjoint.
* More generally split the index set into arbitrary blocks. Delete
  forward witnesses on every cell between blocks and reverse witnesses
  on every cell within a block. Surviving paths stay inside blocks.
  The **union** therefore costs at least $p-1$ for every partition.
  This tests overlap between the two types of payment.

These conditions apply in particular to the disjoint-spine contacts
in the partition argument of SpineRefunds. They do not force the
existence of cheap reverse cells in a general first failure.

## 4. Separation with arbitrarily many connecting triangles

For $p\ge2$ take (1) with all forward edges, $z$ seeing every endpoint,
and one additional point $w_{ij}$ adjacent just to $x_i,y_j$ for each
$i<j$. There are no other edges. Write $W$ for the set of additional
points. This graph is four-clique-free since $W\cup\{z\}$ is independent
and the other two parts are independent. All edges are marked.
Its cap is $|W|+p+1$. With $z$ one can take $W$ and all $x$ points
and at most one endpoint per pair. Without $z$, taking both endpoints
at $k$ indices forces at least $\binom k2$ omissions in $W$, and
$k-\binom k2\le1$.

Use the full neighbour rows outside each pair and $z$. Row $i$ contains
the earlier $x$ points, later $y$ points and $w$ points indexed by $i$
at either end. It contains no triangle since neither endpoint of pair
$i$ occurs, and covers all required link edges. No reverse cell has
another common neighbour. Consequently the construction gains $p-1$
vertices despite $\binom p2$ different forward witnesses.

The very same rows **without** the reverse contacts fail. All sites,
$W$, $y_1$ and $x_p$ form a safe set of size $|W|+p+2$. Neither endpoint
occurs in any row, and each site contact to a $w$ has its other endpoint
as a tip (the endpoint from the other index of that $w$). Thus this is
a failure of the actual cap bound for that output. The family is a
control below first-failure order, not a construction of a counterexample.

[Checks](reverse_contacts.py) verify the separation and the need for
transitive contacts in the decoder. The general result is a paper proof.
