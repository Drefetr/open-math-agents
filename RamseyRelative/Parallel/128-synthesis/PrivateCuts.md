# Cutting through the private neighbourhood

The private graph in [PivotBalance](PivotBalance.md) can be connected even by edges that need no protection at all. Here we cut **inside each side**. An internal edge losing its sole tip becomes bare and pays automatically. An edge with another tip only needs protection on selections that can actually use it.

The resulting connectivity theorem works for **every pair of vertices in one graph**. On a bare pivot edge only exact maxima can supply missing connections. For other pairs there is a second list, with a simultaneous requirement on every edge in a record, not just one. Section 5 gives a control with no nontrivial bipartite link component, a connected private graph and a successful internal cut.

## 1. Change the extremal choice

At the least failing cap $C$ take a four-clique-free graph $G$ of maximum order $L(C)>M(C)$, minimize marks, then **minimize** the number of triangles, then maximize the sum of squared marked degrees. One may minimize bare edges last. Here $M(C)$ is the triangle-free order at independence at most $C$. A mark is an edge of a triangle. Safety forbids bare edges and triangles. This is the opposite triangle tie-break from PivotBalance. We do not import its omitted-crossing conclusion. The arguments also apply at fixed failure order with these tie-breaks.

Fix any distinct $x,y$, writing
$$
 W=V(G)-\{x,y\},\quad D=N(x)\cap N(y),\quad
 A=(N(x)\cap W)-D,\quad B=(N(y)\cap W)-D.
$$
The private points $P=A\cup B$ have old owners $x,y$ respectively. Form the following initial groups on $P$ by equalities.

* Join the ends of every crossing edge from $A$ to $B$.
* For each $d\in D$ with exactly one bare contact to the pivots, join together all its private neighbours.

There are no initial equalities from edges internal to $A$ or $B$. Call those edges internal. An internal edge is **persistent** if it has a common neighbour in $W$, and **sole** otherwise. Give each group a bit. Switch the owner of each point with bit one. Keep $G[W]$, the incidences to $D$ and the status of $xy$ as an edge or nonedge.

**Accounting.** No triangle is created except as the transfer of an old triangle to the other owner. An exterior triangle still exists. A triangle on both pivots stays. On just one pivot, a pair in $D$ stays at both owners, a private-to-common edge follows its private endpoint, and a crossing edge still has opposite owners. An internal edge keeps a pivot tip exactly when its bits agree. A four-clique on one pivot would need all its private points originally on the same side, since opposite sides see opposite owners on every crossing edge. This would already have given a four-clique there. A four-clique on both pivots cannot arise because $D$ is unchanged.

The number of triangles falls by exactly the number of split internal edges. The number of marks cannot rise. On $W$ only sole internal edges can change status, becoming bare when split. A private contact that was bare stays bare at its new owner. At a common point with exactly one bare contact, the pivots are nonadjacent, the point is isolated in $G[D]$, and all its private neighbours belonged to the other owner. There is at least one such neighbour. The second equality rule means the bare contact simply follows their flip. Two bare contacts at a common point stay bare. Two marked contacts can lose marks but cannot gain any. In particular **every assignment splitting even one internal edge must create a safe excess** by the extremal choice.

## 2. Projecting the exact maxima

Work throughout with subsets of $W$ safe with statuses frozen in $G$. An output-safe exterior selection must be one of these. At each owner the items are its bare neighbour singletons on $W$ and the edges of its link on $W$. An item fires if contained in the selection. It blocks taking that owner. An edge within $D$, or a singleton bare to both pivots, blocks both permanently. Ignore any selection containing such a permanent obstruction.

For every remaining exterior safe $C$-set $T$ choose one firing item at each owner. Both exist by the cap. Give each chosen item a representative bit as follows.

* Use the private point for a private bare singleton or a private-to-common edge. For a common bare singleton use any private neighbour, by the second equality rule.
* For an internal pair use either endpoint. If persistent, also join its two ends by an equality. If sole, impose **no** such equality. When split the entire selection becomes forbidden.

Join the two representatives by an equality. All choices are independent across maxima. With these additional equalities no single-pivot excess can occur. If the exterior selection survives, both its chosen items still fire on opposite owners. Each maximum has cost at most three joins, only one if neither chosen item is a persistent internal pair.

## 3. What can block a simultaneous cut?

Let $k$ be the number of groups after Section 2, and $k_0$ the number after joining every internal edge as well. Set $r=k-k_0$. The following tests use the chosen groups **before** those final joins.

When $xy$ is bare use an empty list. Otherwise take each exterior safe $(C-1)$-set $T$, excluding those meeting $D$ if $xy$ is an edge. Discard it if it contains any of the following:

* a bare singleton at either pivot,
* a link edge inside $D$ or between $D$ and $P$,
* a sole internal edge.

None can occur with both pivots. The first two types keep a blocker at some owner. The last either keeps a blocker or becomes bare. Record the set $E_T$ of internal edges contained in $T$. All are persistent, and the set is nonempty since otherwise $T+x+y$ was safe originally. Discard a record with an edge inside a group. Identify repeated edge sets.

**Cut theorem.** Every assignment splitting an internal edge must split **every edge of some one record**. In particular

1. choosing any one edge per record and joining its ends must connect the ends of **all** internal edges,
2. at least $r$ distinct records are required, and any such choice yields a forest of $r$ different records spanning the missing connections,
3. writing $s(E)$ for the binary rank of the endpoint differences of a record on the $k$ groups, one has
$$
             \boxed{\quad\sum_{E\ \mathrm{bipartite}} 2^{-s(E)}
                          \ \ge\ 1-2^{-r}.\quad}                      \tag{1}
$$
Bipartiteness is tested after projecting onto groups. One can discard nonbipartite records also in the first two conclusions.

**Proof.** A required excess has exactly $C+1$ points after truncation. The exterior alone cannot supply it, and the single-owner case was excluded. Thus it uses both pivots. Its $C-1$ exterior points pass all filters above. Any unsplit internal edge would block its owner, proving the simultaneous assertion. If some internal edge remained disconnected after all chosen joins, flip just one resulting component to contradict the assertion. The forest bound follows by keeping independent joins. Finally take independent fair bits. All internal edges remain unsplit with probability $2^{-r}$. Splitting a whole record requires opposite bits across each projected edge. This has probability zero for an odd cycle and otherwise $2^{-s(E)}$, since one bit is free per connected component, including isolates. The union bound proves (1).

There is an additional local check on a witnessing $T$. Each endpoint of every recorded edge must still have a marked contact, since both pivots occur. It must therefore have an adjacent point outside $T$ in $D$ or on its own original side with the same flip bit as itself. A crossing neighbour cannot help. For the two ends of a split edge these supporting points must be distinct, since the original owner's link is triangle-free. Also each recorded edge has an exterior tip outside $T$ by safety. These are necessary conditions on the **same** assignment and selection.

**Bare pivot edge.** Here $r=0$ for every choice in Section 2. If the initial grouping has $h$ groups and joining all private edges would leave $h_0$, the exact maxima must supply at least $h-h_0$ independent joins, hence at least $\lceil(h-h_0)/3\rceil$ distinct maxima. More precisely the sum over the chosen maxima of one plus their numbers of chosen persistent internal pairs is at least $h-h_0$. No near-maximum count enters this case.

**Marked pivot edge.** At $r=0$ one may still flip the resulting groups freely with $xy$ kept. The marked-degree balance and the erasure test from [PivotBalance, Sections 2 and 3](PivotBalance.md#2-all-switches-keeping-the-edge) apply to these flips because they preserve the number of triangles. The omitted-crossing argument there uses a different tie-break.

## 4. A consequence at deficit zero even for nonadjacent pivots

Already in the **initial** grouping take any union $U$ with

* no neighbour of $D$ in $U$,
* no internal edge with both ends in $U$,
* at least one internal edge leaving $U$.

There is an exterior safe $C$-set $T$ and a pivot $z$ such that **every** firing item of $z$ meets $U$. No point of $U$ originally owned by the other pivot is in $T$. Moreover $T+z$ is an actual erasure witness after deleting just the contacts from $z$ into $U$, with support recomputed.

Indeed flip just $U$, without Section 2. Each moved contact is now bare. Its private neighbours on the same original side stayed behind, crossing edges still have opposite owners, and it sees no common tip. Thus a double excess cannot use any moved point. Without such a point it would already have been an excess in $G$. We split an internal edge, so a single excess $T+z$ must occur. All unchanged items disjoint from $U$ still fire at the same owner. In particular all old blockers of $z$ on $T$ meet $U$, and the newly incoming contacts exclude their points. To pass to the stated erasure, remove the newly installed bare edges and restore the old contacts of the other pivot. Removing bare edges changes no support, and restoring edges at the absent pivot can only supply extra support on the selection. This proves the witness assertion.

In particular, if $u$ individual initial groups satisfy the three conditions, there are at least $\lceil u/4\rceil$ different exact exterior maxima. Fix one firing item per owner per maximum. Each maximum can pay only for groups hit by its two chosen items, at most four. This conclusion is independent of the number of near-maximal selections. For a singleton group the erasure is of just one edge, and the witness avoids the opposite pivot.

Equivalently after **any** choices in Section 2, every resulting group with an internal edge leaving it must contain a same-side edge or see $D$. Otherwise it would be one of the unions just considered, while its switch cannot have a single excess. This excludes the possibility of using arbitrarily many double records to compensate for a missing local support.

## 5. A connected obstruction that splits

Use a triangle $xyd$, a path $a,a',b',b$, and the contacts $xa,xa',yb,yb',da,db$. Keep $a'b'$ bare. For every edge of this base except the three edges of $xyd$ and $a'b'$, glue on an icosahedral graph along that edge with otherwise fresh vertices. One may use any positive number of copies per such edge. Finally give each point other than $x,y,d$ in the resulting core its own new private leaf.

For a direct model of the attachment take two pentagons $u_j,v_j$, indices modulo five. Join $u_j$ to $v_j,v_{j-1}$ and add two poles, one seeing all $u$ points and the other all $v$ points. Every link is a pentagon. Edge gluing introduces no mixed triangles between the fresh interiors and the rest. The base and attachments are four-clique-free. Each nontrivial link component contains a pentagon since each of the three links at $x,y,d$ connects the other two triangle points to a contact with an attachment via $a$ or $b$. All other marked base contacts have attachments directly.

Write $m$ for the number of leaf pairs. The cap is $m+2$ by the pairs and the triangle, attained by all leaves with $x,y$. There is just one common tip $d$. All leaves with $x,y,d$ are safe after erasing $xy$ alone, since both contacts to $d$ retain support. The private graph is connected. The base path connects its two sides and the fresh private neighbours from each attachment at a pivot connect along a pentagon to its old neighbour on that path. Even flipping every full component independently therefore leaves the same excess after erasure.

Now move the only private $x$-neighbour $a$ of $d$ to $y$. This cuts inside the $x$ side while respecting the sole crossing $a'b'$. A triangle is lost on $xaa'$. All cut internal edges have other tips in the attachments. The transferred contact to $a$ is still marked via $d$, and every private neighbour left at $x$ retains a link neighbour since the affected attachment links are pentagons. Thus even the total mark count is unchanged at this step. Every selection still pays the leaf pairs and $xyd$, so the cap cannot rise. Erase $xy$ as well. The contact $xd$ is now bare, so at most two of $x,y,d$ can occur. This gives strict mark descent. The family is below Ramsey order and the attachments have redundant edges. It separates the switches, not the extremal hypotheses.

[Checks](private_cuts.py) test the accounting, projections and controls. The remaining obstruction is connectivity already supplied by crossing contacts, or by a simultaneous system of actual selections satisfying the cut theorem. No argument yet excludes those alternatives at Ramsey order.
