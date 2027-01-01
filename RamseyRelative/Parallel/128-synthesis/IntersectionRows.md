# Returning both pivots from the intersection of omissions

The equality family of [TwinSplits](TwinSplits.md) admits a **strict
order gain**. Keep one more old vertex, let each new site exceed
the old split budget by one, and charge only blockers that survive
all the selected rows. The construction works for arbitrary deletion
cost in twin pairs. It does not need any secondary extremal choice.

The relevant order condition is that **each index has an incomparable
partner**. The partners need not be distinct. For a unique perfect
matching and unmarked pivots this condition is exact for the
intersection count below. With marked pivots we give a sufficient
version using the two actual links.

## 1. An order gain

Let $G$ be four-clique-free with safe rank at most $C$. Safety
excludes bare edges and triangles. Take nonadjacent $o,x$ and
delete any $D$ outside them containing all common neighbours.
Suppose every originally safe set through both avoiding $D$ has
size at most $C-h$. Write
$$
 m=h+1,\qquad U=N(o)-D,\qquad V=N(x)-D.
$$
Use the full crossing graph or any projection $F$ of
[SplitCompletion, §1](SplitCompletion.md). Explicitly, on
$U\cup V$ take one crossing edge from each original bare edge,
triangle and edge incident to a bare neighbour of its own pivot.
All records cross. Extra original crossing edges are allowed.

Suppose there are lists of distinct $u_i\in U,v_i\in V$ indexed
by a partially ordered set $P$ of size $m$ satisfying

1. Every edge of $F$ has form $u_i v_j$ with $i\le j$.
2. For incomparable $i,j$ neither $u_i u_j$ nor $v_i v_j$ is
   an edge of $G$.
3. Every index is incomparable with some other index.

There is no requirement that the diagonal edges exist. Then
$$
                   L(C)\ \ge\ |G|-|D|+m.                         \tag{1}
$$
In particular a maximum-order first failure cannot have such
lists after **any** deletion of at most $h$ points. This applies
also when the requested deficit becomes available only after that
very deletion.

**Construction.** Join $ox$, now bare. Install $m$ independent
sites. Site $i$ sees $U\cup V$ except
$$
             \{u_j:j\in S_i\}\cup\{v_j:j\notin S_i\},
             \qquad S_i=\mathord\downarrow i.
$$
The omissions cover $F$ by downward closure. Each row is originally
safe and every retained original bare neighbour of its own pivot
is isolated in the row. Thus no old bare edge gains a tip and no
four-clique appears. The old part of every output safe selection
is originally safe.

Suppose the selection uses a nonempty set $I$ of sites. Put
$$
 t=|I|,\quad A=\bigcap_{i\in I} S_i,\qquad B=\bigcup_{i\in I} S_i.
$$
If $o$ is missing we can restore it by dropping just the selected
$u_j$ with $j\in A$. Indeed a selected original bare neighbour
must be omitted by every used row. A selected edge of the link
must meet every omission set, since otherwise a selected site
completes a triangle. If only one endpoint is listed it must
therefore be omitted throughout. For two listed endpoints their
indices are comparable by condition 2, so the lower one belongs
to every ideal meeting that edge. The same proof for $x$ drops
only selected $v_j$ with $j\notin B$, using the higher endpoint.
There is no mixed blocker through both pivots in $G$.

The following three bounds pay respectively when only $o$ is
missing, only $x$ is missing, or both are missing:
$$
       |A|\le m-t,\qquad |B|\ge t,\qquad |B-A|\ge t-1.           \tag{2}
$$
Indeed $I\subseteq B$ and at most one index of $I$ belongs to
$A$. If one does, it is least in $I$. Its incomparable partner
lies outside both $I$ and $A$, paying for the overlap in the
first bound. Restoring the missing pivots therefore increases
the old count by at least $t-h$ in every case. The restored set
has size at most $C-h$, proving (1). With no sites the original
cap suffices.

The extra unit for two missing pivots is essential for a single
site. For several sites an edge in a link could meet every omission
without a common endpoint if condition 2 were dropped.

## 2. Exact boundary for the count

Suppose the active crossing graph (discard isolates) has a unique
perfect matching of size $m=h+1$, and both pivots are unmarked.
Use the full graph. Index its matching $u_i v_i$ and take the
transitive closure of $i\le j$ for $u_i v_j$ present. A nontrivial
directed cycle would rotate the perfect matching, so this is a
partial order.

Consider arbitrary rows obtained by omitting covers of this graph.
Charge a missing pivot the number of points omitted on its shore
by **every** used row. Require that for every nonempty sublist,
the number of sites plus those charges be at most $h$ plus the
number of missing pivots for each of the three missing patterns.
This uses only the uniform deficit. The maximum certified count is
$$
 \begin{cases}
 m & \text{if no index is comparable with every index},\\
 m-1 & \text{otherwise}.
 \end{cases}                                                      \tag{3}
$$

Indeed a single row with both missing can omit at most $m$
points. Each matching edge needs one omission, so the row is
exactly of the form above for some ideal $S$, possibly not
principal. Equations (2) are precisely the count tests on these
ideals. In particular the total is at most $m$. If $z$ is
comparable with every index, rows missing $z$ from their ideals
have union within the strict predecessors of $z$. Rows containing
$z$ have intersection containing its whole principal ideal.
Applying the two one-missing tests to the respective nonempty
groups bounds their combined size by $m-1$. Conversely use the
$m-1$ nonempty proper prefixes of any linear extension. Their
distinct sizes immediately give (2). Section 1 covers the other
case. This proves (3), including $m=1$.

This obstruction concerns the uniform count. A particular old
selection might never realize a charged pattern or might admit a
better restoration. No necessity for arbitrary graph operations
is asserted.

## 3. Suppression with actual links

In the notation of [SplitCompletion](SplitCompletion.md), fix
$K$ containing the common neighbours and use a deficit $h$
valid avoiding $K$. Write $k=L(C)-|G|$. If a subgraph $Q$ of
the projected crossing graph fits conditions 1–3, then
$$
                \nu(F-E(Q))\ge h+1-k-|K|.                         \tag{4}
$$
Delete a minimum cover of the complementary edges. List entries
lost to this deletion can be left as empty slots throughout
section 1. The corresponding charged counts are upper bounds.
Bipartite matching-cover duality gives (4). This allows a whole
matching of size $h+1$ in $Q$, which the old extreme splits
could never cover. The old test remains available separately.

For example, even with **both pivots marked**, a crossing
matching of size $2h+1$ at distance three is impossible at
maximum order for $h\ge 5$. On its indices join two if their
left or their right points are adjacent in the corresponding
link. Each of these two link graphs is triangle-free. Among
any six indices there is a compatible pair (a nonedge of the
union), since a two-colouring of a complete graph on six points
has a monochromatic triangle by the three neighbours of one
colour at a vertex. Among eleven indices there is a vertex
with at least two compatible partners, since otherwise
choosing one point per component would give six with no
compatible pair.

For odd $m$ first reserve a triple consisting of a centre and
two compatible partners. Order the partners and leave the centre
incomparable to both. Fill the other slots, or all slots for
even $m$, with compatible pairs, incomparable within each pair.
There are always at least $h+2$ indices before the last pair.
Order these groups successively with every earlier point below
every later one. Apply (4) to the selected $m$ edges. Only $h$
remain. The same argument for unmarked pivots just uses an
antichain for every $h\ge1$.

Consequently the old $2h+1$ edge equality is impossible in
these regimes even without assuming a matching. If two edges
share an endpoint, delete it and at most $h-1$ further points
to leave at most $h$ edges, covered at every old split. The
main restriction is (4) on arbitrary ordered subgraphs, which
can be much denser than a matching.

## 4. From equality to a strict gain

Take the family of [RowPacking](RowPacking.md) with $h\ge1$
ordinary paths $o,a_i,b_i,x$, another $h+1$ such paths whose
middle edges are extended to separate pentagons, and a private
leaf at each hub. Its cap is $C=2+h+2(h+1)$ by the two pendant
pairs, ordinary edges and pentagons. Take the leaves, one point
per ordinary edge and two per pentagon. Through both hubs the
ordinary edges contribute nothing and each pentagon still
contributes two points away from its middle edge, giving deficit
$h$.

With this uniform deficit the old split operation cannot gain.
After at most $h$ deletions at least $h+1$ disjoint middle edges
remain, and more deletions already cost all the sites.
[TwinSplits](TwinSplits.md) used an equal-order change on this
family. Instead delete just $h$ pentagon points $a_i$ on distinct
paths. Use the antichain on the remaining $h+1$ edges. Section 1
gains one vertex. The old cap is attained even in the output by
the same leaves, ordinary choices and pentagon pairs away from
the middle edges. This family is below Ramsey order.

The open step is to force an appropriate suppression or another
gain in an actual maximum-order counterexample. Dense crossing
graphs with a compulsory order can escape (3), and large
comparative payments alone still need a conditional deficit.
No bound on lost twin pairs is used here.

[Checks](intersection_rows.py) test the count, both links and
the original and output ranks of the family.
