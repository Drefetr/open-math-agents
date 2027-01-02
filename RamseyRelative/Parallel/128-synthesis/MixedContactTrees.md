# A contact tree for arbitrary shores

In [TerminalBanks](TerminalBanks.md) the two terminal groups
each had to admit a joint neighbourhood row. We remove both
conditions. A failure of joint legality can itself provide
an edge of the tree. The proof uses a smaller installation
with an exact test on actual maxima and also works for
smaller-cap recovery at a hub.

## 1. The tree statement

Use any four-clique-free graph $G$ of maximum order $L(C)$
at safe cap $C$. Safety forbids triangles and bare edges
(edges without a common neighbour). Take independent labels
$I$ and write $R_U=N_G(U)$ for $U\subseteq I$. The following
are the bad records in a group $U$:

* a triangle or an originally bare edge in $G[R_U]$,
* an edge in that row with an endpoint bare-adjacent to a
  member of $U$.

Legal means no bad record. Join two labels in $K$ when
their pair is legal. Let $A,B$ be arbitrary disjoint
nonempty subsets of one component of $K$. Paths in that
component may use other labels. Put $X=R_A\cap R_B$.

**Theorem.** Choose any vertex cover $D$ of the originally
marked edges of $G[X]$ (marked means not bare in $G$).
There is a tree on $A\cup B$ with the following realizations.

* Across the split, use a common neighbour as the designated
  point of a two-edge path.
* Within one shore, use a three-edge path whose middle
  edge belongs to a bad record of that shore. Designate
  one end of the middle edge.

All designated points are outside $I$. They are distinct
except that a point of $D$ may be designated twice. A
second use can be required to be across the split. This
bounds designated points only, with no disjointness claim
for the other interiors. In particular if $X$ spans no
marked edge there is no repetition at all. For two legal
shores the tree of TerminalBanks gives the stronger conclusion
without any restriction on $X$.

## 2. Only the selection with no tree edge matters

Let $P$ be the whole component and $W=V(G)-P$. Keep $G[W]$.
Install one site for each edge of a spanning tree on $P$ in
$K$, seeing its two labels' neighbourhood union. Add two
more sites joined to each other and seeing disjoint originally
safe rows $S_0,S_1\subseteq W$. These are the only edges
between sites. A set passes a row when it avoids its induced
isolates and contains no edge of that row.

There is no triangle with two sites. Each row is triangle-free
and contains no originally bare edge, so there is no four-clique
and the exterior part $T$ of any output safe selection is safe
in $G$. It passes all selected rows. Any $e>0$ selected tree
sites allow at least $e+1$ labels to return to $T$ in $G$.
Indeed each legal pair excludes all original bare singletons
and opposite triangle pairs, independence allows the returns
together and the edges form a forest. This already pays for
the at most one selected extra site.

The graph has one extra vertex. Thus a safe $(C+1)$-set
must exist. It uses no tree site, one extra site and an
original maximum $T$ disjoint from $P$ passing its row.
The precise exterior test keeps all output supports, including
tips at unselected sites. Conversely any such output-safe
exterior maximum passing an extra row gives an excess.
Only the forward implication will be needed.

**One-sided consequence.** Take the first row $N(b)$ for
any $b\in P$. No original maximum disjoint from $P$ passes
it, since $b$ could return. Thus for every originally safe
second row $S$ missing $N(b)$ there is a maximum disjoint
from $P$ passing $S$. For any $U\subseteq P$ for which
the originally bare contacts from $U$ lying in $S$ are
isolates there, this **one maximum** matches $U$ into
$T-S$ by actual edges. Indeed for every $J\subseteq U$,
remove $N(J)\cap(T-S)$ from $T$. The remaining contacts
in $S$ cannot block any label of $J$, so all of $J$ can
return. Maximal size gives Hall's inequalities.

## 3. Paying for a split without legal groups

For nonempty $U\subseteq A,V\subseteq B$ write $a=|U|$,
$b=|V|$, $X'=R_U\cap R_V$. On each side choose a set
$E_U\subseteq R_U-X'$ hitting every bad record of $U$
not wholly inside $X'$, and similarly $E_V$. Use any
cover $D'$ of the originally marked edges inside $X'$.
We claim
$$
          |E_U|+|E_V|+|X'|+|D'|\ \ge\ a+b-1.                    \tag{1}
$$

In $X'-D'$ take a maximal matching of size $m$. All these
edges are originally bare. Its unmatched points $F$ are
independent. If (1) fails put
$$
            c_U=|E_U|+|D'|+m,\qquad c_V=|E_V|+|D'|+m .
$$
Then $c_U+c_V+|F|\le a+b-2$. For either side a possible
row consists of its neighbourhood minus its private payment
$E$, all of $X'$ removed, then any subset $F_i$ of $F$
put back. Every bad record is hit, so this is safe with
the required bare contacts isolated. A passing original
maximum disjoint from $P$ could drop at most
$$
                         c_i+|F-F_i|
$$
points to return the entire side. Indeed it takes at most
one end of each matched edge, and after dropping the omitted
contacts the rest passes the singleton and pair tests.

If $c_U\le a-1$ and $c_V\le b-1$, split $F$ between the
rows so that both bills are below their group sizes. The
available omission budgets sum to at least $|F|$. The rows
are disjoint and neither can pass on such a maximum, contrary
to §2. If $c_U\ge a$, use instead the full neighbourhood
of a single label of $U$ and the row for $V$ with nothing
put back. These rows are disjoint and $c_V+|F|\le b-2$,
again impossible. The reverse case is symmetric.

The matching is important. Simply charging a shared bare
edge twice on each side would introduce an unnecessary
exception even in triangle-free graphs.

## 4. From bills to a single tree

Use one colour per exterior point, and a second colour for
each point of $D$ usable only across the split. Offer all
corresponding colours on every crossing pair sharing the
point. For a pair in one shore offer the ordinary colour
of either internal point of any three-edge path as in §1.
All these lists use actual vertices of $G$.

In a partition into $l\ge2$ parts choose one representative
per part using both shores. This is possible by starting
with a cross pair lying in different parts. Let the two
representative sets be $U,V$. All of $X'$ and the extra
copies from $D'=D\cap X'$ are crossing colours of the
partition. Moreover for every bad record in $U$ not wholly
in $X'$, a point outside $X'$ of that record supplies
another crossing colour. For a triangle take such a point
$x$ and an incident label $i$ of $U$. Some other point
$y$ of the triangle misses $i$ by four-clique exclusion.
Use its incident label $j$ in $U$. For a bare edge its ends
cannot share a label. For an edge with a bare spoke the
label of that spoke misses the other end. Thus either end
of such an edge can be designated. All constructed paths
use different representative labels at their ends.
The same argument applies on $V$.

Choose these points as $E_U,E_V$. They are private to
opposite sides relative to the representatives and are
disjoint from $X'$. By (1) there are at least $l-1$ colours
crossing this partition. The rainbow forest formula of
[PrescribedForests §2](PrescribedForests.md) now gives the
tree, with no need to reconcile trees from different tests.

## 5. A smaller-cap reduction without joint rows

Use the hub $h$, exterior $W$, payments $Y,Z$ and active
labels $P$ of [ClosedRequests §1](ClosedRequests.md).
Fix the common assignment of two-label triangle tips.
Partition $P$ into $c$ trees with a legal pair row per
tree edge. These rows must certify both labels' assigned
tests, including the bare singletons and opposite pairs.
Install their $|P|-c$ sites. Add a triangle-free template
$Q$ of $m$ sites with originally safe rows, disjoint across
template edges. No other site edges are used.

Credit a template site with a tree if, on any originally
safe exterior selection passing its row, it can certify
a nonempty set $U$ of that tree's labels after dropping
at most $|U|-1$ selected exterior points. Certification
requires all the same assigned tests. One sufficient rule
is to keep all but at most $|U|-1$ exterior neighbours
of $U$ in the row, requiring each retained bare or assigned
singleton to be isolated in the **whole** row. Drop the
omitted neighbours that occur. No test on the untrimmed
union is required.

Suppose every nonempty independent $J$ in $Q$ has at least
$|J|+1$ different credited trees in its union. Then the
output has cap at most $C-1$. Indeed each tree with selected
edges already supplies one surplus label in addition to its
edge count. In each credited tree with no selected edge
use the certificate from one selected site. The union of
the drops costs at most their sum, and the surviving tests
permit simultaneous returns to the same exterior selection.
This gives the strict gain if $J$ is nonempty, or if any
tree edge was selected. With no sites, return $h$.

Thus at a maximum-order first failure
$$
          |Y|+|Z|+c-m\ge L(C)-M(C-1)-1.                         \tag{2}
$$
For example a template of order $M(r)$ and independence
$r$ suffices if each site credits any $r+1$ trees. The
trees can depend on the site. The question of finding the
pair rows and sufficiently many such credits stays open.

## 6. Separation when all legal groups have size at most two

Take even $t\ge2$ blocks. Choose $q$ so large that for
$l=\lceil\log_2(2q)\rceil$ we have $t^2+2tl<q$.
Each block has one centre and $2q$ leaf labels. These
are abstract names for neighbours of $h$. Join the first
two centres to each other to mark the hub, with no further
link edges. Make the following exterior.

* Give each label a private pendant neighbour and each
  block $t$ common points seeing exactly its labels.
* For each pair of blocks take $t$ separate edges. Join
  the labels of one block to one end of each edge, the
  labels of the other to the other end.
* Give the leaf labels in each block distinct binary names
  of length $l$. For each bit use $t$ more separate edges
  in that block. Join each leaf label to the end indexed
  by its bit. The centre sees neither end.

The only triangle is at the hub. All exterior edges and
label contacts to the exterior are bare. The cap equals
one plus the exterior safe rank by replacing selected
labels by their missing private pendants and, in the
opposite direction, returning the hub.

Use a star per block. Each centre-leaf pair has independent
neighbourhood union on the exterior. Pair up the blocks
arbitrarily and use a template edge per pair. Split the
leaf labels of each block into two sets of size $q$. One
end of its template edge sees only the private pendants
of the first set in each of the two blocks. The other
uses the second sets. Each end credits both blocks.
For each set the omitted exterior neighbours number at
most $t+t(t-1)+2tl<q$. Independent selections take at
most one site per pair, so §5 gives order $|G|-1$ at
cap $C-1$, attained on the exterior.

Compare the group installation of
[TerminalBanks §4](TerminalBanks.md) under the same local
singleton tests. With fewer than $t$ payments, surviving
bare edges forbid any group meeting different blocks, or
using two leaf labels of a block. The compatible pair
graph has no cross-block edges. Every nonempty group
still requires a common point of its block, even allowing
arbitrary certifying full rows. Each system with positive
template independence bound $r$ needs groups of size at
least $r+1$. Thus $r=1$, the groups have size two and
there is no omission allowance. The connecting trees
force all its groups into one block. Their rows intersect,
so the template has at most one site and earns no gain
over the tree count. Each block still has labels and
costs at least one site. This separation concerns the
specified group construction. These controls are below
Ramsey order and have other cheap reductions.

[Checks](mixed_contact_trees.py) exercise the matching
bill, exterior maximum test and physical family. The
general arguments are on paper.
