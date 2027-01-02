# Paying for a return by losing a marked vertex

Choose a four-clique-free graph $G$ of maximum order $L(C)$
at safe cap $C$, **then minimize the number of vertices
in triangles**. Throughout use this same graph. This does
not impose minimum marked edge count or the profile choices
of other notes. At a failing cap $L(C)>M(C)$ there is a
marked vertex, since otherwise the graph is triangle-free.
Safety excludes triangles and edges without tips.

The two applications of this choice are a simultaneous
maximum avoiding an entire recursive block and a same-order
descent test at every marked hub. In the latter the number
of terminal blocks need not be small.

## 1. A maximum avoiding a block and a prescribed set

Use the independent-label construction of
[RecursiveCredits §1](RecursiveCredits.md). In brief, a
block $P$ of $p$ independent labels has $p-1$ mutually
nonadjacent sites on originally safe exterior rows. For
every originally safe exterior selection passing any $j>0$
of these rows, one can drop exterior points and return labels
of $P$ with net gain at least $j+1$. A selection passes a
row if it misses all induced isolates and contains no edge
of the row. The construction starts with singletons, joining
two blocks by one site whenever a passing selection permits
a net gain of one in each child. A merge with no selected
site in a child uses that child's gain, and an active child
already has a surplus of one.

Work with exterior $W=V(G)-P$. If the construction started
on a larger independent label set, the other labels can be
left in the exterior as they are anticomplete to $P$ and
miss every row. In particular any connected set in the
legal-pair graph has such a system by taking a spanning tree.
A legal group has a safe neighbourhood union with all original
bare contacts to the group isolated in that union.

**Theorem.** Suppose all labels of $P$ are marked. For
every independent $S\subseteq W$ there is one original
maximum $T$ disjoint from $P\cup S$. This works even when
$S$ sees every label. Moreover each edge in $T$ with no tip
in $W$ has both ends together in at least one merge row.

Keep $G[W]$ and the $p-1$ sites and install a last isolated
site in the site graph with exterior row $S$. Each exterior
edge receiving a site tip was originally marked by row
safety. Each row is triangle-free, hence there is no
four-clique. No previously unmarked exterior vertex becomes
marked. The last site has only bare contacts, so at most
$p-1$ new vertices are marked. This restores order with
strictly fewer marked vertices. Consequently some safe
$(C+1)$-set occurs. It cannot use any merge site since
the net surplus of one would pay even for the last site.
Its exterior part must therefore be an original maximum
avoiding $S$, with exactly the support qualification stated.
For mixed labels the same conclusion holds if the number
of nonindependent merge rows is strictly smaller than the
number of marked labels removed.

## 2. Joint blocker costs and odd cycles

For $U\subseteq P$ let $B_U$ be the union of its originally
bare neighbours and $F_U$ the union of the edge sets of
its links, on $W$. The maximum $T$ from §1 satisfies,
**simultaneously for all** $U$,
$$
 |B_U\cap T|+\tau(F_U[T-B_U])\ge |U|,                            \tag{1}
$$
where $\tau$ is vertex cover number. Indeed remove the listed
bare neighbours and a minimum cover and return all of $U$.
No additional conflict uses two labels. All counts use the
same original tips. Project each bare singleton and each
whole link pair present in $T$ to any point of that blocker.
For every projection the labels can be matched to distinct
projected points in this same maximum, by (1) and Hall.

In particular, for **every independent** $S\subseteq W$,
$$
          |B_U-S|+\tau(F_U[W-(B_U\cup S)])\ge |U|.               \tag{2}
$$
To see this one may drop $B_U-S$ and cover the indicated
edges before restricting to $T$. At equality every point
of the resulting minimum payment must occur in $T$, and
exchanging that payment for $U$ gives another maximum.
This holds for every minimizing cover at the chosen $S$.

For a legal group of marked labels take $P$ to be the
group itself. Put $R=N(U)$ for any nonempty $U\subseteq P$.
Then
$$
       \boxed{\quad\operatorname{oct}(G[R])\ge |U|,\quad}         \tag{3}
$$
where oct is the least number of vertices whose deletion
leaves a bipartite graph. Indeed for a deletion $D$ making
the row bipartite, choose one shore $S$ containing all
bare contacts outside $D$, possible since these are
isolates. After deleting $D$ and $S$ the other shore is
independent, so (2) charges at most $|D|$. At equality,
for every such shore choice there is an original maximum
missing $P\cup S$, containing $D$, and admitting the
exchange $D\to U$. The maximum may change with the shore.

For example a common neighbourhood of $p$ marked twins
needs at least $p$ deletions to become bipartite. More
generally $|R|\le C$ by legality. The two largest classes
of any proper colouring can be kept, so if the nontrivial
row has chromatic number $q$ then
$|U|\le (1-2/q)|R|$. In particular a three-colourable
legal row can serve at most $C/3$ marked labels.
The test (2) still applies to the recursive systems with
no legal joint row.

## 3. A reset at every marked hub

Fix any marked $h$. Let $P$ consist of its marked neighbours
(those on marked spokes), $p=|P|$, $B=N(h)-P$, and
$W=V(G)-(\{h\}\cup P)$. Thus $B$ is independent and misses
all of $P$. Take any $p$ originally safe rows in $W-B$,
allowing repetitions. Keep $G[W]$, put one independent
site per row, and put a new hub adjacent exactly to all
sites and $B$.

Every hub contact is bare, and all other new triangles
lie over originally marked exterior edges. As in §1 this
is a four-clique-free graph of the original order with
at least one fewer marked vertex. An output safe selection
using the new hub avoids the sites and $B$, and can
return $h$ in $G$. Thus **for every row list** one exterior
selection $T$ must satisfy
$$
            |T|+\#\{\text{rows passed by }T\}\ge C+1.           \tag{4}
$$
Here $T$ must be safe in the output with all installed
supports. Conversely any such $T$ yields the excess by
using every passing site. This is an exact test. A way
to contradict it is to return as many labels net of
drops as the number of passing rows, allowing $h$ as
an alternative return if compatible. There is no extra
unit to fund and no bound on the number of blocks.

In particular, fix the two-label tip assignments of
RecursiveCredits on $P$. Take the usual tests on $W$,
with site rows avoiding $B$. If every terminal block has
a credit row, use the merge sites plus one such row per
block. An active merge system pays for its extra site.
An inactive one uses its credit if selected. This would
contradict (4). A merged block already has a credit row
from its last merge. Hence some singleton has no credit
row. The next rule bypasses this fixed ownership obstacle.


## 4. Sharing vetoes across incompatible endpoints

Partition $P$ into groups $A$. In each group choose $t_A$
guard labels, **independent across the entire guard set**.
Use the following rows in $W-B$, all originally safe.

* Use $|A|-t_A$ copies of a full row for $A$. Passing
  this row must allow every member of $A$ to return
  individually. The neighbourhood union on $W$ suffices
  if it is safe with all bare contacts isolated.
* Use one row per guard, passing which allows that guard
  to return individually.

Assign every triangle $ijv$ with $i,j\in P,v\in W$ to
one of its label ends $i$. At each group distribute the
triangles assigned there among its guard rows. Require
each such row to receive triangles assigned to just one
label (possibly different from its guard) and to exclude
all their exterior tips as row isolates. For a triangle between
groups assigned to a guard, require its own row to veto
the tip.

These conditions contradict (4). In a group with a passing
full row, start by returning every label. Otherwise return
only its passing guards. In this second case no surviving
two-label triangle can be assigned to that group. An internal
one would join two guards, and a crossing one assigned to
a returned guard would have its tip excluded. In each group
with a passing full row drop the assigned endpoints of all
remaining conflicts, at most one per failed guard row.
The survivors number at least the passing site count.
All remaining returns coexist since there is no triangle
inside the link and every link edge had tip $h$.

## 5. Many failures of singleton ownership

Take $m$ modules sharing only the hub $h$. The marked
neighbours in each form a path $x,y,z$. Give $xy$ one
common exterior tip $v$. At each of $x,y$ make its
exterior neighbourhood a pentagon through $v$, the two
rims otherwise disjoint. Give every rim edge a private
support point adjacent only to its ends. Give $z$ a
private pendant. No other edges are used. One can add
arbitrarily many private neighbours of $h$ as $B$.

This is four-clique-free. The two rims have no triangles,
the common tip of $xy$ misses $h$, and no private support
point is in a label row. The full row of both rims and
the pendant is originally safe. Take two copies and
the guard row consisting of $v$ and the pendant, with
guard $z$. That row vetoes the only exterior tip of
a label pair. The rule of §4 works simultaneously in
all modules.

In contrast, assigning $v$ to either endpoint makes
its singleton credit impossible. The singleton cannot
afford any drop. A row excluding $v$ must contain it
as an isolate. Every rim edge is an originally safe
pair and must fail the row test. The two neighbours
of $v$ are outside the row. Whenever one end of a rim
edge is outside, its other end must be an isolate.
Alternation around an odd rim is impossible. This
obstruction persists for any number of modules.

The example tests the mechanism below extremal order.
The universal issue is whether the same-order test (4)
can always be defeated at some marked hub. Dense conflicts
between the full rows' required contacts and a shortage
of usable guards can still prevent the displayed rule.

[Finite checks](marked_vertex_returns.py) test the
return counts, blocker costs and physical example. No
numerical Ramsey computation or formal verification
is used.
