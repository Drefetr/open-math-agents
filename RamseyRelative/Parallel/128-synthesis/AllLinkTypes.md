# Comparing all link types in one extremizer

At maximum order we can keep the unrestricted hub of
[TopComponents](TopComponents.md) and obtain the same rooted
routing bound at **every marked hub** for centres of lower link
type, with ties as specified below. In this same graph every
nonadjacent pair with a marked endpoint has a path of length
exactly three. When the common part of the links is separated,
one can forbid a prescribed marked step in each private component
on the preferred side. The graph has essential bare edges and
no nontrivial bipartite link component. No chromatic bound is
assumed.

## 1. One choice at all thresholds

Use a four-clique-free graph $G$ of maximum order $n=L(C)$ at
safe cap $C$, where safe sets omit triangles and edges in no
triangle. At a failure $L(C)>M(C)$ there is a mark. A link is
the graph on the open neighbourhood. Use the finite linear
extension of connected homomorphism types of order at most $n$
from [CoreFibres](CoreFibres.md), with lower chromatic number
first. A map from $D$ to $F$ puts $D$ weakly below $F$, and
equality means maps both ways. Ignore isolated link points.

For each threshold $t$, the profile $T_t(v)$ is the **physical
edge set** of the link components of type at least $t$. In
descending threshold order, minimize lexicographically

1. the number of distinct nonempty profiles at this threshold,
2. the sorted list of their class sizes, smallest first.

Only after all thresholds minimize the number of marked edges,
then the number of bare edges. Bare edges are essential since
erasing one changes no triangle and hence no profile. We do not
assume minimum marks among all graphs of this order.

The first occupied threshold and its classes are optimized
exactly as in TopComponents. The following accounting applies
at each threshold separately. If empty profiles stay empty
and each nonempty class has a single output profile, then losing
a class or merging two is a strict improvement in the first
coordinate. If neither happens, class sizes just count the
surviving representatives with their multiplicities. Replacing
one member of a smaller or equal class by an extra member of
a different larger or equal class strictly improves the sorted
list. Losing a member with no increase elsewhere also improves
it. A strict improvement at any level suffices if all higher
levels are weakly improved.

## 2. Transport and the hub tree

Write $\lambda(h)$ for the highest type at a marked vertex $h$.
For each component $D$ of its nonisolated link choose a core
map $\phi_D$ constant on equal open neighbourhoods. In the
core choose a nonempty independent set with independent open
neighbourhood and take its preimage $H_D$. Singletons work
by triangle exclusion, so any specified point can be included.
Put $H=\bigcup H_D$, $U=N_{\rm link}(H)$ together with the
isolates, and $V=N(h)-(H\cup U)$. The first two parts are
independent. Each component left on $V$ has type strictly below
its source, since it maps to the core missing the chosen set.
A reverse map would give a nonsurjective endomorphism of the
core. The partition is constant on equal nonempty open
neighbourhoods, as in [TopComponents §2](TopComponents.md).

**Routing theorem.** Fix any marked $h$. Take independent labels
$\{h\}\cup P$. At $t=\lambda(h)$ require every centre in $P$
to have empty $T_t$ or to have highest type $t$ and class
size at least that of $h$ at $t$. The labels have a spanning
tree with disjoint path interiors outside the labels. Between
centres use one common neighbour outside $N(h)$. From $h$ use
a common neighbour or a path $h,x,y,i$ with $x\in N(h)-H$
and $y\notin N(h)$.

Here is the extension of the proof, including the higher levels.
Use the deletion and two-copy construction of
[TopComponents §§3–4](TopComponents.md). If deleting $Y$ outside
the labels leaves disjoint neighbourhoods and only forbidden
three-step starts, replace $h$ and all centres by two copies
per centre, each seeing its surviving old row and respectively
the surviving $U,V$. Join opposite copies of different centres.
The same return argument pays the cap. For nonempty $P$ we
need $|Y|\ge |P|$. Only the tie $|Y|=|P|-1$ needs checking.

At **every** threshold $s\ge t$ the physical transport proof
there applies to $T_s$. An exterior link maps locally to the
old one, sending each copy to its centre or to $h$ according
to which row part sees that exterior vertex. Components below
$s$ cannot contribute. To recover the profile lift the surviving
old profile edges away from $h$ to all copies, and lift edges
through $h$ only on $V$ to its corresponding copies. Keep just
components still of type at least $s$. If an old profile contains
an edge at $h$, it contains all edges there, so it determines
the full link neighbourhood of that exterior vertex in $N(h)$
and hence the $V$ bit. With no such edge the bit is irrelevant.
At a centre copy the extra components are strictly below $t$,
so only the first lift contributes. These rules preserve equality
also between a centre and an exterior vertex with the same
profile, since no centre profile has an edge at $h$.

Above $t$ neither the deleted hub nor any doubled centre has
a nonempty profile. Exterior deletions can only improve the
score or leave it unchanged. At $t$, if class count stays fixed,
the hub class shrinks and every smaller class can only shrink.
Indeed a centre with the hub profile loses all its profile
edges since their endpoints were common neighbours removed by
$Y$. Thus such a centre cannot represent a surviving class.
The sorted list improves. This proves the deletion bound.
Applying the same bound to one representative per block gives
the tree by the subpartition argument of TopComponents §4.
In particular a smallest class at the highest occupied threshold
still supplies an unrestricted hub.

## 3. Comparing a pair below its shared components

For nonadjacent $h,i$ put
$$
 K=N(h)\cap N(i),\qquad A=N(h)-K,\qquad B=N(i)-K.
$$
Suppose $K$ is anticomplete to $A\cup B$. If the full link
edge sets differ, let $t$ be the highest threshold at which
the profiles differ. Orient the pair so $T_t(h)$ is nonempty
and $T_t(i)$ is empty or has class size at least that of $h$.
This orientation is fixed before choosing forbidden points.

**Pair theorem.** Apply the split of Section 2 just to $G[A]$.
There must be an edge from $A-H$ to $B$.

Suppose otherwise. Remove $h,i$ and install two nonadjacent
copies of $i$ on rows
$$
                         K\cup B\cup U,\qquad K\cup B\cup V.
$$
Each extra part is anticomplete to $K\cup B$. No exterior
bare edge gains a tip, and there is no four-clique. Selecting
one copy permits $i$ back. With both selected, all original
bare contacts in $K$ and all selected pairs in its link are
already tested by the copies. In $A$ the isolates and $U$
are excluded, and no edge on $V$ can be selected. Thus $h$
also returns. This proves the cap bound.

At every $s\ge t$ the two copies have the old $i$ profile
on the exterior, because all private components of $h$ have
type at most $t$ and their extra parts strictly decrease.
Indeed any higher private edge would distinguish the profiles
earlier. Components on $K$ are identical in the two links.

For the exterior profile reconstruction retain old edges away
from the pair, lift every edge through $i$ to both copies,
and lift old edges $hz$ only when the exterior vertex and $z$
are both in $V$, to the second copy. Filter at $s$ as before.
At points of $K$ all old link edges through $h$ are duplicated
through $i$ with the same other end, so the local map uses
$i$ there. This also justifies the filter, since an edge $iz$
and its duplicate $hz$ lie in the same old component. When a
profile contains an edge through $h$, the full neighbourhood
at $h$ in that profile determines the split bit on $A$.
The shared case is recognizable by the corresponding edge
through $i$, and needs no extra lift. Thus equal old exterior
profiles have equal new profiles. The rule also gives the
copy profile for any exterior vertex tied with $i$.

At thresholds above $t$ the two old labels were in the same
class, so the replacement cannot worsen either coordinate.
At $t$ count both copies as descendants of $i$, none of $h$.
Section 1 gives strict improvement, proving the theorem.

Consequently if the private link edge sets are not both empty,
either a bare private first step reaches the other private side,
or in **one** private component the reached points cannot all
be forbidden together. In particular at least two different
points there are reached. For general $K$, any edge between
$K$ and the private sides already gives a length-three path.
An edge inside $K$ does too. If neither occurs and either
vertex is marked, the two full profiles differ, and the pair
theorem applies. This proves the length-three assertion for
all marked endpoints. The stronger private conclusion explains
why simply saturating the graph by adding bare edges would not
suffice.

## 4. Removing bipartite components in the same graph

Suppose a link has a bipartite component $D$ with an edge.
Take the **whole** class of vertices having that same full
link edge set. These vertices are independent, since they
have a common nonempty edge set and adjacency between two
members would make the edge from one to a common link point
appear in the other's link but not its own. All have the same
component $D$. At every member delete the contacts to one
fixed shore of $D$. Contacts to the other shore become bare.
Every originally forbidden triangle lost at a member contains
a retained bare contact. No original bare edge was deleted.
Hence the cap is preserved.

At the lowest threshold the whole class loses the edges of
$D$ together. At higher thresholds its profiles are unchanged
since nontrivial bipartite components have the least edge type.
At an exterior vertex erase all link edges incident to class
members whose triangles were broken. This prescription depends
only on its profile at the threshold in question. Indeed whenever
the profile has an edge at a class member, it sees the entire
neighbourhood there. If that neighbourhood meets $D$ then the
exterior vertex belongs to $D$ and all link edges there at the
member disappear. Otherwise none disappear. Filter the result
by threshold. Deletion cannot raise type. An exterior vertex
tied at a higher threshold with a class member has no profile
edge at any class member, so ties across the boundary persist.
Thus the threshold scores cannot worsen, and marked edge count
strictly drops. This contradiction proves the assertion.

## 5. Consequence for the tree test and scope

In this one graph, if two nonadjacent labels have independent
neighbourhood union, both must be unmarked. More generally, if
their common part is separated and the private sides are
anticomplete, their full link edge sets agree and all marks
at either label come from shared components. This leaves
[TreeExtensions](TreeExtensions.md) available for general
joint rows, while sharply restricting which pairs can be
joined by separation alone.

The open case includes dense private interactions and shared
components. No order threshold or universal comparison follows.
[Checks](all_link_types.py) test the transport at several
levels, common components, equal old profiles and actual caps.
