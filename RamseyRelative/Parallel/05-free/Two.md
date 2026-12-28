# Two anchor contacts are sometimes necessary and sufficient

**Theorem.** For arbitrarily large $C$ there are signed K₄-free hosts of
safe cap exactly $C$ in the alternating-root setting with the following
properties on **each shore of each sign**. Write $b=C-1$, $m=b-2$,
$B=A\cup A'$ for the union of the two old rows and $J$ for the
induced signed exterior on $P$.

1. A bipartite set in $P-B$ hits every independent $b$-set of $J$.
2. Even allowing **one label of $B$** in such a bipartite hitting set,
   it must have size at least $2m$. In particular no independent
   outside transversal exists.
3. On the nine edges of [the direct graph](README.md), no repair has
   $|B-(X\cup X')|\le1$. This permits arbitrary additions and transfers
   between the two rows, without requiring either old hitting property.
4. Deleting one incidence from **each** old row suffices. All other
   rows can be chosen freely and $J$ stays induced.

The implication from 2 to 3 is the neighbourhood bound in the
[README](README.md). The example separates one deletion from the free
problem. It is a positive instance of the latter.

## 1. Construction and parameters

We modify [the component construction](../../Components/Obstruction.md).
There a single released filler can meet an entire family of path
witnesses. Here some whole group of paths will still be forced after
any one release. Six-cycles provide large parts of the two forcing
classes. Their maximum independent sets have two choices, and two
antipodal points meet both choices.

For sufficiently large $h$ divisible by 12 put
$$
 n=h^{20},\quad t=h^{18},\quad r=h^3,\quad k=r+33.
$$
Make three groups of $6r$ disjoint six-vertex paths each. Replace
each path vertex by an independent bag of $k$ points, joining
consecutive bags completely. Let $Q$ be this graph. In each group
index the paths by $i=0,\ldots,6r-1$, of type $i\bmod 3$ and half
$\lfloor i/(3r)\rfloor$. Number the bags along a path from 0 to 5.
The two parities give equally large independent sets. A perfect
matching along consecutive pairs of bags gives
$$
 s=\alpha(Q)=|Q|/2=54rk,\qquad b=n+s,\qquad C=b+1 .
$$

Take the old root $v_0$, its only bare neighbour $p$, and two shores
of two link vertices each as in
[Example §1](../../Bipartite/Example.md#1-construction). The root
spokes to shore $d$ have sign $d$. The link edge of indices $i,j$
on opposite shores has sign $1\oplus i\oplus j$. There are no more
contacts at $p,v_0$. We take the entire host for the terminal set.

Besides $Q$, the exterior consists of the following classes.

* Two independent bulk classes $X_+,X_-$ of $n$ vertices each, with
  no edges to $Q$. In each class designate four distinct points, one
  joined to each link vertex.
* Two forcing classes, one for each shore, defined in §2.
* Target classes defined in §3.

Except for the specified boundary and the imported cores, all edges
are bare. We verify this below, including for the cross edges of §4.

## 2. One forcing class per shore

For the class of a shore denote that shore by $a_0,a_1$ and the
other by $c_0,c_1$. Its **baseline** is the sum of the individual
upper bounds on safe selections before using $Q$. We make it $b-1$.

### Three blocks, one per path group

In each block take one copy of the 40-point core of
[Example §§1–2](../../Bipartite/Example.md), with exactly its old
contacts to the four link vertices. We use the following facts there.

* There are 24 guards and eight matched pairs of core labels. The
  matching is bare. A safe selection has size at most 32. At 32 it
  prevents both $c_j$ by triangles, at 31 at least one of them.
* On each sign there is an independent 32-set wholly in the two
  $a$-rows, consisting of the guards and the eight labels of that sign.
  Each core vertex touches exactly one $a_i$ in the host.

For each old core vertex $q$ touching $a_i$, take a complete bipartite
$K_{4,3}$ with $q$ and three fresh points on the side of size four,
and three fresh points on the other side. Call the three fresh points
on the first side leaves 0,1,2 and the second side centres. Attach
the leaves by bare edges to $a_i$, the centres to $a_{1-i}$. Each
unit contributes at most three plus the indicator that $q$ was
selected. The expanded core has baseline $120+32=152$. Equality
on either sign is attained using all fresh leaves and the indicated
32-set.

In the block also take $r$ separate $K_{3,2}$ units with the same
bare attachments of three leaves to $a_i$ and two centres to
$a_{1-i}$, half for each $i$. Call these the extra units. Their
baseline is $3r$.

### Contacts of one bag

Each bag uses the block of its group only. On a path of type $d$ use
leaf $d+1$ in even bags and $d+2$ in odd bags, modulo three, in every
unit. Thus leaf $d$ is unused throughout that path. In both forcing
classes use the same division of the $k$ positions in a bag.

* Give the first $r$ positions one distinct extra unit each, and the
  next 24 positions one guard unit each. Join the position to the
  indicated leaf.
* Number the last nine positions from 0 to 8. Order the eight bare
  matching slots arbitrarily from 1 to 8 and distinguish their two
  ends. For slot $l$ join all positions $0,\ldots,l-1$ of the nine
  to the indicated leaf of the first end's unit, and position $l$
  to the indicated leaf of the other unit.

**Loss for a partial bag.** An extra unit with a leaf blocked costs
one. In the expanded core a unit with a leaf blocked contributes
at most three. Thus the contributions above three come only from
an untouched subset of the selected old vertices. A touched guard
costs one, and a slot with both units touched costs one by the
bare matching. If $j>0$ of the last nine positions are selected,
every selected position after the first in increasing order gives
one such slot. Thus $l>0$ points of a single bag cost at least $l-1$.
The whole bag costs exactly $k-1$, attained by taking just all centres
in its block. This choice avoids every old core vertex and every
leaf of that block at once.

### Keeping two bags from contributing together

For every pair of distinct nonconsecutive bags (including bags on
different paths), create $3k$ disjoint adjacent pairs. The first
endpoint sees the entire first bag and $a_0$, the second sees the
entire second bag and $a_1$. Each pair contributes one to the
baseline. There are $O(r^2 k)=o(n)$ pairs. With $l\ge2$ occupied
bags all pairs on the $\binom l2$ choices are empty, so even
ignoring unit losses the total of this class and $Q$ is at most
$$
 b-1+kl-3k\binom l2\le b-1-k .
$$

### Completing the baseline

Fill the remaining budget to $b-1$ by disjoint six-cycles (three
each) and at most two extra adjacent pairs (one each). Attach the
two parity classes of each cycle, or the two ends of a pair, to
$a_0,a_1$ respectively. There are $(1+o(1))n/3$ cycles.

For each single bag we now have a signed independent set of size
$b$ consisting of the whole bag and points of the two $a$-rows.
Take all centres in the active block. In each inactive block use
all fresh leaves and the 32-set on the chosen sign. Choose any
available end of each pair and either parity of each cycle.

**Robustness.** Given any one label to avoid in the forcing class,
some group still admits such witnesses for every bag of every
path in it. For an old core vertex or leaf take its own group.
For a centre take any other group. For a bag-pair endpoint use
a group meeting neither bag. For a cycle or extra pair simply
choose the other parity or endpoint. A release elsewhere has
no effect on these witnesses.

## 3. Forcing individual labels

Partition the nondesignated bulk points within each bulk class into
targets of size at most $t$, using $O(h^2)$ targets. Partition $Q$
by path half, bag parity and one of twelve equal consecutive
intervals of path indices within the half. Pool the three groups.
These 48 targets are independent of size $O(rk)<t$. Each interval
contains the same number of indices of each type.

For each such target $D$ of size $l$, add a class with $b-l$ independent
fillers and a balanced binary tree on the $l$ labels, as in
[Obstruction §2](../../Components/Obstruction.md). At each internal
node create just an adjacent pair. One end sees all leaves below its
left child, the other all below its right child. There are $l-1$ pairs.
Selecting $j>0$ target points empties at least $j-1$ pairs, one per
branching node of their spanning subtree. Thus this class together
with $D$ contributes at most $b$, at most $b-1$ if $j=0$, less any
missing fillers. Each single target point makes a top with all
fillers and one available end per pair.

In each bulk class match the two designated points of one shore
bijectively with those of the other. For each of the four pairs $D$
add a class of $b-2$ independent fillers, without a tree. Here equality
requires the whole pair and all fillers. In **every** target class
attach four different fillers to the four different link vertices.

### Path contacts in a target class

Every member, including tree endpoints, sees two entire bags on
one path in **each** group. Use the same path index and the same
pair of bag numbers in the three groups. Use indices in the other
half if $D\subseteq Q$, all indices for a bulk target. Cycle through
all choices of index and pair
$$
                         03,\quad25,\quad41,
$$
varying index fastest, with fillers first and mates consecutive
so that mates have different indices. These are nonconsecutive
bags of opposite parity. For a $Q$ target each filler also sees
one whole bag outside $D$ in the target half. Use the
same path type as its first contacts, cycling separately within each
type through all such bags in all groups. Only fillers receive this
extra contact.

Consequently every point of $Q-D$ sees $\Omega(n/r)$ fillers in the
class. Each filler has at most $7k$ neighbours in $Q$, so any $j$
selected points of $Q-D$ cost at least $10j$ distinct fillers for
large $h$. The contacts preserve the target witnesses. In particular
a tree endpoint on a $Q$ target sees target leaves in one half and
blocking bags only in the other half.

### Exceptional contacts into a forcing class

For each forcing class, call any point of another class touching
one of its $a_i$ exceptional for that class. It touches only one of
them. These are designated bulk points, link-attached target fillers
and a bounded number of old core vertices of the other forcing
class. There are $O(h^2)$ in total.

For each such point touching $a_i$, in **each** of the three blocks
reserve ten distinct extra units with leaves attached to $a_{1-i}$,
never reusing a unit. Join the point to one leaf in each reserved
unit. For a target filler choose the unused leaf of its path type,
and otherwise choose leaf 0. This is possible since $r/2$ dominates
the number required. With at most one bag occupied, the two inactive
blocks alone now lose at least 20 per selected exceptional point.

### Marking check before separation

No added structure so far creates a triangle beyond the original
boundary and core triangles. In a unit the two sides see different
anchors. Only fresh leaves see bags, and adjacent bags use different
leaves. Each bag point sees independent sets in the forcing classes.
Pair mates have disjoint external contacts, including at tree nodes.
All contacts of one target member to $Q$ are independent. Tree leaves at bulk targets have no bag contacts.
The two ends of an exceptional contact have no common link vertex or bag
point, by the unused leaf rule and since old core vertices have no
bag contacts. Each reserved unit serves a single exceptional point.
No other edges between these classes have yet been used. Thus the
imported signing still splits every triangle and the graph is
K₄-free.

## 4. Adding bare cross edges

We use [Separation](../../Components/Separation.md) with two small
changes to constants and a quotient. Here are the details, since
expansion to individual cycle vertices would not suffice.

Collapse each antipodal pair of a six-cycle to a single vertex called
a token. Keep all other vertices as singleton tokens. In the simple
quotient use adjacency if any two representatives are adjacent.
A cycle gives three tokens spanning a triangle, all seeing both
anchors. The separation lemma allows prescribed triangles. Its
$P_*$ consists of the class tokens, excluding $Q$ and the old
boundary. Allow only pairs across classes which are nonedges
without any common neighbour anywhere in the quotient. Also forbid
every additional edge between a target class and its target.

Use these expansion lists, with the notation of that lemma.

| Class | $D_i$ inside the class | $E_i$ among other tokens of $P_*$ |
|---|---|---|
| Bulk | Whole class | All |
| Forcing | Cycle tokens only | All except exceptional points for it |
| Target | Fillers | All except its own target |

Require $n/4$ eligible partners into $D_i$ per point of $E_i$,
and expansion to $24j$ distinct tokens for sets of $j\le3\eta n$
points of $E_i$, with $\eta=1/1000$. These constants work in
[Separation §§2–3](../../Components/Separation.md). After excluding
$24j$ points, $j(n/4-24j)\ge jn/8$ eligible pairs remain, giving
mean at least $jh/8$ under sampling with probability $h^{-19}$.
The lower tail below $jh/16$ is at most $\exp(-jh/64)$, still
summable over $\exp(O(j\log h))$ choices at each $j$. The same
$o(h)$ deleted edges per vertex per list leave a positive number
of edges beyond every excluded set. The large-set argument and
the $O(h^3)$ degree bound are unchanged.

We verify the hypotheses on the quotient.

* There are $O(h^2)$ classes, each of size $O(n)$, and all $D_i$
  have size $n+o(n)$. The induced graph on $P_*$ has
  $O(h^{22}\log h)$ edges and maximum degree $O(t)$. Only tree
  endpoints can have degree greater than $O(\log h)$, through
  their bulk leaves. A leaf sees $O(\log h)$ ancestors in one tree,
  and an endpoint sees low-degree leaves and its mate. Thus each
  token reaches $O(t\log h)=o(n)$ tokens in one or two steps
  within $P_*$.
* For common neighbours in $Q$, a whole bag has contacts to
  $O(h^2 n/r+rk+ r+1)=o(n)$ class tokens in total. The terms come
  from the cyclic assignments, bag-pair endpoints, block leaves
  and possible tree ancestors. For tree ancestors one can use
  $O(k\log h)$, absorbed by $O(rk)$. Each token touches only
  boundedly many bags, except the fresh leaves of the blocks and
  the tree endpoints targeting $Q$. These exceptional lists for
  the estimate contain $O(r+rk)=o(n)$ tokens in all.
* For two sets of $\lceil\eta n\rceil$ tokens on disjoint classes,
  these exceptions cost $o(n^2)$ pairs. A common link neighbour
  also costs $o(n^2)$ pairs since the two large classes of
  link contacts belong to opposite shores and all remaining
  incidences number $O(h^2)$. Target exclusions cost $O(nt)$
  pairs by counting from the targeting tokens. This gives the
  required half of all pairs eligible.
* Into bulk classes and cycle tokens there is no loss through
  common neighbours in $Q$. Individual target exclusions into
  a bulk class cost at most $t$, common link neighbours cost
  at most four more bulk points, and the exception list for a
  forcing class removes all conflicts at the link. Into target
  fillers, at most four are lost at the link. A fresh leaf in
  a block retains the $n/3+o(n)$ fillers of its unused type, even
  counting the extra bags. A tree endpoint targeting $Q$ sees many
  leaves only within one interval of one half. At most $1/12+o(1)$
  of the blocking indices lie in that interval. At most
  $1/6+o(1)$ of the extra bags do, since at least half the bags
  of each type remain available in the relevant half. Its own
  three blocking pairs cost only $o(n)$ further fillers. For any
  other token the bounded-bag estimate applies. In all cases this
  leaves at least $n/4$ eligible partners, after the $o(n)$ costs
  already counted. Here a token of the actual target has already
  been excluded from $E_i$.

Apply the lemma, lifting every added edge to all edges between
its two sets of representatives. A triangle using an added edge
would project to such a triangle in the quotient, since the
representatives of each token are independent. All added edges
are therefore bare. The marking, signing and K₄-free condition
persist. None of the displayed witnesses uses an added edge.
This argument is an existence proof over finite graphs.

## 5. Safety and the three exterior ranks

Let $I$ be the exterior part of any safe set. Then $I$ avoids
the added edges, and the tokens it occupies avoid every added
quotient edge because the lift used all representatives. We can
assume $|I|\ge b-4$, since at most five boundary vertices can be
used by bareness of $v_0p$. The number of occupied class tokens is
at least $(|I|-2s)/2>4\lceil\eta n\rceil$. By the large-set
property of Separation all but fewer than $\lceil\eta n\rceil$
of them lie in one dominant class. Any $j$ selected external
vertices on an expansion list occupy at least $j/2$ tokens.
They therefore exclude at least $12j$ tokens on its inside list.

**Bulk class.** With $j$ selected points outside the class and
$Q$, the upper bound is $n-12j+s+j=b-11j$. So $j=0$. Each
selected link vertex costs a different designated point, and at
most one of $v_0,p$ can be used.

**Target class with target $D$.** Let $j$ count selected points
outside the class, $Q$ and $D$, and let $l=|I\cap(Q-D)|$.
The expansion loss and the path loss can overlap. Section 3 gives
$$
 |I|\le b+j+l-\max(12j,10l)\le b-8\max(j,l).
$$
Thus $j=l=0$. Each link vertex costs a different filler.

**Forcing class.** Write $j$ for the number of nonexceptional
selected external class points and $e$ for the exceptional ones.
Excluding $12j$ cycle tokens costs at least $6j$ in the sum of
the cycle bounds. Indeed excluding one, two or three antipodal
pairs costs respectively one, one or three from the maximum of
three. This loss is separate from the bag-pair losses. For two
or more occupied bags §2 gives
$$
 |I|\le b-1-k-5j+e < b-4
$$
since $e=O(h^2)$ and $k\ge h^3$. For at most one occupied bag
the inactive blocks cost at least $20e$ in distinct extra units,
separate from the active losses. Thus
$|I|\le b-5j-19e$, so $j=e=0$.

For the total cap, each selected $a_i$ costs a different inactive
extra unit with leaves attached to it. The two centres give at
most two instead of three. In an inactive expanded core the
number of selected $c_j$ is at most the loss from 152. This
follows from the bound of three per unit plus the old selection
and the two core prohibitions in §2. These charges are disjoint.
This finishes the proof of $|I|\le b$ and global safe cap $b+1$.

Every independent set on either sign is safe in the original
host. The displayed top witnesses can each take $v_0$, so the
safe cap and both exterior independence numbers are exact.
For later use, every signed independent set of size $b-d$ for
$d=0,1,2$ has the following properties.

* In a bulk or target class it misses at most $d$ bulk points
  or fillers respectively of its dominant class.
* In a forcing class its cycle losses sum to at most $d$. Its
  total losses in the inactive blocks are also at most $d$.
  With no occupied bag the baseline is only $b-1$.

## 6. Why one release always fails

Fix either sign and either old anchor shore. Write
$$
                    L_*=(Q\cup X_+\cup X_-)-B .
$$
It is bipartite, of size $2s+2n-4=2m$. By §5 a bulk top takes
its whole bulk class, a forcing top uses a bag, and a target
top takes at least one ordinary target or both points of a
designated pair. Each designated pair has exactly one point
outside $B$. This proves the first assertion.

Let $L$ be any bipartite top transversal with $|L\cap B|\le1$.
Use the forcing class of the chosen shore. By robustness in §2
there is a group in which every bag has a top with all other
points in $B-L$. Thus $L$ contains a representative of every
bag of every path of this group. In any proper two-colouring
the representatives along one path have alternating colours.
Every target-class vertex sees two such representatives of
opposite colours by §3. Consequently **no target-class vertex**
is in $L$.

Now apply the individual top witnesses of §3. Every point of $Q$
and every nondesignated bulk point must be in $L$. Each of the
four disjoint designated pairs must contribute at least one,
even if the released point lies in one of these pairs. Therefore
$$
                    |L|\ge 2s+2(n-4)+4=2m .
$$
This is a cardinality argument. It need not force the very same
representative in a designated pair after a release.

## 7. A repair with exactly two deletions

Choose an independent row $R$ by taking one antipodal pair of
one cycle per forcing class, one nondesignated point per bulk
class and one filler without link contacts per target class.
Independently choose a row $S$ disjoint from $R$ by taking three
antipodal pairs on **different** further cycles per forcing class,
three further nondesignated points per bulk class and three further
fillers without link contacts per target class. Within each row
choose greedily. There are $\Theta(n)$ choices per step. There
are no prescribed edges among the allowed choices on distinct
units or classes. Previously chosen vertices forbid $O(h^5)=o(n)$
choices through added edges, since there are $O(h^2)$ selections
and the lift at most doubles the added degree. Only disjointness
between the rows is needed.

By §5, $R$ hits every top and $S$ hits every top, near and lower
trace. Indeed missing an antipodal pair loses at least one
on its cycle. In the forcing class of the chosen shore the
two points of $R$ lie one on each old anchor. They are its only
points in $B$. Delete these two incidences to obtain $X,X'$.
These rows still hit tops individually and near sets jointly.
A changed test can only concern a trace in this forcing class.
Even a near set has at most one unit of inactive loss, so many
inactive extra units with leaves at each anchor are full.

Use $Y=V=R$, $U=W=S$, $T=\varnothing$. The row disjointness
conditions hold. Any independent site set using $u$ or $w$ is
covered through size four by $S$. Among the remaining sites
the only independent triple is $xzt$, covered by the joint
near test. The pairs use an anchor or $R$. This proves the
cap for the direct graph with the same induced $J$.

In fact completely new rows $X=X'=U=W=S$ also work with
$Y=V=R$, $T=\varnothing$. This last choice does not use either
anchor test.
