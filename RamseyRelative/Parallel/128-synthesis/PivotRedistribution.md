# Freeing a repair contact by redistributing bare neighbours

An excess in [ShoreRectangle](ShoreRectangle.md) may have **no**
legal bare contact between its returning points and its exterior.
We can still free such a contact by moving arbitrarily many old
edges. Two pivots suffice for a test in which only size-$c$
exterior selections constrain the moves, even with other marked
contacts at the pivots. The old excesses determine where to put
the freed contact.

## 1. An exact repair test

Let $O$ be four-clique-free, with target safe cap $c$. Safety
excludes triangles and edges with no common neighbour. In the
application $O$ is the graph after the rectangle removal and
apex insertion, of order $M(c)+1$. Assume two nonadjacent
vertices $u,v$ belong to every safe $(c+1)$-set. For a nonempty
excess family this implies cap exactly $c+1$ by taking subsets.
Write $B=O-\{u,v\}$. The rank on $B$ with witnesses frozen in
$O$ is at most $c$.

Choose any set $D$ of exterior points each adjacent to exactly
one pivot by a bare edge. Remove these edges, keeping all other
edges. Write $F_u,F_v$ for the two remaining neighbourhoods.
Reassign each point of $D$ to exactly one pivot and also join
$u$ to all of an independent set
$$
 Z\subseteq V(B)-(F_u\cup F_v\cup D).
$$
Require $Z$ anticomplete to $F_u$. In the rectangle application
one can use a single returning shore point as $Z$ and two
exterior points as pivots.

There are three tests.

1. Colour $D$ properly by $u,v$. Forbid colour $i$ at any
   point adjacent to $F_i$, and forbid $u$ at points adjacent
   to $Z$. These conditions are exact for all installed edges
   to be bare. The old assignment before adding $Z$ shows
   $O[D]$ is bipartite.
2. Every old safe $(c+1)$-set must meet $Z$.
3. For each ambient safe $c$-set $T$ in $B$, check each pivot
   $i$ separately. It is already blocked if $T$ contains an
   old bare neighbour in $F_i$ or a pair forming a triangle
   with $i$. Also count $u$ blocked if $T$ meets $Z$.
   For every remaining unblocked $i$, require $T\cap D$ to
   contain a point coloured $i$.

These conditions are necessary and sufficient for the stated
bare installation to attain cap at most $c$. Only bare edges
change, so all exterior tests keep exactly their original
witnesses. On a size-$c$ exterior both pivots must be blocked,
giving test 3. On a size-$(c-1)$ exterior an excess needs
both. A point of $D$ always blocks at least one of them,
independently of the colouring. With no such point, both
can be used precisely when both were usable before and $Z$
is missed. This is test 2. Smaller exteriors always fit.
In particular it is unnecessary to preserve the number of
blocked pivots on all near-maxima.

The same proof works without common membership in every excess
if one assumes ambient rank at most $c$ in $B$ and applies
test 2 only to old safe $(c+1)$-sets containing **both** pivots.

## 2. Moving triangles without losing exterior support

There is a larger version with the same two levels of tests.
Put $C_0=N(u)\cap N(v)$ and now take $D$ to be **all** exclusive
neighbours, including marked ones. Keep common contacts. Give
each exclusive point a flip bit, swapping its owner when the bit
is one. Tie the bits of the ends of every edge of $B[D]$.
For each isolate $a$ in $B[C_0]$, also tie all the bits on
$N(a)\cap D$ together. Each resulting class can flip as a whole.
Use $Z$ outside both old neighbourhoods, independent and
anticomplete to $C_0$, forcing all its neighbours in $D$ to
end at $v$.

The following blocker lists give the exact tests within these
ties. An item fires on $T$ when all its exterior points lie in $T$.

* For each exclusive point isolated in $B[C_0\cup D]$, its
  singleton follows its owner. More generally use a singleton
  whenever its original pivot contact was bare, even if the
  point has neighbours of the other owner in $D$.
* An edge within $D$ of equal original owners follows their
  owner. An edge from $D$ to $C_0$ follows its exclusive end.
  Edges inside $C_0$ always block both.
* A common point isolated in $B[C_0]$ with no exclusive
  neighbours blocks both as a singleton. With exclusive
  neighbours all originally of one owner, it blocks the
  **opposite** pivot as a singleton and swaps this role with
  their class. With neighbours of both owners it has no
  singleton test.

Indeed an exterior edge has a pivot tip after reassignment
exactly when it had one before. Each triangle in a new link
would give an old link triangle, since all exclusive points
in that triangle flip together and the other points are common.
The $Z$ contacts are bare. An exclusive contact keeps its
bare status at its new owner because all adjacent exclusive
points preserve relative ownership. At an isolated common
point the second tie rule preserves the owner pattern up to
a swap, which proves the last list item. Thus exterior safety
is unchanged, although the identities of triangle tips may
change. The union of both pivots' blocking tests is invariant
before adding $Z$.

Use test 2 of Section 1 unchanged. On each size-$c$ exterior
require both colours among firing items, including $u$ when
$Z$ is met. This is necessary and sufficient by the same
two-level proof. Freezing the other classes recovers the bare
moves, as a bare exclusive point cannot see a common point.
The common-point ties matter. Splitting a monochromatic set
of neighbours can remove the last singleton test on that
common point, allowing a new excess at size $c-1$.

## 3. What a tight remainder must supply

After test 1, each connected component has either no orientation,
a forced orientation or two choices. Assume feasibility and
test 2. In test 3 discard requirements already guaranteed by a
forced point or by seeing both shores of one free component.
For a remaining requirement record the orientations that miss
its requested colour on the touched free components. This gives
a partial binary assignment, possibly empty. Keep distinct
records, removing any that extend another. Write $b(P)$ for
the number of specified components in record $P$.

The same records work in Section 2 with classes replacing
components and firing items replacing points. If two firing
items of a class force both colours together, discard the
guaranteed requirement.

At order $M(c)+1$ with comparison at $c$, these records cover
the binary cube, and therefore
$$
                      \sum_P 2^{-b(P)}\ge1.
$$
Indeed an uncovered orientation gives the repair. The inequality
is the union bound for uniform independent component flips.
In particular if every remaining request touches at least $s$
free components, there must be at least $2^s$ distinct records
from actual ambient maxima. There are at most two per maximum.
No independence of the maxima is needed.

There is a separate order screen for the case of two common
pivots. Let $K$ consist of their common **bare** neighbours
(bare to both), and put $\Delta=M(c)-M(c-1)$. For every
$Y\subseteq B-K$ with $|K|+|Y|\le\Delta-2$, there is a size-$c$
ambient safe $T\subseteq B-(K\cup Y)$ blocking both original
pivots. Indeed the induced graph has at least $M(c-1)+1$
points, so comparison at $c-1$ gives such a size, and intrinsic
safety implies ambient safety. Either pivot alone would give
an excess missing the other. In the unmarked case with all
exclusive neighbours movable, $T$ must see both old colours.
This does not guarantee that the requirements resist reassignment.

## 4. No direct contact at any width

Modify the switch family of [ShoreRectangle §3](ShoreRectangle.md)
with $p\ge5$ and $m=2p-1$. On **each** private block complement
the first $f=\lfloor(p-1)/2\rfloor$ bit positions of every word.
Leave the switch ends, the common bit and the path $u,w,v$
unchanged. Each shore still has the same disagreements on
every subset. The rank proof therefore applies unchanged.
With $c=2p+1$ the only positive transversal is the whole shore
union $H$, and the only excess after adding the apex and
removing the join is $H\cup\{u,v\}$.

Every word has at least $f-1$ zeros and at least $f-1$ ones
on its private block. Every pair from $H$ to $\{u,v\}$ thus
has at least $f-1$ common neighbours. No additions between $H$
and the exterior that stay bare can repair this excess on
their own. In fact to turn even one such pair into a bare
edge requires breaking at least $f-1$ old edges on its
edge-disjoint two-step paths. This lower bound concerns
repairs using such a contact.

Take $D$ to be all switch ends, and $Z=\{x\}$ where $x$ is
the word on the first shore obtained from the zero word.
Orient each switch so that the end seen by $x$, if any,
goes to $v$, the other to $u$. This may be done by flipping
just the $f$ complemented first-shore switches. The only fixed
neighbour of each pivot is $w$. Tests 1 and 2 hold. Test 3
is automatic since every size-$c$ exterior contains $w$.
Indeed without the path, using the apex gives at most $1+m$.
With $k>0$ shore vertices at least $k-1$ switches are lost,
again giving at most $m+1=c-1$. The new cap is exactly $c$,
attained by the apex, $w$ and one end per switch.

This separates arbitrary bare additions of the indicated kind
from redistribution even when the number of necessary changes
diverges. The control fails the order screen of Section 2 with
$K=\{w\}$, and already has order below Ramsey order before
the opening. The unresolved case is when actual maxima impose
incompatible orientations, or when no common pivots and
affordable hitting row can be found.
[Checks](pivot_redistribution.py) include an independent direct
comparison of the three tests with recomputed output ranks.
