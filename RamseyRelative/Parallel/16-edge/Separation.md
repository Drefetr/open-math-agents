# A genuine family in which the row at t is necessary

**Theorem.** For arbitrarily large integers $C$ there is a finite
K₄-free host of exact safe cap $C$ with the prescribed alternating
root and one good signing such that, on both shores of both signs,

* there is an outside bipartite top transversal and no outside
  independent top transversal,
* deleting $xv$ with both anchors unchanged admits a repair in **both**
  orders, even with $Y=\varnothing$,
* every such repair has $T\ne\varnothing$, even with arbitrary $Y$.

Take the terminal set to be the whole host. The theorem concerns this
signing. It asserts nothing about all good signings or all live routes.
It is a paper existence proof. The checks in [plant.py](plant.py)
are independent controls on ingredients.

## 1. What to force

Write $b=C-1$. On a specified sign an anchor vertex $i$ will have
signed exterior row $L$. Its mate on the same shore has row $A$.
Put $A'=L$ at $z$, so $A$ goes at $x$. We construct a matching of
pairs outside both rows, all edges present on this sign, such that
**every** choice of one point from each pair together with $L$ is an
independent $(b-1)$-set. The matching depends on $i$ and the sign.

Any independent $V$ disjoint from $A'$ misses one of these near sets.
Indeed, choose in each pair an endpoint outside $V$. The independent
site triple $xvt$ then fails if $T$ is empty. The edge $zv$ is
essential to this argument. No choice at $y,u,w$ changes it.
More precisely, to hit this entire subfamily either $T$ must meet
$L$, or $V$ and $T$ must take opposite ends of at least one pair.
Indeed otherwise all pairs still have an available endpoint.

There are two issues in realizing these lists. A link can have marked
contacts present only on the other sign. They must be charged in the
ambient safe-set count, even if the link itself is absent. Also the
large sets witnessing the near tests must coexist with different large
sets witnessing the top tests. Sections 3 and 4 address these issues.

## 2. Boundary, top witnesses and near witnesses

Let $h$ be a sufficiently large integer. Set
$$
 n=h^{20},\quad b=2n+33,\quad C=b+1,\quad
 f=\lfloor n/4\rfloor,\qquad d=9\lfloor n/9000\rfloor .
$$
Use the six boundary vertices and the two separate 40-point cores of
[Example §§1–2](../../Bipartite/Example.md), with no neutral vertices,
bags or other modules. The root has a bare edge to $p$, its spokes
have the constant colour of their respective shores, and the link
edge between indices $j,k$ has colour $1\oplus j\oplus k$.
We use the following properties of the cited cores.

* Every core point sees exactly one link of its own shore and at
  most one of the other shore. At each link $i$ the two cores together
  give 12 bare contacts and six marked contacts of each sign, four
  from its own core and two from the other.
* A safe set uses at most 32 points of a core. At 32 both links of
  the opposite shore are prohibited by triangles, and at 31 at least
  one is prohibited. On sign $s$, the 24 guards and eight $h_{sjk}$
  of that core give an independent 32-set entirely in the signed
  rows of its own shore.

Make one bare edge $q_0q_1$ with no boundary contacts. For each of the
four links $i$ make disjoint independent sets $F_i$ of size $n$ and
$S_i$ of size $f$, attached by bare edges to $i$. Attach $p$ by a
bare edge to one distinguished point of each $S_i$. For each $i$ make
a separate bare pair $B_i$ whose endpoints are attached by bare edges
one each to the two links on the shore opposite $i$.

For each $i$ and sign $s$ add a set $D_i^s$ of $d$ new points with
spokes to $i$ of colour $s$. These points have no other boundary
contacts. Write $M_i^s$ for $D_i^s$ together with the six original
marked contacts of this colour at $i$. The signed row is
$$
 L_i^s=F_i\cup S_i\cup
 \{\text{12 bare core contacts and two bare contacts from other }B_j\}
 \cup M_i^s,\qquad |L_i^s|=n+f+d+20 .
$$
For the same $i$ the union of the two rows is exactly the ambient
exterior neighbourhood of $i$. No exterior point sees two links of one shore.

Make a set $H_i^s$ of
$$
 r=b-2-|L_i^s|=n-f-d+11
$$
disjoint pairs of new points (we also write $H_i^s$ for their union).
They have no boundary contacts. The family in §1 uses the $r$ pairs
and $B_i$. Its size is $|L_i^s|+r+1=b-1$. On each shore $i,j$ the
top witnesses will consist of $F_i,F_j$, the indicated 32-set of
that shore's core, and one $q$ point.

## 3. Paying for the other colour

In this section fix $i,s$. Call the points $a\in M_i^{1-s}$ the
opposite contacts. Assign four distinct helpers in $D_i^s$ to each
$a$ as follows.

* Group the new points in blocks of nine with corresponding indices
  in the two colours. A new point of index $j$ uses indices
  $j+1,\ldots,j+4$ modulo nine of the other colour in its block.
* Give the six opposite core contacts separate blocks, using indices
  $0,1,2,3$ in each. The two signs can use the same block numbers.

Join $a$ to its four helpers in colour $s$. No edge is requested in
both directions. Every helper is used by at most five opposite
contacts for this $i,s$.

Split the ordered helpers into two consecutive pairs. For each helper
pair $y_0,y_1$ use a fresh pair $z_0,z_1$ of $H_i^s$ with edge of
colour $s$. Join $z_j$ to $a$ and to $y_j$ in colour $1-s$.
Give this pair two private guards in $S_i$, each joined to both
$z$ points in colour $1-s$. Use fresh guards throughout both signs,
away from the distinguished point. This consumes $8(d+6)$ guards
in $S_i$.

For every unordered pair of different opposite contacts sharing
at least one helper, put in a further fresh pair of $H_i^s$ with a
bare edge and attach its ends one to each contact by bare edges.
Use no other contacts for this pair. These penalties use at most
$10d$ pairs, counting pairs of users per helper. The total required
is at most $2(d+6)+10d<r$. All remaining pairs are plain bare edges.

**Marking check.** Among contacts at $i$, the new helper edges form
a bipartite graph across the two colours. At a new point its old
core neighbours number at most one, and all its other contact
neighbours are new points of the opposite colour at this same link.
There is no triangle on contact points using a helper edge. Indeed
two new neighbours there are on the same colour, and a new neighbour
cannot also see that old core neighbour by the direction of the
colour assignments. A new point works only at one link. Thus the
only additional triangles before inserting the $z$ pairs are those
on a helper edge and its link. Their two spokes differ. All new
spokes so far are marked.

At a $z$ pair the new triangles are exactly $a y_j z_j$,
$a z_0 z_1$ and the two guard triangles on $z_0z_1$.
Each splits. No fourth vertex sees a whole triangle, since neither
helper sees the other $z$, neither guard sees $a$ or a helper,
and the $z$ points miss the link. Each penalty pair has distinct
external neighbours on its two ends. Plain pairs are isolated. This also
checks bareness of the guard spokes and of the edges at $p$.
The old core checks in Example still apply.

In particular on sign $s$ the pairs of $H_i^s$ are edges with
no selected edge to $L_i^s$. Their penalty edges go only to opposite
contacts. The pair $B_i$ misses this row as well. The top and near
witnesses of §2 are independent on the specified sign.

**Loss accounting.** Count an ambient-safe exterior selection from
$L_i^s,H_i^s,B_i$ and the extra $M_i^{1-s}$. Budget one per pair
and one per label of $L_i^s$. For a guarded pair count its two
private guards with it, making a budget of three. If both $z$ points
are used neither guard can be used, so this group loses at least
one. Equality requires both guards and one $z$. If $a$ is chosen,
equality then requires at least one of its two helpers missing
because of $a y_j z_j$.

Charge each selected opposite contact with a deficient guarded group
to one such group of its own. Among the remaining selected opposite
contacts discard one end of each remaining helper-sharing conflict
until none remain. Charge each discarded point to the corresponding
penalty pair, which loses both endpoints and has not been used before.
The survivors have disjoint sets of helpers. Each costs two different
missing helpers by its two full groups. Consequently if $g$ members
of $D_i^s$ are absent, all extra contacts are paid for with at
least $g/2$ units of loss still available. Losses at unguarded
$S_i$ points, at $F_i$, and at $B_i$ have not been spent. All these
charges apply even to a safe set using both spoke colours.

## 4. Making other large selections expensive

We specify the sparse bare edges used to separate the witnesses.
The following supports must each receive no internal edge from this
step.

* For either shore take the two $F$ sets of the shore, its entire
  40-point core, and both $q$ points.
* For each $i,s$ take $L_i^s\cup H_i^s\cup B_i$.

Only sample on the exterior, and only nonedges having no common
prescribed neighbour anywhere, including at the boundary. Exclude
all pairs together in any protected support above. The prescribed
graph on the exterior has bounded degree independent of $h$.

Use $e=\lceil10^{-7}n\rceil$. Require the following tests.

1. Among the 16 large classes $F_i,S_i,H_i^0,H_i^1$ (four per link),
   two distinct classes are compatible if they occur together in
   a protected support. Between any incompatible two, every pair
   of $e$-sets must have an added edge.
2. For a top support require expansion from all exterior labels outside
   the support into the union of its two $F$ sets, for source subsets
   of size at most $0.02n$.
3. For a link $i$ put
   $R_i=L_i^0\cup L_i^1\cup H_i^0\cup H_i^1\cup B_i$.
   Require expansion from the exterior outside $R_i$ into the
   unguarded, nondistinguished points of $S_i$, up to $0.02n$ sources.
4. Require expansion from $H_i^{1-s}$ into $D_i^s$ up to $e$ sources
   for each $i,s$.

Expansion means at least ten different added neighbours per source
in aggregate. The maximum added degree can be taken $O(h^3)$.

Here are the eligibility checks. Two incompatible large classes
have no shared link contact, and all but $O(n)$ pairs pass the
common-neighbour and nonedge tests, since exterior degrees are
bounded and $p$ touches only four exterior points. In test 2 a
source lies in the near supports of at most one of the two links
of this shore. Indeed it either touches at most one, belongs to
a private $H$ set, or is in some $B_k$. In the last case it is in
the near supports at $k$ and at just one link of the opposite shore.
Thus at least $n-O(1)$ partners remain at the other link. In test 3
the source does not see $i$, and at least $f-8(d+6)-O(1)$ partners
remain. In test 4 the source has no boundary contacts and its
opposite-colour destination lies in no protected support with it,
so at least $d-O(1)$ partners remain.

For completeness apply the sampling proof of
[Separation §§2–3](../../Components/Separation.md) with these lists.
Select at probability $h^{-19}$. In test 1 the mean is
$\Omega(nh)$ against $\exp(O(n))$ choices. For $j$ sources of
each allowed size, even after excluding any $10j$ destination
points, at least $0.0005n$ partners per source remain. The mean
is at least $0.0005jh$ against $\exp(O(j\log h))$ choices. The
lower tails at half the means are summable. Maximum sampled degree
is $O(h)$ with high probability. Deleting edges in triangles costs
$o(h)$ per vertex with high probability by the cited star proof.
In this bounded-degree setting one can see that directly. Condition
on a star of size $O(h)$. The number of sampled edges within its
neighbours or from them to prescribed neighbours of the centre
has conditional mean $O(h^2 h^{-19})$, so is at most three at
every centre with high probability by the fourth factorial moment
bound $O(h^{-68})$ and a union bound. The probability
any star contains two disjoint prescribed edges among its neighbours
is $O(n^3h^{-76})=o(1)$. A single edge meeting all such edges bounds
their number by twice the prescribed exterior degree. These estimates
cover every possible triangle since one sampled edge alone is
excluded. The tests therefore survive deletion. Fix a successful
outcome.

## 5. The whole ambient cap

Let $I$ be the exterior part of any ambient-safe set. It contains
no added edge. Call a large class present if $I$ takes at least
$e$ of its vertices. The present classes are pairwise compatible.
Away from them there are at most $16e+8d+90<0.01n$ selected
points, counting the small classes and exceptional labels generously.

If $|I|>b-5$, the present classes must be one of the following
complete lists.

* Both $F$ sets of one shore.
* $F_i,S_i,H_i^s$ for one $i,s$.

Indeed all compatible lists are contained in one of those lists,
and a proper sublist contributes too little. For this last check
count $H_i^s$ by at most $r+2(d+6)$ points, since only guarded
pairs could give two. Thus omitting even the $S_i$ class from the
second list leaves at most $n+r+2(d+6)+0.01n<b-5$.
Omitting $F_i$ or $H_i^s$ gives a smaller bound.

In the first case let $j$ be the number outside the corresponding
top support. Its two $F$ sets lose at least $10j$ points. The core
gives at most 32 and the $q$ pair at most one. Hence
$|I|\le b-9j$ and $j=0$. Each chosen link of this shore costs a
distinct missing $F$ point. The opposite links are paid by the
core loss from 32. At most one of the root and $p$ can be used.
This proves the cap in this case.

In the second case let $j=|I-R_i|$ and $u=|I\cap H_i^{1-s}|$.
We have $j<0.02n$ and $u<e$. Test 3 loses at least $10j$
uncommitted $S_i$ points and test 4 gives $g\ge10u$ in §3.
Counting $j+u$ new points gives
$$
             |I|\le b-1-9j-4u.
$$
The range $|I|>b-5$ forces $j=u=0$. The unused losses in §3
pay for the boundary as follows. Link $i$ costs an $F_i$ point,
$p$ costs the distinguished $S_i$ point, and taking both opposite
links costs the $B_i$ unit. The remaining boundary allowance is two.
Without the root we can have the mate and one unpaid opposite link.
With the root, using the mate together with an opposite link makes
a triangle, so at most one additional link is unpaid.

At $|I|\le b-5$ even all six boundary labels fit. The independent
top witnesses on either sign take the root to attain $C$.
This proves the exact ambient safe cap. No independence comparison
between signs was used.

## 6. Outside tests and successful rows

Use a sign separately. Its independent traces are ambient-safe.
Every top has the first form of §5, takes one of $q_0,q_1$ and
contains both full $F$ sets of its shore. On the chosen shore
the two planted tops project outside the anchors to the separate
singletons $q_0,q_1$. Thus this bare edge is an outside bipartite
transversal, and an independent one is impossible. The example
does not need saturation. The near witnesses of §1 prove the
assertion about $T$ for each order of that shore.

Here is a row specification for **every** sign, shore and ordering.
For the order $x=a,z=i$ with rows $A,A'$, put $Y=\varnothing$.
Use the following pools, with all choices taken mutually distinct
and jointly independent in the exterior.

| Row | Points to select |
|---|---|
| $V$ | One from $F_a$ and one from either $F$ set of the opposite shore |
| $T$ | Two from every $F$ set |
| $U=W$ | Three from every $F$ set |

One may take the first available labels in any fixed order, choosing
the index-zero link on the opposite shore for $V$. The bounded
number of preceding choices excludes $O(h^3)=o(n)$ labels in
each pool. Only $F_i$ among these pools meets $A'$, and $V$
avoids it. These are independent rows, disjoint along the retained
edges. The first form in §5 at rank $b-\ell$ for $0\le\ell\le2$
misses at most $\ell$ points in its two $F$ sets. The second
form misses at most $\ell-1$ from $F_i$ of its dominant link,
by the unspent losses in §3. Thus $V$ hits all tops, $T$ hits
all nears, and $U=W$ hits all three ranks. The exact tests in
[README](README.md) now give the repair. In particular the lower
test is paid on the actual exterior, and the only old rows used
without rechecking their hits are the unchanged anchors.

## 7. All single deletions on the same family

In fact **one assignment works on the original nine edges and
survives each of the nine possible deletions**. Use the same $U,W,T$
of §6, now with $Y=\{q_0\},V=\{q_1\}$. These are outside the anchors,
and both $q$ points miss all $F$ sets by protection of the top
supports. The pair $yv$ passes via the compulsory $q$ point in each
top. All other old demands pass via a fixed anchor or $U,W,T$.
For each row in the deletion table of [README](README.md) the
extra pairs use an anchor or a row meeting all tops. Extra triples
use $U,W$ or $T$. Every extra four-set uses $U$ or $W$.
This proof allows either order of either shore on either sign.

Conversely $T$ must still be nonempty in **every** solution.
If both $xv,zv$ remain, then $vt$ would force $V$ alone to be
an independent top transversal outside both anchors. If one of
$xv,zv$ is removed, §1 applies with the retained neighbour of $v$
as the index $i$. This also proves necessity on the original
graph. The construction separates the row restrictions even when
the choice of deleted edge is free. It does not require an edge
deletion for unrestricted repair.
