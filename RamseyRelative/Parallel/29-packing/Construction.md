# A path and eight protected matchings on one exterior

This note gives the witnesses for [the packing theorem](README.md).
We use the core of [Bipartite/Example §§1–2](../../Bipartite/Example.md)
and the helper and guard idea of
[16 §§2–3](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Separation.md).
The incidences and counting proofs are included below. The path,
its restrictions on every matching endpoint, and the deterministic
edges between cells are part of this construction.

## 1. Labels and prescribed edges

Let $q=2^a$ with $a\ge96$, $K=\mathbb F_q$, $w=q^2$. There is one
cell for each $(x,y)\in K^2$, with $(0,0)$ special. Use any fixed
ordering of $K$ beginning at zero. Put
$$
 n=54000w,\quad f=13500w,\quad d=54w,\quad
 \tau=\binom{60}{2}-59=1711,\qquad b=2n+33+\tau,\quad C=b+1 .
$$
The full order is $N=66+917568(w-1)+924676$, counting the six
boundary vertices and 60 path points once. Take all labels terminal. Edges specified as bare or with a sign will
be verified to have the indicated ambient marking. Every unspecified
pair is absent except for the additions in §4.

**Boundary.** Take the root, its bare edge to $p$, and two shores
each indexed by $0,1$. The spokes have the constant sign of the shore
(0 or 1) and all four link edges between shores have sign
$1\oplus i\oplus j$ for indices $i,j$. No further edges touch the
root. Outside these six vertices lies $P$. Below, when referring to
a link $i$ without a shore index we mean one of the four individual
vertices, in shore-major order.

**Core in the special cell.** For each shore separately name its
vertices $a_0,a_1$ and the opposite ones $c_0,c_1$. Use a fresh
40-point core with the following edges.

* Make $h_{sij}$ for $s,i=0,1$ and $0\le j<4$. Join it to $a_i$ with
  sign $s$. For $j<2$ join it also to $c_j$ with sign $i\oplus j$ and
  join $h_{s0j}$ to $h_{s1j}$ with sign $1-s$.
* Pair $h_{0ij}$ to $h_{1,1-i,\bar j}$ by a bare edge, with
  $\bar j=1-j$ for $j<2$ and $\bar j=j$ otherwise.
* For each $i,j,k$ with $\max(j,k)\ge2$ take a guard attached to
  $a_{1-i}$ by a bare edge. Join it to $h_{0ij},h_{1ik}$ with signs
  1 and 0 respectively, and join these two points with sign 0.

Thus each link has 12 bare core contacts and six core contacts of each
sign (four in its own core and two in the opposite one).

**Path.** Take a single bare path $Q$ on $0,\ldots,59$ outside the
cells. For each nonedge $\{u,v\}$ of the path, $u<v$, and each shore
make a separate bare pair in the special cell. Join its first endpoint
to $u,a_0$ and its second to $v,a_1$, all bare. Call these the slots
of that shore. No path point has a boundary contact.

**Pools and pairs.** For each link $i$ take the following.

* Put 54,000 points of $F_i$ and 13,500 of $S_i$ in each cell, all
  attached to $i$ by bare edges. Join $p$ by a bare edge to one
  distinguished $S_i$ point in the special cell. For every path
  point give it ten private neighbours there in $S_i$, all bare,
  distinct from the distinguished point and from one another.
* In the special cell make a separate bare pair $W_i$ and attach
  its endpoints one each to the links of the opposite shore by
  bare edges.
* For each $s=0,1$ put 54 points of $D_i^s$ per cell, in six blocks
  of nine, attached to $i$ by spokes of sign $s$. Call these and
  the six core contacts of the same sign at $i$ together $M_i^s$.
  These $D_i^s$ denote helpers, unrelated to the row letter $D$
  in the packing test.
* For each $s$ make $H_i^s$ consisting of 40,446 disjoint pairs
  per cell and 11 additional pairs in the special cell. No endpoint
  touches a boundary vertex. We specify their types below. There are
  $r=n-f-d+11$ pairs per $H_i^s$.

Partition the path consecutively into twelve blocks of five labels.
Give one block to each of the twelve collections $H_i^0,H_i^1,W_i$
in this order by link. In its block with positions numbered $0,\ldots,4$,
join endpoint 0 of **every** pair of that collection to positions
$0,3$ and endpoint 1 to positions $1,4$, all bare. The two neighbours
of each endpoint have distance three. The disjoint blocks prevent
different $H$ collections sharing a path neighbour.

The exterior row $L_i^s$ at $i$ consists of $F_i,S_i$, the twelve
bare core contacts, two endpoints from other $W$ pairs, the $\tau$
slot contacts, and $M_i^s$. Thus
$$
 |L_i^s|=n+f+d+20+\tau,\qquad |L_i^s|+r+1=b-1 .
$$
No exterior vertex sees both links of a shore.

## 2. Paying for opposite contacts

For each $i,s$ and cell take the opposite contacts
$z\in M_i^{1-s}$ in that cell. To each assign four helpers of
$D_i^s$. A new contact at index $j$ in a nine-block uses indices
$j+1,\ldots,j+4$ modulo nine in the corresponding block. In the
special cell assign the six opposite core contacts to different blocks,
using indices $0,1,2,3$ in each. Join $z$ to its helpers in sign $s$.
The cyclic rule never asks for both directions of one edge. Each
helper has at most five users.

* Split the four ordered helpers into two consecutive pairs. For each
  helper pair $y_0,y_1$ use a fresh pair $t_0,t_1$ of $H_i^s$, with
  edge of sign $s$. Join $t_j$ to $z,y_j$ in sign $1-s$. Assign two
  fresh guards from $S_i$ in that cell to this pair. Join each guard
  to both $t$ points in sign $1-s$. Use distinct guards over both
  signs, outside the distinguished and path allocations.
* For every unordered pair of different opposite contacts with a
  common helper, use a fresh bare pair of $H_i^s$, joining its ends
  one to each of those contacts by bare edges. These are penalty
  pairs. The remaining pairs are plain bare pairs.

This uses at most $8\cdot60=480$ guards per link per cell and at
most $120+54\binom52=660$ pairs per collection per cell. There are
many plain pairs. In each allocation choose fresh positions in
increasing order, using lexicographic order for tuples. All choices
of the local enumerations work.

**Marking and triangle check.** In a core the bare matching has no
common neighbour at its ends. A guard's two $h$ contacts miss its bare
anchor. The core triangles are the ones on $a_i,c_j,h_{sij}$ for
$j<2$, those at $c_j$ on the same-$s$ edges, and those at $a_i$ and
the guard on a cross-sign edge of equal index $i$. Indeed a triangle
on $h$ points would need a same-$s$ edge and a point seeing both its
indices, impossible by the matching and column rules. Each listed
triangle splits and has no fourth common neighbour, as do the root
triangles. All indicated signs so far occur on triangles.

A new helper edge forms a triangle at its link with differently signed
spokes. Before the $H$ pairs, there is no triangle on contact points
using a new helper edge. A new $D$ point has neighbours among contacts
only of the opposite spoke colour at this link, with at most one old
core neighbour. Two new ones have no mutual edge, and an old one
cannot be adjacent to a new one of its own spoke colour there.
At a guarded pair the additional triangles are exactly
$z y_j t_j$, $z t_0 t_1$ and the two guard triangles on $t_0t_1$.
Each splits. Neither helper sees both $t$ points, the guards see
neither $z$ nor the helpers, and the $t$ points miss the link. This
also excludes a fourth common neighbour, including for the triangles
at the link. Penalty pairs have distinct contacts at their ends.
The new guards and the distinguished points retain their bare spokes.
The $W$ pairs and slots each have endpoints on different links of
one shore. Path neighbours of an endpoint are nonadjacent and mates
use disjoint pins. No other edge has both ends seeing one path point.
Thus every new path edge is bare. In particular these high degrees do
not change any marking.

**Core bound.** A safe set uses at most 32 vertices of one core, by
the eight bare pairs and 24 guards. At 32 it prohibits both opposite
links by triangles and at 31 at least one. To see this, index the
pairs by their sign-0 ends $(i,j)$. With all guards, a state 0 forces
state 0 at every occupied $(1-i,\bar k)$ for $\max(j,k)\ge2$.
These arcs are bidirectional. The four slots of columns 2 and 3
form a bidirected four-cycle and each other slot attaches to the
two opposite-index vertices there. Removing one slot leaves it
connected. Removing one guard instead removes just one directed arc
and leaves strong connectivity. Hence with loss at most one all
occupied slots have the same state. Each intact pair of same-state
$h$ points in a column below 2 prohibits its $c_j$. At most one such
column is damaged. Conversely all 24 guards and eight $h_{sij}$ are
independent on sign $s$, and lie in their own shore union.

**Link bound.** Count an arbitrary ambient-safe selection in
$$
 L_i^s\ \cup\ H_i^s\ \cup\ W_i\ \cup\ M_i^{1-s}.
$$
Budget one per row member and one per pair, total $b-1$. Count a
guarded pair with its two private guards as a group of budget three.
Taking both endpoints prevents both guards, so equality requires
both guards and one endpoint. If its user $z$ is present, equality
forces a missing helper by the triangle $z y_j t_j$.

Charge each selected opposite contact having a deficient group to
one such group of its own. Among those left, discard a contact from
each remaining conflict over a shared helper until none remain.
Every discard costs its own empty penalty pair, since both users
were selected. Each surviving contact forces two missing helpers
and the survivors' helper sets are disjoint. With $g$ helpers
missing we have therefore paid for all extra contacts and retained
at least $g/2$ loss. In addition **all** omissions at $F_i$, unused
(non-guard) $S_i$ positions, $W_i$ and plain pairs are unspent.
This argument bounds safe sets even when both spoke colours occur.

## 3. A deterministic graph for the added edges

On $K^2$ join points whose sum is $(t,t^3)$ for some $t\ne0$.
This undirected graph has degree $q-1$. It has no triangle, since
$t,u,t+u$ all nonzero give $t^3+u^3+(t+u)^3=tu(t+u)\ne0$.
Distinct points with equal first coordinate are nonadjacent and
have **no common neighbour**, because their steps to such a neighbour
would have to be identical.

Here are elementary expansion estimates. The additive characters
$(-1)^{\operatorname{Tr}(cx+dy)}$ form an orthogonal basis, where
$\operatorname{Tr}$ is the absolute trace to $\mathbb F_2$. Indeed the
trace polynomial is nonzero of degree $q/2$, so for each nonzero
coefficient the linear functional is nonzero. Translating by a point
on which the sign is negative cancels the character sum. The eigenvalue
at $(c,d)$ is the sum of the character on the $q-1$ steps. If $d=0$
and $c\ne0$ it is $-1$. Otherwise for $d\ne0$ put back the term at zero
and square the sum, writing the two arguments as $t,t+h$. The inner
sum over $t$ vanishes unless
$$
       (dh)^{q/2}+dh^2=0 ,
$$
by $\operatorname{Tr}(ut^2)=\operatorname{Tr}(u^{q/2}t)$.
Squaring gives $dh+d^2h^4=0$, with at most four roots. Thus the
absolute value before subtracting the zero term is at most $2\sqrt q$.
All nonconstant eigenvalues have absolute value at most $3\sqrt q$.

For sets of coordinate points $X,Y$ the ordered edge count differs
from $(q-1)|X||Y|/w$ by at most $3\sqrt{q|X||Y|}$, by removing the
constant projections of the indicators and applying Cauchy–Schwarz.
In particular sets each of size at least $10^{-9}w$ have an edge
between them. For $X$ of size $l>0$ the squared norm of its adjacency
image is at most $(q-1)^2l^2/w+9ql$. Cauchy–Schwarz on its support
therefore gives
$$
 |N(X)|\ge\left(\frac1w+\frac{9q}{(q-1)^2 l}\right)^{-1}
 \ge \min\{w/2,ql/72\}.
$$
No external estimate for finite-field graphs is required.

## 4. Applying the graph without losing prescribed traces

Assign one fixed injection of the position indices to shifts $\delta$ in $K$
and use this same injection in every cell.
Use consistent positions for all regular labels in all cells, even
when a position has a different role at the special cell. For example
enumerate $F,S,D,H$ in this order by link, sign where applicable,
index and endpoint, with all exceptional positions last. The number
per cell is at most
$$
 4(54000+13500+108+4(40446+11))+80+8+4\tau=924676<10^6 .
$$
Map a position in $(x,y)$ to coordinate $(x,y+\delta)$. Thus every
regular position contributes exactly one label at each coordinate,
and the total multiplicity is at most $10^6$.

Protect the following sets against additions within them.

* For each shore, its **shore support** consists of its two $F$
  pools, core, slots and all of $Q$.
* For each link and sign, protect $L_i^s\cup H_i^s\cup W_i$.

In the special cell reserve the first four positions of each $F_i$.
Add a bare edge between two cell labels precisely when their coordinates
are joined in §3, subject to the following exclusions.

* Do not join two labels in a common protected set.
* Do not join two labels sharing a boundary or path neighbour.
* Do not join a reserved point to any $H$ or $W$ endpoint.

No edges at the boundary or $Q$ are added in this step. Every prescribed
edge between cell labels is within a cell, with distinct shifts.
One added edge cannot complete a triangle through a cell label,
since a prescribed two-step path there stays in one cell. A triangle
through a boundary or path point is excluded explicitly. Two added
edges cannot span a prescribed edge because of the no-common-neighbour
property. Three would project to a triangle in §3. Thus the new edges
really are bare. This proves the marking, K₄ and signing claims for
the whole host.

Here are all separation and expansion facts used below. Let
$e=\lceil10^{-7}n\rceil$. The sixteen large classes are
$F_i,S_i,H_i^0,H_i^1$ over the four links. Two different classes are
compatible if contained together in a protected set.

1. Between any two incompatible classes, any two $e$-subsets have
   an added edge. Drop reserved points and the $S$ points allocated
   to the path or $p$, at most 605 points per class. No remaining
   cross pair is excluded. In particular distinct $H$ collections
   use disjoint path blocks, and classes with a common link would
   be compatible. Each subset still projects to at least
   $(e-605)/10^6>10^{-9}w$ coordinates. Apply §3.
2. Any $j\le0.01n$ exterior points outside a shore support have at
   least $10j$ added neighbours in its two $F$ pools. Each source
   can use all unreserved positions of at least one of the pools.
   Indeed it belongs to the protected link sets of at most one link
   on that shore, and a contact at a link places it in such a set.
   A $W$ endpoint belongs at its own index and one opposite link,
   which are on different shores. The $F$ pools have no path contacts.
   Assign each source to an available pool and take the larger group,
   of size at least $j/2$.
3. Write $R_i^*=L_i^0\cup L_i^1\cup H_i^0\cup H_i^1\cup W_i$.
   From any $j\le0.01n$ cell labels outside $R_i^*$ there are at
   least $10j$ added neighbours in the ordinary part of $S_i$,
   avoiding guards, $p$ and path allocations. All such pairs are
   eligible, since these destinations have just the link contact.
   Use the last 12,000 regular positions, assigning guards and
   special duties at the beginning. The path labels themselves
   have ten distinct private neighbours each, outside these positions.
4. From any $j\le e$ points of $H_i^{1-s}$ there are at least
   $10j$ added neighbours in $D_i^s$. No point of this $H$ has a
   boundary contact, no $D$ point sees $Q$, and the two collections
   share no protected set.

For 2–4 the chosen sources project to at least $j/(2\cdot10^6)$
coordinates. Their coordinate neighbourhood has size at least
$\min(w/2,qj/(144\cdot10^6))$. Multiply this by respectively
53,996, 12,000 or 54 fully available positions per coordinate.
For the first two tests $10j\le5400w$, for the last $10j\le10e$,
so both terms give the required bounds. These counts prove all four
properties simultaneously. The deterministic edges do not rely on
a typical outcome of a sampling procedure.

## 5. Full safe cap and the signed ranks

Take the exterior part $I$ of any ambient-safe set. A large class is
present if at least $e$ of its points occur. Present classes are pairwise
compatible since added edges are bare. Outside present classes there
are fewer than $0.01n$ selected points, using the upper bound
$$
          16e+8d+80+8+4\tau+60 .
$$
Each $H_i^s$ contributes at most $r+2(d+6)$, since only guarded
pairs can contribute both ends. By inspection of the protected sets,
a compatible list lies inside either the two $F$ pools of a shore or
$F_i,S_i,H_i^s$ for some $i,s$. If $|I|>b-5$ the list must be full.
A proper sublist contributes at most
$n+r+2(d+6)+0.01n<b-5$ including outsiders.

**Shore case.** Let $j$ count exterior points outside this shore
support. Its two $F$ pools lose at least $10j$ points. The core gives
at most 32. With $t$ path vertices chosen there are at least
$\binom t2$ empty slots, since chosen path points are independent
and each such nonedge forbids both ends of its slot. Thus
$$
     |I|\le 2n-10j+32+\tau+t-\binom t2+j\le b-9j .
$$
In the range under consideration $j=0$. Each selected own link costs
a different $F$ point by bareness. The loss from 32 pays all selected
opposite links by the core bound. At most one of the root and $p$
can be taken. This proves $C=b+1$ as an upper bound in this case.

**Link case.** Put $j=|I-R_i^*|$ and $u=|I\cap H_i^{1-s}|$ for
the present triple $F_i,S_i,H_i^s$. We have $j<0.01n$, $u<e$.
The non-path outsiders and the path outsiders cost at least $10j$
uncommitted $S_i$ points in disjoint allocations. By §4 the wrong
private class costs at least $g\ge10u$ missing helpers. Applying §2
to the rest yields
$$
             |I|\le b-1+j+u-10j-g/2\le b-1-9j-4u.
$$
Thus $j=u=0$ when $|I|>b-5$. Selecting the link $i$ costs a missing
$F_i$ point, $p$ costs the distinguished $S_i$ point, and both
opposite links together cost the $W_i$ pair. These are distinct
unspent losses. Without the root the unpaid boundary contribution
is at most the mate and one opposite link. With the root present
the mate and an opposite link cannot occur together since they make
a triangle with the root. Again the safe total is at most $b+1$.

For $|I|\le b-5$ even all six boundary vertices fit. This proves
the **ambient** upper bound without any independence assumption on
the safe selection.

**Tops and path.** On either sign choose either shore, both its
$F$ pools, the signed 32-set of its core, any one specified $q_0\in Q$
and one endpoint of each of its slots avoiding $q_0$. This is an
independent $b$-set in that side, by protection. The root raises its
size to $C$ since it has no exterior neighbour. Its projection outside that shore is exactly $\{q_0\}$.
Conversely every top in this sign is safe, so is in the shore case
with both pools full and $t\ge1$. Thus $Q$ is a bipartite transversal
and is contained in every outside transversal. It is induced and has
edges, ruling out an independent outside transversal.

**Nears.** The shore case omits at most one of the two pools'
points in total. In the link case equality at $b-1$ leaves every
$F_i$ point and one endpoint of $W_i$. More precisely, $g=0$, all
uncommitted $S_i$ points are present, and the guarded groups and
penalties pay any selected opposite contacts. To justify exact
equality on a signed side, first check the dominant sign. If the side
is $1-s$, each of the $2(d+6)$ guarded pairs with its two guards
contributes at most two, because on this side all four guard-to-pair
edges are retained. Even all $d+6$ extra contacts cannot cover that
loss. Hence the side is $s$. With $g=0$ every opposite contact is
excluded by its four retained helper edges. Every budget must now
be full. This forces all guards, one endpoint from each pair and
the whole of $L_i^s$.

Conversely on side $s$, $H_i^s$ and $W_i$ induce a matching with
no side edge into $L_i^s$. The guarded spokes from the pair endpoints
are opposite, penalty contacts go to the other colour, and $W_i$ has
no such contact. Added edges within this support were forbidden.
All endpoints are outside **both** rows of the shore. Therefore
$L_i^s$ with an arbitrary endpoint per pair gives exactly the
matching nears in [§2 of the main proof](README.md). Their number
of free pairs is
$$
       k=r+1=n-f-d+12,\qquad k/C\longrightarrow 0.3745 .
$$
Every endpoint sees the ends of its prescribed three-edge subpath.
This checks the obstruction on the stated sign for each of its four
links. Applying the same calculation separately on the other sign
finishes all eight orders.
