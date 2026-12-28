# Resistance to anchor contact deletions

**Follow-up.** [Two.md](Two.md) proves that **two deletions
do not always suffice**. Its host has exact cost three on all
four orientations, including the version with every live route
and every terminal signing. It replaces the pairs below by even
cycles. The supplementary checks are in [two.py](two.py).

## First construction, with exact cost two

**Theorem.** For arbitrarily large $C$ there are finite K₄-free
hosts of exact safe cap $C$ with the one-bare alternating root of
[Split](../../Alternating/Split.md). In one good signing, on **each
sign and each anchor shore**, put $b=C-1$, $m=b-2$, and
$Z=P\setminus(A\cup A')$. Write $\tau(R)$ for the smallest size of
a subset of $R$ inducing a bipartite graph in the chosen exterior
$J$ and meeting every independent $b$-set of $J$ (infinity if
none exists). Then

$$
  \tau(Z)=\tau(Z\cup\{r\})=2m
  \qquad\text{for every }r\in A\mathbin{\triangle}A'.
$$

In particular an outside bipartite transversal exists and an
independent one does not. **No direct repair survives the exact
test with zero or one anchor incidence erased**, even allowing
arbitrary other rows. With zero changes all top and near tests
can pass simultaneously. With two erasures at one anchor a full
repair exists. For these hosts the minimum cost is exactly two, counting
only anchor incidences erased and keeping the nine site edges.

[Section 8](#8-live-routes-and-all-signings) gives a separate
version for any fixed live debt, including zero, with these
conclusions after every live route in **every** good terminal
signing. The constructions and the cap bound are paper proofs.
The finite controls at the end are supplementary.

The starting point is [Components/Obstruction](../../Components/Obstruction.md).
There a single released filler hits all the planted tops with
singleton projections forcing a path. Here a missing slot can
be filled in five ways. A transversal skipping the path point
must then contain an odd cycle. Two leaves in one block also give an exact unit of
loss for the mixed-set argument.

## 1. The invariant after editing

The terminal set $F$ consists of the exterior $P$ and six boundary
vertices, a root $v_0$, its sole bare neighbour $p$ and the link
$K_{2,2}$. On each sign keep all ambient bare edges and the marked
edges of that sign. A good signing splits every triangle. Hence
each side is triangle-free and every independent set on it is
ambient-safe (no bare edge and no triangle). Adjoining $v_0$ to
an independent set of $J$ gives $\alpha(J)\le b$.

For a fixed sign the original exterior rows at two same-shore
link vertices are $A,A'$. Each meets all tops (size $b$) and
together they meet all near sets (size $b-1$). Otherwise add
$v_0$ and the missed anchor to a top, or $v_0$ and both anchors
to a missed near set. The added spokes are marked, and a triangle
at a missed anchor on two selected exterior points would have
all three edges in the other colour. This violates the safe cap.
This reasoning concerns the old host only.

Use the [direct sites](../../Private/Seven.md) $x,y,z,u,v,w,t$
with rows $X,Y,X',U,V,W,T$ and edges
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. The site graph is triangle-free.
Require independent rows and disjoint rows at adjacent sites.
For each independent site set $S$, the largest independent set
using exactly those sites has size

$$
  |S|+\alpha\left(J\left[P\setminus\bigcup_{i\in S}
                     \operatorname{row}(i)\right]\right).
$$

The test bounds this by $C$ for every $S$. A success has order
$|P|+7=|F|+1$ and keeps $J$ induced. In particular each
site's row together with its site neighbours is independent.
The neighbourhoods of $y,v$ among the sites are $xzt,xzuw$,
respectively. Thus

$$
 |Y|\le C-3=m,\qquad |V|\le C-4=m-1.
$$

The pair $yv$ forces $L=Y\cup V$ to hit every top. It is bipartite
even with overlap (assign shared labels to one side), avoids
$X\cup X'$ and has size at most $2m-1$. Erasing a common point
from just one row does not change the outside region. Erasing
an exclusive $r$ adds exactly $r$. This proves sufficiency of
the displayed $\tau$ condition without any top or near assumption
on the edited rows. Swapping $x,z$ is an automorphism. No safety
assumption on a rewired graph enters the test.

Two difficulties explain the construction.

* If singleton top projections onto $Z$ occur and an outside
  transversal exists, $J[A\cup A']$ has independence number
  $b-1$. Each such top contains the intersection of the maximum
  independent sets of $J[A\cup A']$. A point released from this
  intersection hits all those witnesses at once.
  See [Gadget](../../Components/Gadget.md).
* If an exclusive $r$ is isolated within $J[A\cup A']$, its
  closed $J$-neighbourhood lies in $Z\cup\{r\}$, induces a star
  and hits every top by maximality. Its size is at most
  $b+1=m+3\le2m-1$ for $m\ge4$.

The proof below obtains absence of independent outside transversals
as a consequence. It does not use this as an extra hypothesis.

## 2. A block with five replacements for each slot

Fix a shore $a_0,a_1$ and denote the opposite shore by $c_0,c_1$.
All edges introduced in this section outside the imported cores
are bare. A **pair** for two distinct triggers $e,f$ consists
of fresh adjacent points $u_e,u_f$. Join each to its trigger and
give them different anchors $a_0,a_1$ as neighbours. Choose the
assignment so neither trigger sees its endpoint's anchor. In
our uses at most one trigger sees an anchor of this shore, and
it sees only one. With no triggers the pair has just the two
anchor contacts and its internal edge. A pair contributes at most
one point to a safe set and zero if both triggers are chosen.
It creates no triangle. Each endpoint's other two neighbours
are nonadjacent and the mates have disjoint other neighbours.

Start a block with disjoint **slots**, each a singleton or a bare
edge. Every slot label sees exactly one $a_i$ in the host. On
each sign there will be a specified independent choice of one
point per slot entirely in the two anchor rows. For every slot
add a private chordless five-cycle. Call its vertices decoys.
They have no link contacts. The different cycles are disjoint
with no edges between them. Add a separate pair for

1. every nonedge between distinct decoys in the block, including
   across cycles, and
2. each decoy and each label of its own slot.

There are no direct decoy-to-slot edges. Write $M$ for the number
of slots plus the number of added pairs. If a safe choice misses
$e$ slots, takes $k$ decoys and has $f$ incidences of a chosen
decoy with its own occupied slot, it has size at most

$$
                       M-e+k-\binom{k}{2}-f.                 \tag{1}
$$

Indeed the chosen decoys are independent, and the two kinds of
empty pairs are disjoint. Different slot labels of a bare edge
cannot both be selected. Since $k-\binom{k}{2}\le1$, the gain
over the occupied slots and pair budget is at most one. With
$e=0$ we have $f=k$. Thus the rank is at most $M$, and missing
$e\ge1$ slots costs at least $e-1$.

**Witness property.** Start with the specified choice, no
decoys and one available endpoint per pair. This attains $M$
in the chosen sign, entirely in the anchor union. For any
one released anchor label $r$ in the block there are two
possibilities.

* Some such choice omits $r$. This includes any endpoint of
  a pair with both choices available.
* Otherwise $r$ is a selected slot point or the mate of the
  endpoint forbidden by a selected slot point. Empty that slot
  and choose **any one** decoy of its cycle. Every pair still
  has an available endpoint. In the mate case use the endpoint
  on the now empty slot side of the relevant pair. It avoids $r$
  even when the chosen decoy is its other trigger.

This gives five independent choices of size $M$ avoiding $r$ in
the second case, each with just its chosen decoy outside the
original anchor union. We only need one choice for each decoy.
No transfer of independent sets between signs is involved.

### The two types of blocks

**Leaf block of type $i$.** Use two singleton slots, the two
leaves, both joined by bare edges to $a_i$. There are ten
decoys and $35+10=45$ pairs, so $M=47$. Both leaves missing
costs at least one by (1). The two anchors receive 47 and 45
contacts respectively, with 47 going to $a_i$.

**Core block.** Use three disjoint copies of the same shore's
40-point core from [Example §§1–2](../../Bipartite/Example.md)
sharing only their boundary. In each, the eight matched pairs
and 24 singleton guards are the 32 slots. For clarity, here are
the core data and the facts needed from the cited proof.

* The labels $h_{sij}$ have $s,i\in\{0,1\}$ and $0\le j<4$.
  Their $a_i$ edges have sign $s$. For $j<2$ their $c_j$ edges
  have sign $i\oplus j$, and $h_{s0j}h_{s1j}$ has sign $1-s$.
  Match $h_{0ij}$ to $h_{1,1-i,\bar j}$ by a bare edge, where
  $\bar j=1-j$ below 2 and $\bar j=j$ otherwise.
* For $\max(j,k)\ge2$ the guard $g_{ijk}$ has a bare contact
  to $a_{1-i}$. The triangle on $h_{0ij},h_{1ik},g_{ijk}$
  has edge signs $0,0,1$ in cyclic order. In sign $s$ take all
  guards and all $h_{sij}$. This independent set has one point
  per slot in the two anchor rows.
* A full safe selection in one copy prohibits both $c_j$.
  With all guards present, choosing the 0 endpoint in slot
  $(i,j)$ forces the 0 endpoint in $(1-i,\bar k)$ whenever
  $\max(j,k)\ge2$. These implications are bidirectional, connect
  the four high-column slots in a cycle, and attach every other
  slot to that cycle. Hence all eight endpoints have the same
  first index. For each $j<2$ the two points in column $j$
  make a triangle with $c_j$.

Use **one** block across all three copies, including all
cross-copy pairs of nonadjacent decoys. Its budget is

$$
 M_0=96+\binom{480}{2}-480+5\cdot120=115176 .
$$

If even one $c_j$ is present in a safe set, all three copies
must miss a slot. By (1) the loss is at least two, enough to
pay for both opposite vertices. This protects all core contacts
while permitting a one-slot replacement.

## 3. The prescribed graph

Let $h$ be a sufficiently large even integer. Use

$$
 n=h^{20},\quad s=h^4,\quad t_*=h^{18},\quad
 b=n+s,\quad C=b+1 .
$$

Give the two link shores indices $0,1$. Join $v_0$ to each
vertex of shore $d$ in sign $d$, give the cross edge at indices
$i,j$ sign $1\oplus i\oplus j$, and use just the bare edge
$v_0p$ in addition. There are no other contacts to $v_0,p$.

Put **two disjoint paths** of $s$ vertices each in the exterior,
with union $Q$, each numbered $0,\ldots,s-1$. The rest of the
exterior $P_*=P-Q$ is partitioned into the following classes.
Use only the edges specified below and in §2. The paths and all
further edges are bare except for the specified marked edges
in the cores and on the boundary.

### Bulk classes

Use two independent sets $X_+,X_-$, each of size $n$, anticomplete
to $Q$. In each set designate a distinct point for each link
vertex and join it to that vertex. All other points in these
classes are ordinary. The edges added later between the bulk
classes keep their union bipartite.

### Path classes

Make one class for each shore, with $a_0,a_1$ that shore.
Include its core block. For every nonedge of $Q$ put one pair
in this class with those two path vertices as triggers. There
are $q=\binom{2s}{2}-2(s-1)$ pairs. Divide

$$
            b-1-M_0-q=47D+\ell,\qquad 0\le\ell<47.
$$

Add $D$ leaf blocks, alternating types 0 and 1, and $\ell$ pairs
without triggers. Here $D\sim n/47$. With $k$ path points chosen,
the class together with $Q$ contributes at most

$$
                  b-1+k-\binom{k}{2}\le b.                 \tag{2}
$$

Every leaf block with both leaves missing and the core losses
above subtract from this bound. For each specified path point
$\xi$, take it alone from $Q$, a full choice from each block
and one available endpoint of every remaining pair. This is an
independent $b$-set in the chosen sign. Initially its only point
outside this shore's anchor union is $\xi$. The five alternatives
in §2 are also available with the same $\xi$.

### Target classes

Use the tree and designated-pair construction of
[Obstruction §2](../../Components/Obstruction.md), with the
following precise path attachments. Partition the ordinary
points of each bulk class into groups of size at most $t_*$
using $O(h^2)$ groups, for example by taking consecutive full
groups and a possible remainder. In each bulk class pair the
two designated points of one shore bijectively with the two
of the other. Each ordinary group and each of the four
designated pairs is a target $D'$ with its own fresh class.

For a target of size $l$ give the class $b-l$ fillers. Give
each link vertex a distinct one as a bare neighbour. For an
ordinary target only, split its leaves recursively as equally
as possible in a binary tree, stopping at singletons. At each
internal node add a fresh adjacent pair to the class, one point
joined to every leaf below the left child and the other to every
leaf below the right child. These pairs have no link contacts.

For $k\ge1$ selected ordinary leaves, exactly $k-1$ nodes have
selected leaves in both children, by suppressing unary nodes
in the spanned subtree. The class and its target give at most

$$
                (b-l)+(l-1)-(k-1)+k=b.                      \tag{3}
$$

At zero leaves the bound is $b-1$. Each single ordinary leaf
attains $b$ with the fillers and available endpoints. In a
designated class equality requires both target points and all
fillers. In either case missing fillers subtract from the bound.

Write $a=s/2$. For $0\le i<a$ take the two points

$$
              2i,\qquad 2((i+1)\bmod a)+1
$$

**in each path**. Their union over the two paths is a group of
four contacts. The $a$ groups partition $Q$. Each group is
independent and contains the ends of an odd subpath of length
at least three in each path. In each target class attach all
members to groups cyclically, first the fillers and then the tree
endpoints with mates consecutive, one group per member. Thus
mates have disjoint path contacts. Every path point sees at least
$\lfloor(b-t_*)/a\rfloor$ fillers in each such class. The top
witnesses of (3) and of the designated classes use no path point.

### Marking and degree budgets

The boundary and the core copies have exactly the triangles
checked in [Example §1](../../Bipartite/Example.md). They are
the root triangles, the $a_i c_j h_{sij}$ triangles, the
$c_j h_{s0j}h_{s1j}$ triangles and the triangles on each guarded
pair with third point the guard or $a_i$. They have both colours,
no fourth common neighbour and cover every specified coloured edge.
Different copies share only boundary vertices and have no edges
to one another. The bare pair check of §2 applies also to the
path pairs. The decoy cycles have no chords. The tree mates
have disjoint leaf and path contacts, ordinary leaves miss the
link and $Q$, and a filler sees at most one link vertex. Thus
none of the other edges creates a triangle. This proves the
claimed marking, K₄-freeness and good signing before separation.

In particular replication is compatible with the **ambient**
link degree budget. A link vertex receives $46D+O(1)$ contacts
from its own leaf blocks, $q+\ell$ from the path and extra
pairs, $O(1)$ from the core blocks (large but fixed), and
$O(h^2)$ from bulk and target classes. Even including the three
boundary neighbours this is
$46n/47+o(n)<C$. No later bare selection touches the boundary.
Every prescribed exterior vertex sees at most one link vertex
per shore. These checks are also used in the separation argument.

## 4. Separating the classes with paired leaves

Two leaves within any one leaf block will be treated as a
single point **only for the bare edge selection**. In the
prescribed graph identify them, keeping the union of their
neighbourhoods. Each fibre is independent and lies in a single
class. Use a bar for the projection to this graph. We choose
cross edges there, then replace each chosen edge by all edges
between the two fibres. No original incidence is changed.

We use [Separation](../../Components/Separation.md) on
$\overline{P_*}$ with these constants:

* $\eta=10^{-6}$, threshold $H=\lceil\eta n\rceil$,
  minimum individual list size $n/100$,
* expansion $20k$ for $1\le k\le3\eta n$.

Here is the change in its proof. Keep sampling probability
$h^{-19}$ and the original large-set requirement of half the
pairs eligible. In the small-set estimate delete any at most
$20k$ potential neighbours. At least
$k(n/100-20k)\ge kn/200$ eligible pairs remain, of mean at
least $kh/200$ after sampling. The probability of fewer than
$kh/400$ edges is at most $\exp(-kh/1600)$, summable over
the $\exp(O(k\log h))$ tests of each size. The estimates in
§3 of that lemma deleting all sampled edges in triangles are
unchanged. They use the same order, degree, edge and upper
list-size bounds, losing $o(h)$ edges per vertex into each
list and $o(nh)$ in total. Thus a surviving edge exists after
every such exclusion. The large-set proof works for this fixed
$\eta$ since its means are still $\Omega(nh)$. The conclusion
also retains the maximum added degree $O(h^3)$.

Use the following lists in that lemma.

| Class | Set to expand into | External points required to expand |
|---|---|---|
| Bulk | Whole class | All |
| Path | One contracted point per leaf block | All |
| Target | Fillers | All except its own target |

All external points here are in $\overline{P_*}$, outside the
specified class. Forbid all additional edges between a target
class and its own target. Otherwise allow every pair across
different classes which is a nonedge and has no common neighbour
anywhere in the prescribed quotient, including the boundary
and paths.

We verify the hypotheses in detail.

* There are $O(h^2)$ classes of size $O(n)$ and $O(h^{22})$
  points. Every set to expand into has size at most $2n$.
  Inside $\overline{P_*}$ the maximum degree is $O(t_*)$ and
  the edge count $O(h^{22}\log h)$. Block sizes are bounded
  independently of $h$. An ordinary leaf sees $O(\log h)$
  ancestor endpoints, each endpoint at most $t_*$ leaves and
  its mate. Hence even two steps from any point in this induced
  graph reach $O(t_*\log h)=o(n)$ points.
* Each quotient point has at most four path contacts and each
  path point sees $O(h^2 n/s+s)=o(n)$ points of the quotient
  classes. Common path neighbours therefore cost $o(n)$
  partners per vertex.
* Except for $O(h^2)$ points, contacts to any given link vertex
  come only from its own shore's path class. Thus between
  two $H$-sets using disjoint collections of classes, common
  link neighbours exclude $o(n^2)$ pairs. Target prohibitions
  cost $O(nt_*)=o(n^2)$ by counting from the target-class
  endpoints. Together these estimates leave at least half the
  pairs eligible for large $h$.
* Into a bulk class at most $t_*$ additional partners are
  forbidden by target membership and at most four by the link.
  Into a target class its own target has been exempted, and at
  most four fillers have a link contact. Into a path class,
  each external point misses at least one anchor of that shore.
  Thus at least $\lfloor D/2\rfloor$ contracted leaf points
  survive the link restriction. After all other exclusions
  this gives at least $n/94-o(n)>n/100$ partners. Each of the
  other two types has $n-o(n)$ or more.

Apply the lemma and lift the edges. Any triangle containing a
lifted edge would project to a triangle containing a chosen edge,
since fibres are independent. Thus every added edge is bare,
the degree bound increases by at most a factor of two, and all
marking and signing checks persist. Every witness in §3 is
unchanged. It is contained in one class with just path points
or its own target in addition. The bulk classes remain independent
individually and still miss $Q$.

## 5. The cap for every mixed safe set

Take **any** ambient-safe set and write $I$ for its exterior
part. If $|I|\le b-5$ both the exterior bound $b$ and the full
bound $b+1$ hold even allowing all six boundary vertices. Otherwise
$\overline{I-Q}$ contains at least $(|I|-s)/2\ge4H$ points and
no chosen edge. Here $I$ takes at most $s$ vertices of the two
bare paths. The large-set conclusion of Separation gives one
dominant class with fewer than $H$ projected points outside it.

When $j$ actual points outside the dominant class in $I-Q$
are on its external list, their images number $k\ge j/2$ and
$k<H$. For $j>0$ we have $k\le3\eta n$, so expansion excludes
at least $20k\ge10j$ distinct members of the specified set in that
class. In a path class each excluded point means **both** leaves
of a different block are absent, costing at least one by (1).
This is the reason for selecting edges after contraction.

**Bulk dominance.** Count all outsiders of $I-Q$ in $j$. We
have $|I|\le n-10j+j+s=b-9j$, forcing $j=0$ in this range.
Each selected link vertex excludes a different designated point
of the bulk class.

**Path dominance.** Again count all outsiders of $I-Q$.
Equation (2) gives $|I|\le b-9j$, so $j=0$. Each selected
$a_i$ excludes both leaves of a distinct block of its type,
costing one. If any $c_j$ occurs, the core block loses at least
two. These costs are disjoint.

**Target dominance.** Exclude the target $D'$ from the outsider
count $j$ and put $k'=|I\cap Q|$. In addition to the $10j$
missing fillers, path contacts alone force at least
$k'\lfloor(b-t_*)/a\rfloor/4\ge10k'$ missing fillers because
each filler has four such contacts. The two losses can overlap.
Using (3) or the designated-pair count gives

$$
 |I|\le b+j+k'-10\max(j,k')\le b-8\max(j,k').
$$

Thus $j=k'=0$. Each selected link vertex excludes its own
different filler.

In every case $|I|\le b$, each link vertex is paid for, and
$v_0,p$ contribute at most one between them. This proves the
full safe cap $b+1$. On either sign, adjoining $v_0$ to a planted
exterior top gives an independent set of this size, hence a safe
one. Both the cap and $\alpha(J)=b$ are exact.

We record two consequences for independent exterior traces, each
applied on its own sign.

1. Every top contains the whole dominant bulk class, or a path
   point for path dominance, or at least one ordinary target
   point for an ordinary target class, or both designated target
   points for a designated class. These follow from equality in
   the respective bounds.
2. Call a bulk point in a bulk class, the two leaves of a block
   in a path class, or a filler in a target class a **unit**.
   A trace of size $b-i$ for $0\le i\le2$ misses at most $i$
   units of its dominant class. A doubleton unit is missed only
   if neither leaf occurs. This follows by subtracting the
   disjoint unit losses in the same bounds.

## 6. Exact transversal size after any one erasure

Fix either sign and either shore. Set

$$
 L_* = Q\ \cup\ ((X_+\cup X_-)\cap Z).
$$

This is bipartite, consisting of the paths and a subgraph of
the two bulk classes with only cross edges. It has size
$2s+2(n-2)=2m$. It hits every top by §5, since each designated
pair has one member outside the chosen shore. This proves the
upper bound before and after any erasure.

Let $L$ be an arbitrary bipartite top transversal in $Z$ or
$Z\cup\{r\}$ for an exclusive $r$. It may contain any other
available exterior labels. We first show that $L$ contains
all of $Q$ with at most one exception.

* For $\xi\in Q$ the original witness in the chosen shore's
  path class forces $\xi$ unless it uses $r$ and $r\in L$.
  A release outside this class has no effect.
* If the release is inside a leaf or core block, apply the
  witness property of §2 for this same $\xi$. Either a witness
  avoiding $r$ forces $\xi$, or for every decoy $d$ of one
  five-cycle there is a top avoiding $r$ with available
  projection exactly $\{\xi,d\}$. Omitting $\xi$ then forces
  the whole bare five-cycle into $L$, which is impossible.
* An endpoint of a triggerless pair is avoidable. For a path
  pair with triggers $\xi_1,\xi_2$, a specified endpoint is
  compulsory only at the path point triggering its mate.
  All other path points are forced. If this one point is
  omitted, $r$ itself must be in $L$.

Consequently at least one path is entirely in $L$. Every vertex
of **every target class** sees two ends of an odd subpath on
that intact path. Its inclusion would create an odd cycle in
$J[L]$. This also excludes any newly released label there.
The single-leaf tops of (3) now force every ordinary bulk point
into $L$. The designated tops force at least one label from
each designated pair. A released designated point may substitute
for its mate, but cannot pay for two pairs.

The disjoint bulk requirements contribute $2(n-4)+4=2n-4$.
The paths contribute $2s$, or $2s-1$ together with the released
path-pair endpoint, which is outside the bulk classes. Thus

$$
                      |L|\ge 2n-4+2s=2m .
$$

This proves both equalities for $\tau$, including the case of
a shared membership whose erasure leaves $Z$ unchanged. In
fact no independent transversal exists even in the enlarged
region, since $2m>b$ here. Section 1 rules out **all** choices
of the five free rows and both anchor orders.

## 7. Sharpness and scope of the failure

Here the original three-rank test of
[Seven §1](../../Private/Seven.md) is applicable whenever the
individual top and joint near conditions on the anchors hold.
The following selections of whole units are possible greedily.
For a bounded number of units per class, there are $O(h^2)$
already chosen labels, forbidding $O(h^5)=o(n)$ candidates
through added edges. Within each class the candidate units
are mutually anticomplete and have no prescribed edges to
candidate units of other classes. Each class offers $\Omega(n)$
units, even when excluding all link-attached target fillers
and all designated bulk points from ordinary choices. When
designated points are needed, choose them first.

**All upper tests with zero changes.** Put the even points
of each path and $X_+\cap Z$ in $V$, the remainder of $L_*$
in $Y$. For $U=W=K$ take the two anchor-shore designated points
of $X_+$, two ordinary points of $X_-$ and two units in each
other class, independent and avoiding $V$. Overlap with $Y$
is allowed on $u,w$. For $T$ take an
anchor-shore designated point of $X_-$ and one further unit in
each nonbulk class, independent and disjoint from $Y\cup K$.
Then $K$ hits every top and near set. A top missing $V$ cannot
have $X_+$ dominant and meets $T$ in its dominant class. The
remaining pair $yv$ uses $L_*$. Thus all triangle, top and near
conditions pass together. The lower failure is visible directly.
$V$ has size $m$ and avoids the rows of $xzuw$.

**A repair with two erasures.** Choose an independent set $L'$
of one unit per class, avoiding designated points and link-attached
target fillers. In the path class of the chosen shore use a leaf
block attached to $a_0$. Its two leaves are the only points of
$L'$ in the anchor union. Erase their two incidences at $a_0$.
Tops and near sets containing a deleted leaf are dominated by
this path class by §5. They meet leaves of many other blocks
of each type. Thus the edited anchors still hit tops individually
and near sets jointly.

Use $Y=V=L'$, $T=\varnothing$ and $U=W=K'$ for an independent
choice of three further units per class disjoint from $L'$.
Now $L'$ hits every top, and $K'$ hits every trace of size
$b,b-1,b-2$. All adjacent rows are disjoint. Every independent
site set using $u$ or $w$ is covered by $K'$ up to the maximum
site size four. Of the other sets, pairs are covered by an
anchor or $L'$, and triples contain $x,z$. There is no remaining
four-set. This verifies the full test on precisely the same $J$.

In fact $K'$ alone is an independent neighbourhood for one new
vertex over the **unchanged** whole signed side. Each independent
$C$-set there uses at most three boundary points, by the retained
link matching and $v_0p$. It therefore meets $K'$ on the exterior.
The obstruction is specific to the prescribed sites and edit
budget.

## 8. Live routes and all signings

The preceding host used a specified signing. For the stronger
version fix an integer $d\ge0$ **before** choosing $h$. Use the
marked part construction of [Components/Live](../../Components/Live.md)
and [Bipartite/Live §1](../../Bipartite/Live.md) before §4.
The two inputs are a vertex-minimal K₄-free edge-Ramsey graph
for two triangles (Folkman's theorem) and the distant positive
and negative signal senders constructed in
[DegreeThree/Forced §1](../../DegreeThree/Forced.md). The
senders are K₄-free, admit good colours and force prescribed
equality or inequality of two signal edge colours. The signal
edges have endpoint distance at least four, and either allowed
assignment extends.

Take a new reference edge. Between each marked edge away from
$v_0$ and the reference attach its own sender to enforce its
prescribed sign up to global interchange. The number needed is
bounded independently of $h$, since all decoys, leaves and
penalty pairs use only bare edges. Use private interiors. A
private vertex has old neighbours only among the endpoints of
one signal and cannot see both signals. Any triangle or K₄
meeting the interior lies inside that sender. No old bare edge
changes status. The reference edge and all signal edges must
lie in triangles, since otherwise they could be recoloured
freely. The prescribed signing extends independently through
the senders.

Add $d$ disjoint copies of the vertex-minimal graph, discarding
edges lying in no triangle of a copy. Put all new vertices
(reference, private interiors and copies) in one extra class
of $P_*$ with empty expansion set and empty external list.
Include them as external points on every old list. They are
bounded in number with $d$ fixed and each sees at most one
vertex per link shore. None has a path or bulk contact in the
prescribed graph. All §4 estimates persist. The extra class
cannot dominate a large safe set and each of its chosen points
counts among the outsiders in §5. This proves the ambient cap
even before any deletion, without a signing of the copies.
The planted witnesses with the root still attain it. The
host is connected. Each point of every nonbulk class has
added contacts into both bulk classes, the boundary meets
the designated points and both paths see target fillers.
More explicitly, the added graph between the two bulk classes
is connected. In each component both parts must have at least
$H$ points by expanding the larger part if both are smaller,
or an $H$-subset if one is large. Two such components contradict
large-set separation.

A live deletion selects a vertex in a remaining minimal
noncolourable marked witness. All connections between the
copies and the rest are bare. The rest admits the extended
signing, and deleting any one vertex in an intact copy makes
it colourable. Thus every minimal witness lies in one intact
copy and uses all its vertices. Every live route takes exactly
$d$ steps, one per copy, preserving all senders. At $d=0$
this simply gives the every-signing version on a colourable host.

After any such route, colour bare edges arbitrarily for the
purpose of applying sender rigidity. Every good signing agrees
on the specified marked part away from the root up to inversion.
A spoke of colour $i$ forces the spoke at the other end of
the incident colour-$i$ link edge to have colour $1-i$.
Propagation around the alternating cycle gives opposite
constant spoke colours on the shores. Both patterns work here.

Terminal independence implies ambient safety on each sign,
as all surviving ambient bare edges are kept. High exterior
traces cannot contain any point of the new class by §5. The
planted witnesses still exist, and additional anchor contacts
in the new class belong to none of them. The proofs of §§6–7
therefore hold verbatim using units only from old classes.
In particular the transversal lower bound permits arbitrary
new labels in the five free rows. The order of quantifiers
is every live route, every good terminal signing, each of its
two signs, each shore, and every permitted erasure.

## 9. Scope and checks

This is a realized host family. The proof uses the probabilistic
existence of the separating bare edges. It assumes no extremality,
completion or independence-criticality. It settles the one-deletion
test under the four bipartite hypotheses. The stronger
[second construction](Two.md) also rules out a universal
two-erasure guarantee. Neither construction disproves the
Ramsey-relative comparison.

The isolated branch is `research/rr-02-resilient`. The refreshed
`research/ramsey-relative-recurrence` tip was
`abf2f98c4966e44b27619648dad3607abbbc4330`, identical to the
given reference (zero changed files). Paths in this directory
are relative to `RamseyRelative/Parallel/02-resilient/`.

Run [check.py](check.py) from the repository root with
Python 3.10+ and assertions enabled.

~~~sh
python3 -B RamseyRelative/Parallel/02-resilient/check.py
~~~

The inputs are fixed in the script. It checks the site sets,
the boundary and six cores, all full safe selections within each
individual core (two per copy) and their opposite-shore prohibitions.
For each block on both shores in both signs it stores pairs
by their two triggers,
checking the anchor assignment and the available endpoints.
For a fixed witness pattern it computes the labels mandatory
in all endpoint completions. A release is covered if it avoids
the mandatory set for the original pattern or avoids the union
of the five mandatory sets for some one-slot replacement.
Intersecting these obstructions checks every label at once.
Counts include testing a base label even when absent from that
sign's anchor rows. The leaf-block check also enumerates all
subsets of the two leaves and ten decoys. The path controls
test every pair endpoint and every single missing point for
three small path lengths.

Actual output with Python 3.12.16 follows. `None` denotes the
core block, 0 and 1 the two types of leaf block.

~~~text
Sites: independent sets by size [1, 7, 12, 6, 1, 0, 0, 0]
Boundary and cores: vertices, edges, triangles, full safe choices 246 801 364 12
Block None rank, releases covered, witness patterns 115176 921120 1924
Block 0 rank, releases covered, witness patterns 47 368 44
Block 1 rank, releases covered, witness patterns 47 368 44
Paths: s, pairs, endpoint releases, pin tests 6 56 112 36
Paths: s, pairs, endpoint releases, pin tests 8 106 212 64
Paths: s, pairs, endpoint releases, pin tests 10 172 344 100
~~~

These are finite local checks. The asymptotic separation, the
global cap, the full transversal theorem and its live lift rely
on the arguments above. No solver verdict or numerical endpoint
is used.
