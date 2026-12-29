# No fixed budget of anchor losses suffices

**Theorem.** For every integer $k\ge1$ there are arbitrarily large
safe caps $C$ and genuine K₄-free hosts with an alternating root such
that on **both shores of both signs** the following hold.

* There is an outside bipartite top transversal. There is no independent
  one. Even making any $k$ old anchor labels available leaves the
  minimum bipartite size exactly $2(C-3)$.
* The direct graph with its nine prescribed site edges fails for
  **any** two new anchor rows whose union omits at most $k$ labels
  of the original union. Additions and transfers are unrestricted.
  One fixed choice of the other five rows passes every triangle,
  top and near test through every choice of at most $k$ incidence
  deletions. Only the lower test prevents success there.
* Exactly $k+1$ deletions suffice, all at one anchor. Thus the exact
  optimum is also $k+1$ if the cost counts lost union labels and
  transfers and additions are free.

There are live versions of these hosts with any prescribed debt
$d$ in the range in §7. The conclusions hold after every live
route and in every good terminal signing. The whole debt can
nevertheless be recovered on either side keeping all old pairs.
[Hybrid](Hybrid.md) gives a second version below the size obstruction.

This is a paper existence proof. Its new input is the arbitrary
budget [device](Device.md). The outer construction combines
[02 §3 and §4](https://github.com/Drefetr/open-math-agents/blob/f49dc0e4b2eeabeb8659fb96eb4e11c87e9f1237/RamseyRelative/Parallel/02-resilient/Two.md)
with the protected path slots of
[10 §3](https://github.com/Drefetr/open-math-agents/blob/d8d38a180ba66ceec495bfb402b9f3c55756da1d/RamseyRelative/Parallel/10-audit/OneContact.md).
All constants in the inner construction are fixed **before** sending
the outer parameter $h$ to infinity.

## 1. Necessary size

Use [the original notation](../../Private/Seven.md). A safe set contains
no triangle or ambient bare edge. A good signing splits every terminal
triangle. In either signed side, keeping the ambient bare edges and
one colour, every independent set is safe. Remove the six old boundary
vertices to obtain a signed exterior $J$ on $P$ with
$\alpha(J)\le b=C-1$ by adjoining the root. Let $m=C-3$.
Ranks $b,b-1,m$ are called top, near and lower respectively.

For one shore write $B=A\cup A'$ for its original signed exterior
row union, $Z=P-B$. For the sites $x,y,z,u,v,w,t$ write
$X,Y,X',U,V,W,T$ for their current rows. The site edges are
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. By the independent sets
$\{x,z,t\}\cup Y$ and $\{x,z,u,w\}\cup V$, any successful graph has
$$
 |Y|\le m,\qquad |V|\le m-1 .
$$
The nonedge $yv$ forces $L=Y\cup V$ to hit every top. It induces
a bipartite graph, and $|B\cap L|\le |B-(X\cup X')|$. This proves
the obstruction once every such transversal using at most $k$ labels
of $B$ has size at least $2m$. No anchor hit is presumed after an edit.

## 2. A block protecting up to k vacancies

Fix a shore with vertices $a_0,a_1$. A slot has one label or two
labels joined by a bare edge, so contributes at most one point. Every
slot label touches precisely one of the two anchors in the ambient
host. We allow further prescribed edges, as specified below. There is
a designated selection of one label per slot, independent on the chosen
sign and lying in the two anchor rows. This selection can depend on a
specified path point.

For each slot make $k$ pools, numbered $1,\ldots,k$. In each pool
of each slot put $2k+1$ disjoint bare five-cycles. Their vertices are
called outer alternatives and have no direct link contacts. For each
of the following unordered pairs place one separate copy of the
[device](Device.md), using the pair as triggers.

* Two distinct nonadjacent alternatives with the same pool **number**
  or belonging to the same slot.
* An alternative and a label of its own slot.

A device has private vertices of budget $r$, including $r$ vertices
on each of two grid shores attached to the corresponding anchors.
At most one trigger sees an anchor. Orient the grid to avoid common
anchor neighbours along trigger edges. Devices have no mutual edges
and create no new triangle. They cost at least one unit from $r$ if
both triggers are chosen. They achieve $r$ entirely on their grid
when at most one trigger is chosen. With neither trigger they can
achieve $r$ avoiding any bipartite set using at most $k$ grid labels.

Write $l$ for the number of slots, $p_0$ for their total labels,
$u=5(2k+1)$ and $D_l$ for the number of devices in this block. Then
$$
 D_l=k\left[\binom{lu}{2}-lu\right]+l\binom{k}{2}u^2+kup_0,
 \qquad M_l=l+rD_l .
$$
The first term counts same-number nonedges. The second counts different
pools of one slot, and the third pays for slot-label conflicts. The
budget depends on both $l$ and $p_0$.

**Loss.** With $v$ vacant slots, $a$ selected alternatives and $f$
devices with both triggers selected, the block contributes at most
$$
 M_l-v+a-f\le M_l-v+\min(k,v).
$$
Indeed discard from the counting list all alternatives with occupied
slots, then one endpoint per remaining conflict. At most $f$ removals
suffice. Survivors use distinct vacant slots and distinct pool numbers,
since adjacent alternatives could not have been selected together.

**Avoidance.** Given any bipartite $L$ meeting the anchor union in
at most $k$ labels, one can still fill the block to $M_l$ disjointly
from $L$. Mark the slot of each slot label in $L\cap B$. For every
device whose grid meets $L$, mark its slot-label trigger's slot if it
has one, and forbid its outer-alternative triggers. All grid points
belong to $B$. There are at most $k$ marked slots and $2k$ forbidden
alternatives. Empty exactly the marked slots in the designated
selection. Use different pool numbers for the vacancies. On each take
one of its $2k+1$ five-cycles free of forbidden points and select one
vertex outside $L$, possible by bipartiteness. No device has two
triggers active. Every device whose grid meets $L$ has neither active,
so use its avoidance property there and a full allowed grid shore
elsewhere. No retained slot label belongs to $L$ because the designated
selection was in $B$. The only new selected labels are private or
outer alternatives, so compatibility with a prescribed path singleton
persists.

## 3. Prescribed host

Use the six vertices of [Example §1](../../Bipartite/Example.md).
Write $v_0$ for the root. Its one bare neighbour $p$ is a leaf.
The root sees the two link shores by opposite constant spoke colours.
The link is complete bipartite with edge colour $1\oplus i\oplus j$
between indices $i,j$. No further edges touch $v_0,p$.

Take a bare path $Q$ on $2s$ vertices labelled from 0, $s=h^4$.
Use one path class for each shore, made of the following blocks.

1. One core block of $2k+2$ copies of the 40-point shore core of
   [Example §§1–2](../../Bipartite/Example.md), protected together.
   Each copy has 8 bare matching slots and 24 singleton guards.
   The indicated signed 32-set consists of the guards and all
   $h_{\sigma i j}$ on sign $\sigma$. Each full safe copy prohibits
   both opposite link vertices by triangles. These are the only
   imported core facts needed. Write $M_c$ for this block budget.
2. For each of the $q=\binom{2s}{2}-(2s-1)$ nonedges $ij$ of $Q$
   on distinct vertices, make $k+1$ fresh two-label slots, each pair
   seeing $i,a_0$ and $j,a_1$ respectively. Protect those $k+1$
   slots as one block of budget $M_p$. Any single path point permits
   the designated selections. Choosing both triggers $i,j$ empties
   all $k+1$ slots, costing at least one.
3. A leaf block of type $i$ has $k+1$ singleton leaves adjacent to
   $a_i$ and is protected as above. Denote its budget by $M$.
   Missing all the leaves costs at least one. Use $D$ such blocks,
   alternating types.

Choose the unique integer $n$ in $[n_0,n_0+M)$, $n_0=h^{20}$, such that
$$
 b=n+s,\qquad b-1-M_c-qM_p=MD,\qquad D\in\mathbb Z .
$$
Then $D\sim n_0/M>0$ for large $h$. Each link vertex sees $M$ labels
in each leaf block of its type and $M-(k+1)$ in the other type.
Counting the other contacts below, its degree is
$(1-(k+1)/(2M))n_0+o(n_0)<C=b+1$. For $j$ selected path points
the path class together with $Q$ contributes at most
$$
 b-1+j-\binom j2\le b,                                      \tag{1}
$$
with the leaf and core losses additional.

Make two bulk classes $X_+,X_-$ of size $n$ each. In each designate
one distinct point per link vertex, joined to it by a bare edge.
Write the four points as $r_0,r_1,c_0,c_1$ by shore. Use the two
pairs $r_i,c_i$ as targets. **Add the two other matching edges**
$r_0c_1,r_1c_0$ between these exterior points. This drops the bulk
bound by two while keeping the designated target pairs independent.
No other edges lie inside either bulk class. There are no path-to-bulk
edges in this version. Call the remaining bulk points ordinary.

Partition the ordinary points in each bulk into $O(h^2)$ groups
of size at most $t=h^{18}$. Each ordinary group and each designated
pair is the target of a separate class. For an ordinary target of
size $l$ put a balanced binary tree on its leaves, with a fresh bare
pair at each internal node joined to the two child leaf sets respectively.
Add $b-l$ single fillers. With $a\ge1$ selected leaves at least $a-1$
pairs are lost, by counting branching nodes of the spanned subtree.
Thus the class with its target contributes at most $b$, or $b-1$ at
zero leaves. A specified single leaf permits equality with every
filler and one point per pair. For a designated pair use $b-2$
fillers only, with equality requiring both points. Each absent filler
costs one more in either bound.

In each target class give each link vertex $k+1$ distinct private
filler neighbours. Cyclically assign the path pairs
$2j,2((j+1)\bmod s)+1$ for $0\le j<s$ to all fillers followed by
all tree endpoints, with mates consecutive. These pairs partition the
path, are nonadjacent and have opposite parity. Mates have disjoint
pairs. These prescriptions introduce no triangle. In particular the
new bulk matching has no common neighbour at either end of any edge,
and its endpoints have no tree contacts. Slot mates see different
anchors and different path points. No device touches a path point
directly. Only the original core and root triangles remain. All new
edges apart from the imported marked structure are bare.

## 4. Selecting edges

Allow the extra classes of §7. For sampling only, contract the
$w=k+1$ leaves of each leaf block to a single label. Every fibre
is independent. Sample across classes on the quotient on $P_*=P-Q$.
Lift each selected edge completely between its fibres. Any new
triangle would project to a triangle with a selected edge.

Use as expansion destinations the ordinary bulk points, the contracted
leaf units of a path class or the fillers of a target class. Into every
old class require expansion from every other class, exempting precisely
its own target if present. Exclude pairs between a target class and its
own target. Otherwise use cross-class nonedges with no common prescribed
neighbour anywhere in the quotient, including at the link or on the path.

Set $\gamma=1/(4M)$, $\eta=\gamma/(1000w)$ and $H=\lceil\eta n_0\rceil$.
Require a selected edge between any two $H$-sets on disjoint
collections of classes, and at least $10wj$ distinct selected neighbours
in the specified destination for any $j$ listed sources with
$1\le j\le3\eta n_0$. The selected edges will be bare of maximum
added degree $O_k(h^3)$ even after lifting. Here are the checks
for [Separation](../../Components/Separation.md) with changed constants.

* There are $O_k(h^2)$ classes of size $O_k(n_0)$. All devices are
  fixed finite graphs. On $P_*$ there are $O_k(h^{22}\log h)$
  prescribed edges, maximum degree $O_k(t)$ and at most
  $O_k(t\log h)$ points reachable from a given vertex in one
  or two steps. A tree leaf sees $O(\log h)$ ancestors and a
  tree endpoint sees at most $t$ leaves and its mate. Other
  internal degrees are bounded. Each point has at most two path
  contacts. Each path vertex sees $O_k(h^2 n_0/s+s)=o(n_0)$ points.
* At each link vertex all but $O_k(h^2)$ contacts lie in its own
  path class. Common link neighbours therefore rule out $o(n_0^2)$
  pairs between any two tested large sets. Target bans cost at
  most $2Ht$ pairs counting from the targeting endpoint. Together
  with the first bullet this leaves at least half the pairs eligible.
* Each individual list has at least $\gamma n_0$ partners. Bulk
  destinations have no link contacts and target bans there cost
  at most $t$ points. In target classes only $4w$ fillers have link
  contacts. Into a path class at least $\lfloor D/2\rfloor$
  contracted units survive the link check, since an external
  point sees at most one anchor of that shore. Other losses are
  $o(n_0)$ per vertex in these lists.
* Sample at $h^{-19}$. Excluding any $10wj$ destination points
  still gives mean at least $j(\gamma n_0-10wj)h^{-19}\ge j\gamma h/2$.
  The probability of fewer than $j\gamma h/4$ edges is at most
  $\exp(-j\gamma h/16)$, beating $\exp(O_k(j\log h))$ choices.
  Large tests have mean $\Omega_k(n_0h)$. Separation §3 applies
  unchanged with the above order, degree, edge bounds and destination
  sizes below $2n_0$. Triangle deletion loses $o(h)$ per star per
  destination and $o(n_0h)$ globally with probability tending to one.
  This proves simultaneous existence.

No selected edge touches $Q$, lies inside one class, or joins a
target to its own class. The planted witnesses are preserved.

## 5. Exact cap and a stronger trace estimate

Let $I$ be the exterior part of an ambient-safe set. For
$|I|>C/7-3$ its projected size off $Q$ is at least
$(|I|-s)/w>(1/(7w)-o(1))n_0$. It contains no selected edge, so
all but fewer than $H$ projected points lie in one dominant class.
Indeed if no class supplies $H$ points, accumulate classes until
reaching $H$, using fewer than $2H$ and leaving at least $H$
elsewhere. If a class supplies $H$, apply the same separation against
its complement. No extra class of size at most $n_0/(32w)$ can dominate.

Write $j$ for the points of $I-Q$ outside the dominant class counted
on its expansion list. Their images number at least $j/w$ and fewer
than $H$, so they cost at least $10j$ distinct destination units.
A missed leaf unit means all $w$ leaves in a single leaf block are
excluded by the complete lift, losing one by §2.

* In a bulk class the disjoint bare edges give $|I|\le b-2-9j$.
  Loss of ordinary points is separate from the matching.
* In a path class (1) gives $|I|\le b-9j$. Further net block
  losses are additive.
* In a target class put $a=|I\cap Q|$. Each path vertex sees at
  least $\lfloor(b-t)/s\rfloor$ fillers there, each filler seeing
  just two path points. These cost at least $10a$ fillers for
  large $h$. The losses can overlap with expansion losses. Targets
  are exempted in $j$, so $|I|\le b+j+a-10\max(j,a)\le b-8\max(j,a)$.

Thus $|I|\le b$. To check the full ambient cap we need only consider
$|I|>b-5$, since the boundary has six vertices. Then $j=0$ and in
the target case $a=0$. Each selected link vertex in the bulk case
costs its own distinct designation relative to $n$ (count these
omissions instead of the matching loss). In a path class each
link of its own shore costs a distinct leaf unit of its type.
Any opposite link forces at least one vacancy in each of the $2k+2$
core copies. After replacements this still costs at least $k+2$,
paying for both opposite links. In a target class each link costs
distinct fillers. Finally $p,v_0$ contribute at most one.

Tops exist on every sign by a path-class selection with a specified
single point of $Q$, full slots in every block and a grid shore in
each device. Adding $v_0$ attains the safe cap $C=b+1$. These sets
are independent on the specified sign and avoid any extra classes.
Independent terminal traces are ambient-safe. In these hosts $p$ is
a leaf, so a top missing one original anchor row could be enlarged
by $p$ and that anchor in the signed side. A near set missing both
could be enlarged by $p$ and both anchors. Each would contradict
the cap. These arguments justify the original anchor tests only.
Three further consequences follow.

1. A trace of rank $b-i$, $0\le i\le2$, misses at most $i$ units
   of its dominant class. Use ordinary points, leaf units or fillers
   respectively. A path-class top uses a path point, a target-class
   top uses an ordinary leaf or both designated targets. The bulk
   matching excludes bulk tops and near sets.
2. Every top meets each original shore union in at least $k+1$
   labels. In a target class all fillers occur. In a path class
   all leaf units are represented. At least $k+2$ core copies are
   full since there can be at most $k$ vacancies across the core
   block. In a full copy the triangle prohibiting insertion of each
   opposite link vertex supplies a contact on the chosen sign.
   Its other two points are in the independent trace and the
   triangle is split.
3. If a trace above $C/7-3$ contains $a_0>0$ points from the extra
   classes, then $j\ge a_0$ and $|I|\le b-8a_0$. This persists
   for independent traces after adding edges to the signed exterior.

## 6. Sharp obstruction and repair

Fix a sign and shore. In the original outside set take
$$
 L_* = Q\ \cup\ ((X_+\cup X_-)\cap Z).
$$
This is bipartite. The internal bulk matching edges all lose one
endpoint, and other bulk edges run between the two classes. It has
size $2s+2(n-2)=2m$. It hits every top by §5 since one member of
each designated pair is outside the anchor union.

Suppose a bipartite top transversal $L$ meets $B$ at most $k$ times.
Every $\xi\in Q$ must be in $L$. Otherwise take $\xi$ and the full
disjoint choices of §2 in **every** block of the path class for
this shore. The specified slot selections exist even in path blocks
incident to $\xi$, and replacements never introduce a contact to
$\xi$. This gives a missed top. Now every point of every target
class sees the ends of an odd subpath of $Q$, so none can be in $L$.
The individual target witnesses force every ordinary bulk point and
at least one member of each of the four disjoint designated pairs.
Consequently
$$
       |L|\ge 2s+2(n-4)+4=2m .
$$
The original $L_*$ remains available in each enlarged outside region.
An independent transversal is impossible since $2m>b$. This proves
the negative result even for transfers and additions by §1.

**Upper tests.** Take $V$ to be the even path vertices and outside
plus points, $Y$ the rest of $L_*$. For $U=W=K$ and for $T$ take
two disjoint independent selections of two units per nonbulk old
class, using all labels of each chosen unit. No bulk units are
needed here. All triangle conditions hold. Both $K,T$ hit every
top and near set. Every independent triple includes $u,w$ or $t$.
The only independent pairs not using any of these are $yv$ and $xz$.
The first passes by $L_*$ and the second by §5(2), even after any
$k$ deletions. Thus these rows work simultaneously up to the lower test.

**Exact repair.** Take an independent row $L'$ of one unit per old
class, including both bulk classes. Avoid link-attached target fillers,
and use a leaf block of type zero in the chosen shore's path class.
Its only old contacts in $B$ are that block's $w=k+1$ leaves, all
at the same anchor. Erase precisely those memberships. The anchors
still hit every top individually and every near jointly. Only traces
containing erased labels need checking. Such a trace is dominated
by the corresponding path class since no leaf block is a target.
Both leaf types have many surviving units there.

Use $Y=V=L'$, $T=\varnothing$, $U=W=K'$ with $K'$ a disjoint
independent choice of three more units per old class. These independent
selections and the upper selections exist greedily. Candidate pools
have $\Omega_k(n_0)$ units with no prescribed conflicts between
ordinary points, leaves and unattached fillers. The $O_k(h^2)$
earlier labels in a row exclude only $O_k(h^5)=o(n_0)$ candidates
via added edges. Two rows need only be disjoint where required.
By §5(1), $L'$ meets all tops and $K'$ hits even all lower traces.
An independent site set using $u,w$ or both is therefore paid.
Among the other sites every independent pair uses an anchor or
$Y,V$, every independent triple includes $x,z$, and no four-set
remains. The cost in union labels is also exactly $w$ since these
leaves touch only one anchor.

## 7. Live routes, arbitrary signing and the whole debt

The preceding proof works for a specified signing without extra
classes. For the stronger version use the sender and seed construction
of [Live](../../Components/Live.md) **before** the selection of §4.
The inputs are the same fixed signal senders and a vertex-minimal
K₄-free graph edge-Ramsey for two triangles as there. For fixed $k$
only a fixed number of marked edges (link and cores) away from $v_0$
need forcing up to global interchange. Use private distant senders
to a reference edge and keep their new vertices together in one
extra class. As in Live, each new point sees at most one vertex per
shore and no new point has prescribed contacts to a leaf unit, bulk
point or target filler.

For $0\le d\le h^{22}$ add $d$ disjoint copies of the fixed minimal
seed stripped of edges outside triangles. Group whole copies into
additional classes of size at most $n_0/(32w)$, filling a class until
the next copy would exceed this bound. This uses $O_k(h^2)$ classes
and adds $O_k(h^{22})$ prescribed edges of bounded degree. These
classes, like the sender class, have empty expansion destinations and
external lists as receiving classes. They are required to expand into
all old classes. Include them in large-set tests, permitting eligible
bare edges between extra classes. All bounds in §4 are unchanged.
The size condition holds even for the sender class for large $h$.
Thus §5 bounds every mixed safe set in the unsignable host when $d>0$.
Old witnesses remain safe since neither old marking nor the edges
inside the witnesses have changed.

Only bare edges connect the copies to the rest. Every minimal
noncolourable marked witness lies in one intact copy and uses all
its vertices by vertex minimality. One live deletion there makes
it colourable. Every live route takes exactly $d$ steps, deleting
one vertex per copy. All senders survive. Every good terminal signing
has the prescribed colours away from the root on the forced edges
up to simultaneous interchange. The alternating link forces the two
constant opposite spoke colours. The proof works for either choice.
The added vertices in anchor rows are absent from the witnesses,
so §6 still applies. This proves the quantifiers for each host
constructed with its chosen $d$, including the colourable $d=0$ case.

Finally let $S$ be all surviving extra vertices. In either signed
side the old six vertices have independence at most three by their
perfect matching. By §5(3) and the [six-copy lemma](Batches.md#2-simultaneous-copies-of-an-arbitrary-set)
one can add $6|S|$ vertices at cap $C$ keeping all old pairs.
As $|S|\ge d$, this covers the entire debt. The proof also works
on any triangle-free capped graph obtained by adding edges in the
signed exterior and changing boundary contacts, subject to the same
boundary independence bound. It makes no such assertion about
recomputing the marking of a changed ambient host. Even without
the extra class the leaf at $p$ gives a one-step extension by
[Batches §1](Batches.md).

This separates two repair problems. It supplies no counterexample
to the Ramsey-relative comparison.
