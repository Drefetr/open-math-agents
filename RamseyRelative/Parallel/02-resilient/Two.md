# A host requiring exactly three anchor contact deletions

**Two deletions do not always suffice.** For arbitrarily large
safe caps $C$ there are genuine signed K₄-free hosts with the
one-bare alternating root and the following property on **each
of the four orientations**. With $b=C-1$, $m=b-2$, the two
original rows $A,A'$ of that shore, $B=A\cup A'$ and $Z=P-B$,

$$
       \boxed{\quad\tau(Z\cup R)=2m
                 \quad\text{for every }R\subseteq B,\ |R|\le2.\quad}
$$

Here $\tau(D)$ is the minimum size of a bipartite subset of $D$
meeting every independent $b$-set of that sign's exterior $J$.
There is an outside bipartite transversal and no independent
one. Both conclusions hold even after the two releases. The
nine-edge direct construction fails with any zero, one or two
anchor incidences erased and arbitrary choices of the other five
rows. Erasing three incidences at one anchor suffices on these
hosts. The all-signings and live versions are in §7.

This strengthens the [one-erasure obstruction](README.md).
We use its notation and give the changes to the construction and
proof. All sets called independent below are in the specified
sign, unless the host or another graph is explicitly indicated.
The classification of large safe sets will apply to the ambient
host, including sets mixing different classes.

## 1. What two releases change

Let $F$ consist of the exterior $P$ and the six original boundary
labels. A safe set contains no ambient bare edge and no triangle.
The old root is $v_0$, its unique bare neighbour is $p$, and
its four marked neighbours form the alternating link. Retain every
bare edge on both sides and split every surviving triangle by one
good signing. For each orientation the anchor top and near tests
follow from the original cap as in [§1](README.md#1-the-invariant-after-editing).

Use sites $x,y,z,u,v,w,t$ with rows $X,Y,X',U,V,W,T$ and
edges $xy,yz,xv,zv,yt,uv,vw,wt,tu$. For independent rows
disjoint on site edges, each site's row together with its site
neighbours is independent. The exact site test bounds their
sizes by $C$. It gives $|Y|\le C-3=m$ and $|V|\le C-4=m-1$.
The pair $yv$ forces $Y\cup V$ to hit every top. This union
is bipartite even with overlaps and lies outside $X\cup X'$.
Two membership deletions make at most two labels of $B$
available, including the possibility of spending both deletions
on one shared label. Thus the boxed claim contradicts
$|Y\cup V|\le2m-1$ in both orders of $x,z$. This uses neither
the old anchor tests after editing nor safety after rewiring.

There are two problems with simply enlarging the old blocks.

* Releasing both ends of a bare pair can hit every witness
  using a full pair. More generally, releasing an exclusive
  label and its only neighbour in $J[B]$ makes its whole closed
  neighbourhood available. This star hits all tops by maximality.
* Two independently vulnerable slots need two simultaneous
  replacements. Allowing two gains for one vacant slot would
  violate the cap.

We replace all the auxiliary anchor pairs by even cycles with a
controlled loss, and allow replacements in two pools, charging
both same-pool and same-slot conflicts. The large constants below
are fixed for the existence proof.

## 2. An even cycle with two triggers

The cycle imposes a loss of at least one for selecting both
trigger labels $e,f$ together. These labels are external to the cycle.
At most one sees an anchor of the current shore $a_0,a_1$,
and that trigger sees just one. All edges in the device, including
its contacts, will be bare.

### Cycle loss

On $C_{2r}$ number the vertices in cyclic order
$E_0,O_0,\ldots,E_{r-1},O_{r-1}$. For a forbidden set $D$ of
vertices let $w(D)$ count parity changes in its cyclic order,
zero when empty. Then

$$
                 \alpha(C_{2r}-D)=r-w(D)/2.                  \tag{1}
$$

For nonempty $D$, successive forbidden points at distance $l$
in the forward direction leave a path on $l-1$ points, worth
$\lfloor l/2\rfloor$. The distances sum to $2r$, and the odd ones
are exactly the changes. The empty case is the cycle itself.
Adding forbidden points cannot decrease $w$.

Join the entire even part to one anchor, the odd part to the
other. Join $e$ to $E_0,E_{r/2}$ and $f$ to
$O_{r/4},O_{3r/4}$. Choose the assignment to anchors so that
each trigger misses the anchor of its contacts. If just one
trigger is taken, the whole parity opposite its contacts is
available. If both are taken, their four contacts already give
four changes.

### Inner five-cycles

Take $r=10\cdot6\cdot101\cdot100=606000$. Partition the
$r$ consecutive **indices** (one $E,O$ pair per index) into
ten equal sectors numbered cyclically modulo ten, each of six
equal cells. Each cell consists of 101 rounds of 100 consecutive
indices.

For each sector $j$ make two separate five-cycles, of types I
and II. These 100 new vertices are the **inner decoys**. Assign
them distinct residues $0,\ldots,99$. In a five-cycle index its
points in cyclic order by $t=1,\ldots,5$. A decoy has no
contacts in sector $j$. In every other cell it sees one vertex
per round, at its private residue, of the parity specified by
the table. Offsets are relative to sector $j$.

| Type | Initial whole sectors | Split sector | Final whole sectors |
|---|---|---|---|
| I | $O$ on 1 through 7 | 8, first $t$ cells $O$, remaining cells $E$ | $E$ on 9 |
| II | $E$ on 1 through 4 | 5, first $t$ cells $E$, remaining cells $O$ | $O$ on 6 through 9 |

There are no other edges of the device. In particular the inner
decoys miss both anchors and both triggers. Their individual
cycle contacts are spaced apart, and contacts of different
decoys are disjoint. A trigger's contacts are nonconsecutive
and miss the other trigger's contacts. The parity attachments
and the choice of anchors therefore create no triangles, even
if one trigger is an old marked core point.

**Any two different decoys prescribe opposite parities on
some whole cell.** For different types the seven whole $O$
sectors and four whole $E$ sectors intersect. For equal type
and equal gap sector use the different cuts $t$. For equal
type and neighbouring gap sectors, take the last cell of the
earlier pattern's split sector, still in the initial run of
the later pattern. For a forward shift $\delta=2,\ldots,8$,
type I's shifted final sector is at offset $\delta-1$, in
$1,\ldots,7$. For type II the shifted final sectors have
offsets $\delta-4,\ldots,\delta-1$ modulo ten, intersecting
$1,\ldots,4$. This exhausts the cases.

In a cell of disagreement the two decoys together forbid
202 positions alternating in parity in cyclic order, by their
distinct residues. Hence the loss on the large cycle is at
least 101 whenever two or more inner decoys are chosen.

**Budget.** Count the large cycle and its inner decoys, excluding
the triggers. With no decoys the bound is $r$, down by at least
two with both triggers. With one decoy its own contacts have
two changes, paying for it. With both triggers there are at
least four changes, leaving a net loss of at least one. With
two or more decoys the loss of 101 pays for all 100 possible
decoys and one more. Consequently for every safe selection $I$ and the private
vertex set $W$ of this device,

$$
                |I\cap W|\le r-\mathbf 1_{\{e,f\}\text{ both chosen}}.    \tag{2}
$$

### A full choice avoiding two specified cycle labels

Assume **neither trigger is taken**. With no forbidden labels take either
parity. A single forbidden label or two of the same parity
are avoided by the opposite parity.
For forbidden labels $E_x,O_y$ let $j$ be the sector of $x$.
Choose a five-cycle with gap $j$ as follows.

* If $y$ is at offset 1 through 7 use type I. At offset 8 or
  9 use type II. In both cases $O_y$ falls within an $O$ run.
* In sector $j$ itself use type I if $E_x$ precedes $O_y$
  within that sector, and type II in the reverse order.

For **each** of its five decoys the contacts together with
$E_x,O_y$ have exactly two changes. Indeed the gap of type I
accepts $E$ then $O$, and that of type II accepts $O$ then $E$.
In the different-sector case the gap needs to accept only $E$.
Equation (1) gives $r-1$ available cycle points, and the decoy
restores the count to $r$. These are five full choices, each
with only its own decoy outside the anchor union.

In particular, for any bipartite $L$, some one of these full
choices avoids $L$ whenever the specified labels are all the
cycle points in $L$. At least one vertex of the bare five-cycle
is absent from $L$. The argument imposes no condition on other
available labels.

## 3. Protecting two vacancies in a block

Use either of these slot systems from [the first construction](README.md#the-two-types-of-blocks),
with the indicated new multiplicities.

* A leaf block of type $i$ has **three** singleton slots. Each
  leaf is attached by a bare edge to $a_i$.
* A core block has **four** copies of the 40-point shore core
  of [Example §§1–2](../../Bipartite/Example.md). Each copy has
  eight bare matching slots and 24 singleton guards. Keep the
  exact edges, link contacts and signs there. Each full safe
  copy excludes both opposite link vertices by triangles.
  On sign $\sigma$ the guards and all $h_{\sigma i j}$ give
  an independent full choice in the two anchor rows, one label
  per slot.

Write $l$ for the number of slots and $p_0$ for the number of
slot labels. Each slot label sees one anchor of this shore.
Give each slot **two pools** indexed 0 and 1. In each pool of
that slot create five disjoint bare five-cycles. Call these
$50l$ labels **outer decoys**. They have no link contacts and
no edges to one another except their cycle edges.

Use one private device of §2 per unordered pair of the following
triggers, counting each pair only once.

1. Two distinct nonadjacent outer decoys in the same pool
   (same index across the whole block) **or** belonging to the
   same slot.
2. An outer decoy and any label of its own slot.

These are all the new edges. In particular the two triggers
are never joined by the device. With $u=25l$ the number of
devices and the resulting block budget are

$$
       P_l=2\left(\binom{u}{2}-u\right)+625l+50p_0,
       \qquad M_l=l+rP_l.                                   \tag{3}
$$

The first term counts within-pool nonedges, the second counts
cross-pool same-slot pairs. Use $M=M_3$ and $M_c=M_{128}$.
The leaf block has 7,425 devices and $M=4\,499\,550\,003$.
The core block has 10,318,400 devices and
$M_c=6\,252\,950\,400\,128$. Each leaf block gives its own
anchor $M$ contacts and the other $M-3$.

### Loss bound

If $v$ slots are vacant, $k$ outer decoys chosen and $f$ devices
have both triggers selected, the block contributes at most

$$
             M_l-v+k-f\ \le\ M_l-v+\min(v,2).               \tag{4}
$$

For the first inequality use (2) and the bare matching slots.
For the second, delete from the **counting list** of selected
outer decoys every one with its own slot occupied, then remove
one endpoint of each still present conflict of type 1. These
removals cost at most $f$ labels. Any two selected outer decoys
were nonadjacent by safety. Thus the survivors use distinct
vacant slots and distinct pools. There are at most $\min(v,2)$.
This step only counts the selected labels, with no change to the
graph or to the safe set.

In particular missing all three leaves costs at least one. If
an opposite link vertex is in the safe set, each of the four
cores misses a slot, so the net cost is at least two.

### A full block avoiding an arbitrary bipartite transversal candidate

Fix a sign and the block's shore. Let $L$ be any bipartite
subset of the exterior with $|L\cap B|\le2$. We exhibit an
independent choice of size $M_l$ in the block disjoint from
$L$. Start with the specified full slot choice for this sign.
Mark slots for vacancy by the following rule.

* A slot label of $L\cap B$ marks its own slot.
* Whenever the large cycle of a device meets $L$, mark the
  slot of its slot-label trigger if present, and forbid its
  outer-decoy triggers as choices.

All large-cycle vertices belong to $B$ by bare contacts.
Each of at most two labels in $L\cap B$ therefore marks at
most one slot and forbids at most two outer decoys. There are
at most two marked slots and at most four forbidden decoys.

Empty exactly the marked slots. Assign different pool indices
to them. In each assigned pool take a five-cycle of that slot
without any forbidden decoy, possible since there are five
cycles. From it select one vertex absent from $L$. The chosen
outer decoys are in distinct slots and pools, and their own
slots are empty. Thus no device has both triggers. Moreover
every device whose large cycle meets $L$ has **neither** trigger.
For such devices use the last part of §2 with their actual
cycle labels in $L$. For all others use a whole available
parity. These choices are independent together since the
devices have private interiors, and no choice touches $L$.
The count is exactly $M_l$.

This proof handles two erased labels of the same device, two
devices with a common trigger, and two different slots. Choosing
the witnesses after fixing $L$ avoids any assumption that the
outer and inner five-cycles can be coloured compatibly.

## 4. Host, budgets and separation

Take $h$ sufficiently large and divisible by six. Let
$s=h^4$, $t_*=h^{18}$, and let $Q$ be **three disjoint bare
paths**, each of even order $2s/3$. Thus $|Q|=2s$ and
$\alpha(Q)=s$. Put $q=\binom{2s}{2}-(2s-3)$. Choose the unique
integer $n$ in $[h^{20},h^{20}+M)$ for which

$$
 b=n+s,\qquad b-1-M_c-rq=MD,\qquad D\in\mathbb Z.
$$

Here $D\sim n/M$ is positive for large $h$. This choice removes
any need for leftover unprotected pairs. Set $C=b+1$.

Keep the original six boundary vertices, alternating colouring
and two bulk classes $X_+,X_-$ of size $n$ with four designated
points each as in [§3](README.md#3-the-prescribed-graph).
Use the following classes on $P_*=P-Q$ in addition to the two
bulk classes.

**Path classes.** For each shore use a path class consisting
of one core block, $D$ leaf blocks alternating types and one
device of §2 for each nonedge of $Q$ with those two path
points as triggers. Each path device uses its own inner decoys.
Since both triggers miss the link either assignment of parities
to anchors works. For $k$ selected path points, every pair
among them is a nonedge and triggers a loss. By (2) and (4)
the path class together with $Q$ contributes at most

$$
                 b-1+k-\binom{k}{2}\le b.                   \tag{5}
$$

The block losses of §3 are additional. For any one path point
$\xi$ we obtain a top by taking $\xi$, full block choices
and full path devices. No path device sees two selected triggers.

**Target classes.** Keep the [target classes](README.md#target-classes)
and their bulk attachments. The ordinary groups of size at most
$t_*$ partition the nondesignated points in each bulk class.
Use $O(h^2)$ groups. Each designated pair in one bulk class
matches one point of each shore. A class with target size $l'$
has $b-l'$ fillers with four distinct bare link contacts, one
per link vertex. For an ordinary group the balanced binary
tree adds a pair per internal node seeing the leaves of its
two respective children. For a designated pair use no tree.
Retain the prohibition on adding edges from any such class
to its own target.

Use $a=s/3$. For each $0\le i<a$, take positions
$2i,\,2((i+1)\bmod a)+1$ in **each** of the three paths,
numbering from zero. Attach each member of each target class to
one of these six-point groups cyclically, fillers first, then
tree endpoints with mates consecutive. The groups partition
$Q$ and each contains the ends of an odd subpath of length at
least three on each path. Thus they are independent and mates
get disjoint groups. For $k\ge1$ selected ordinary leaves,
$k-1$ tree pairs are emptied by branching, so the class and
its target contribute at most $b$, or at most $b-1$ at zero
leaves. A single leaf with the fillers and one available endpoint
per pair attains $b$. For a designated target equality requires
both points and every filler. These counts lose one per missing
filler.

**Marking.** In each large cycle adjacent points see distinct
anchors and have no common trigger or inner decoy. A decoy's
neighbours on the large cycle are independent and adjacent
decoys have disjoint neighbourhoods there. A cycle point and
its trigger have no common anchor, and different devices have
no cross edges at this stage. Outer decoy cycles have no chords.
Together with the tree and path contact checks above this leaves
only the root and imported core triangles, exactly those verified
in [§3](README.md#marking-and-degree-budgets). In particular
every new edge is bare, the host is K₄-free and the given signing
is good.

**Anchor degrees.** A link vertex has
$(M-3/2)D+O(1)$ contacts in its own leaf blocks and $rq$ in
its path devices. Core and boundary contributions are fixed,
and bulk and target contacts number $O(h^2)$. Its ambient
degree is therefore $(1-3/(2M))n+o(n)<C$. The small positive
fraction saved by alternating leaf types is essential. All
external points still see at most one link vertex per shore.

### Selecting additional bare edges

Contract the three independent leaves of each leaf block to
one point only for selecting edges and lift every selected
edge to the complete bipartite graph on its two fibres.
Use the [same lists and eligibility rule](README.md#4-separating-the-classes-with-paired-leaves).
The expansion sets are the whole bulk class, the contracted
points of a path class, and the fillers of a target class.
Every external point of the projected $P_*$ is required to
expand into a given class except for that class's own target,
if any. Across classes exclude target-class-to-own-target
pairs, edges and pairs having any common neighbour in the
prescribed quotient.

For precision, set $n_0=h^{20}$, $\gamma=1/(4M)$,
$\eta=\gamma/1000$ and $H=\lceil\eta n_0\rceil$. We use
[Separation](../../Components/Separation.md) with minimum
individual list size $\gamma n_0$ and expansion $30k$ for
$1\le k\le3\eta n_0$. Here are all changes to the estimates.

* Class sizes are $O(n_0)$, expansion sets have size at most
  $2n_0$, and there are $O(h^2)$ classes. All devices and blocks
  have sizes bounded independently of $h$. In the quotient of
  $P_*$ the maximum degree is $O(t_*)$, the edge count is
  $O(h^{22}\log h)$ and a two-step neighbourhood has size
  $O(t_*\log h)=o(n_0)$, using the tree ancestor bound for
  ordinary leaves. Each point has at most six path contacts.
  A path point sees $O(h^2 n_0/s+s)=o(n_0)$ points, since
  each incident path device uses only two contacts to it.
* For each link vertex only $O(h^2)$ contacts lie outside
  its own path class. Thus link exclusions across two $H$-sets
  using disjoint classes cost $o(n_0^2)$ pairs. Target exclusions
  cost $O(n_0t_*)$ counting from the target class. This leaves
  at least half the pairs eligible for large $h$.
* Into a bulk class the target restriction costs at most $t_*$
  partners per external point. Into a target class its target
  is exempt. In both cases at most four candidate points have
  link contacts, leaving $n_0-o(n_0)$ or more. Into a path
  class at least $\lfloor D/2\rfloor$ contracted points survive
  the link condition, leaving $n_0/(2M)-o(n_0)>\gamma n_0$
  eligible partners after all exclusions.
* At sampling probability $h^{-19}$, excluding any $30k$ points
  still leaves at least $k(\gamma n_0-30k)\ge k\gamma n_0/2$
  eligible pairs. The mean is at least $k\gamma h/2$.
  The probability of fewer than $k\gamma h/4$ sampled edges
  is at most $\exp(-k\gamma h/16)$, sufficient for the
  $\exp(O(k\log h))$ tests at size $k$. Both constants
  $\gamma,\eta$ are fixed as $h$ grows. The large-set means
  remain $\Omega(n_0h)$. The triangle deletion proof of
  Separation §3 uses the unchanged upper bounds above and
  loses $o(h)$ per star into each expansion set and $o(n_0h)$
  in total. This preserves both conclusions.

All fibres are independent. A triangle involving a lifted edge
would project to a triangle involving a selected edge. Hence
the selection preserves all earlier triangles and marking.
The added degree is still $O(h^3)$, and every planted witness
within a path class plus $Q$, or a target class plus its target,
is unaffected.

## 5. Every mixed safe set

Take the exterior part $I$ of any ambient-safe set. At
$|I|\le b-5$ even adding all six boundary points respects
$C=b+1$. Otherwise the projection of $I-Q$ has size at least
$(|I|-s)/3\ge4H$ and contains no selected edge. The large-set
property gives one dominant class with fewer than $H$ projected
outsiders. Indeed two disjoint collections of classes supplying
$H$ points each are impossible. If no class reaches $H$,
accumulating classes to reach $H$ uses fewer than $2H$ points.

For $j$ actual outsiders on the dominant class's expansion list,
their images number $k\ge j/3$ with $k<H$, so $k\le3\eta n_0$.
Thus they exclude at least $10j$ distinct members of its
expansion set. Each excluded contracted point means all three
leaves of a different block are missing, costing at least one
by (4).

* For a bulk class, count all of $I-Q$ outside it in $j$.
  We get $|I|\le n+s-9j=b-9j$, forcing $j=0$.
  Each chosen link vertex costs its own designated bulk point.
* For a path class, count the same way and apply (5) with the
  missing-block losses. Again $|I|\le b-9j$, so $j=0$.
  Each chosen link vertex of that shore excludes the three
  leaves of a distinct block of its type. Any opposite link
  vertex incurs the separate loss of at least two from the
  four cores.
* For a target class exempt its target from $j$ and write
  $k'=|I\cap Q|$. Each path point sees at least
  $\lfloor(b-t_*)/a\rfloor$ fillers there. Each filler sees
  six path points, so at least $10k'$ fillers are lost for
  large $h$. These losses may overlap those from the $j$
  outsiders. Thus $|I|\le b+j+k'-10\max(j,k')$, forcing
  $j=k'=0$. Each chosen link vertex excludes a different filler.

This gives $|I|\le b$ and pays for all selected link vertices.
At most one of $v_0,p$ occurs. Since $v_0$ extends the planted
tops independently on either sign, the safe cap is exactly
$C$ and $\alpha(J)=b$.

In particular the two trace conclusions of
[the original cap proof](README.md#5-the-cap-for-every-mixed-safe-set)
hold with **three leaves** as a unit in a path class. A unit
in a bulk class is one point and a unit in a target class is
one filler. An independent exterior trace of size $b-i$,
$0\le i\le2$, misses at most $i$ whole units in its dominant
class, by the losses above. A top uses its entire dominant
bulk class, a path point in the path case, at least one ordinary
leaf in the ordinary target case, or both designated points in
the designated target case. These conclusions apply separately
on each sign by bare preservation and triangle splitting.

## 6. All outside labels and all pairs of releases

Fix any orientation. The set

$$
           L_* = Q\cup((X_+\cup X_-)\cap Z)
$$

is bipartite and hits every top by §5. In particular each
designated pair has one member outside the two anchor rows.
This gives $\tau(Z\cup R)\le |L_*|=2s+2(n-2)=2m$.

Conversely let $L\subseteq Z\cup R$ be **any** bipartite
transversal of all tops. Put $D_L=L\cap B$, so $|D_L|\le2$.
In the path class of the chosen shore, each point of $D_L$
on the large cycle of a path device designates one of its two
path triggers. Designate the trigger which, if selected alone,
would use that point's parity in the full choice opposite its
contacts. This is a unique trigger since the two contact
parities differ. Call the set of designated triggers $S$.
In particular $|S|\le2$.

**Every $\xi\in Q-S$ belongs to $L$.** Otherwise choose $\xi$
alone from $Q$ and apply §3 in every block of this path class
to get full choices disjoint from $L$. In each path device
without an active trigger use §2 to avoid all cycle points in
$L$ while attaining its full budget. In each path device
triggered by $\xi$, take the whole parity opposite the contacts
of $\xi$. It misses $L$, since otherwise $\xi$ would belong
to $S$. This gives a top of size $b$ by (5), disjoint from
$L$, a contradiction.

Thus at least one of the three paths is intact in $L$. Every
target-class label sees both ends of an odd subpath of that
path. No such label can lie in $L$, even if released, since
it would complete an odd cycle. The single-leaf tops now force
all $2(n-4)$ ordinary points into $L$, and the designated tops
force one or more points from each of the four disjoint pairs.

Finally, each omitted path point requires a distinct label of
$D_L$ on a path device, outside $Q$ and both bulk classes.
Even two labels on one large cycle can account for at most
two omissions. Summing the disjoint contributions,

$$
 |L|\ge |Q\cap L|+|Q-L|+2(n-4)+4=2s+2n-4=2m .
$$

This proves the boxed equality. It allows any labels elsewhere
in the host. Since $2m>b$, an independent transversal is
impossible even after two releases. Section 1 now proves failure
of the direct graph for every permitted pair of deletions.

### Exact cost three

Use the units of §5. Each old class offers $\Omega(n)$ units
even if we restrict the chosen shore's path class to one leaf
type and avoid all link-attached target fillers and designated
bulk points. The candidate units have no prescribed edges
among them. To choose a fixed number per class independently,
the $O(h^2)$ earlier labels forbid $O(h^5)=o(n)$ candidates
through added edges. The same argument permits a second
independent selection disjoint from the first.

Take an independent row $L'$ of one such unit per class. Its
only points of $B$ are the three leaves of one block attached
to $a_0$ in the chosen shore's path class. Erase their three
memberships at $a_0$. Every top or near set containing one of
these leaves is dominated by that path class, so meets leaves
of many remaining blocks of both types. The anchors still hit
tops individually and near sets jointly. Take $Y=V=L'$,
$T=\varnothing$ and $U=W=K'$ where $K'$ consists of three
further units per class, independent and disjoint from $L'$.

All adjacent rows are disjoint. The row $L'$ hits every top
and $K'$ hits all independent sets of sizes $b,b-1,b-2$ by §5.
For an independent site set containing $u$ or $w$, this covers
even the four-site test. Among the other sites, each independent
pair uses an anchor or $L'$, the independent triples contain
$x,z$, and there is no independent four-set. Singles and the
empty set pass by $\alpha(J)=b$. This is the exact site test
and gives order $|F|+1$ preserving $J$ induced.

The same units also give all upper tests with zero erasures
as in [the earlier construction](README.md#7-sharpness-and-scope-of-the-failure).
Split $L_*$ between $V$ (even path positions and $X_+\cap Z$)
and $Y$ (the rest). Put in $U=W$ the two chosen-shore designated
points of $X_+$, two ordinary points of $X_-$ and two units
of every nonbulk class. In $T$ take a chosen-shore designated
point of $X_-$ and one further unit per nonbulk class. Choose
each row to be independent by the same greedy argument,
taking the prescribed designated points first. Then $U=W$
avoids $V$ and meets every top and near set, $T$ avoids
$Y\cup U$ and hits every top missed by $V$. The pair $yv$
uses $L_*$. The lower obstruction remains.

## 7. Every terminal signing and live route

The preceding construction uses a specified good signing.
For the stronger version, fix $d\ge0$ first. Apply
[the sender and live construction](README.md#8-live-routes-and-all-signings)
before the bare selection. Its inputs are the distant positive
and negative signal senders of
[Forced §1](../../DegreeThree/Forced.md) and a vertex-minimal
K₄-free edge-Ramsey graph for two triangles as in
[Live §1](../../Bipartite/Live.md).

All marked edges away from $v_0$ are still bounded in number
independently of $h$. Use private senders to a reference edge
forcing those signs up to simultaneous interchange, and add
$d$ disjoint copies of the minimal graph with edges outside
triangles discarded. The signal separation preserves all old
bare edges and puts each new clique meeting a private interior
inside its sender. Every new point sees at most one link vertex
per shore, and none sees $Q$ or a bulk point before separation.
Put all new vertices in one extra class with empty expansion
set and external list. Require them to expand into every old
class. This bounded class preserves the estimates of §4, cannot
dominate in §5 and is charged among outsiders in every case.
The ambient cap therefore holds without a signing of the intact
copies. All original top witnesses and their extensions by the
root remain safe.

Only bare edges connect the copies to the rest. The prescribed
signing extends through the senders. Thus every minimal
noncolourable marked witness is contained in an intact copy and
uses all its vertices. One live deletion there makes that copy
colourable. Every live route deletes one vertex per copy and
stops after exactly $d$ steps. In every good terminal signing
the senders survive and enforce the prescribed signs away from
the root up to interchange. The alternating cycle forces the
two opposite constant spoke colours. Either choice works.

Independent terminal traces are ambient-safe. High exterior
traces still avoid the extra class by §5. All witnesses used
in §6 avoid that class, so releases there cannot shorten the
required support. In the positive constructions use only the
old classes for choosing units. This proves the same exact edit
cost under all these quantifiers, including $d=0$ for the
every-signing version without live deletions.

## 8. Scope and reproduction

This is an existence proof for actual hosts, using the
probabilistic bare-edge selection. The finite checks below
do not generate those large graphs. The minimum of three
is for this family and the specified graph with deletions
only at the two anchors. The row $K'$ also meets every
independent $C$-set on the original whole signed side, since
the boundary contributes at most three by its retained
matching and $v_0p$. Thus a single new vertex with this
neighbourhood extends that side directly.

Whether three deletions always suffice remains open here.
There is a concrete limitation to reusing these cycles for
larger budgets. In the chosen shore's path class there are
$\Omega(n)$ large-cycle points with no trigger contact, for
example in its leaf blocks. Their prescribed neighbours in
$J[B]$ are just their two cycle neighbours. Outside that class
only $O(h^2)$ points belong to $B$, and their added edges
touch only $O(h^5)=o(n)$ points. Hence some large-cycle point
still has degree exactly two in $J[B]$. It and its two cycle
neighbours are exclusive, so three releases make its whole
closed neighbourhood available. This star hits every top and
has size at most $b+1$. In general a construction retaining
the size obstruction after three deletions would need minimum
degree at least three on the exclusive contacts in $J[B]$
when $m\ge4$. Indeed every neighbour in $B$ of an exclusive
contact is also exclusive by independence of the anchor rows.
A small transversal alone does not settle the other site tests.

This follow-up on `research/rr-02-resilient` starts from
`b12181d511ad2f6cf0fd398d184e2b2915a74de4`. The refreshed
`research/ramsey-relative-recurrence` tip remains
`abf2f98c4966e44b27619648dad3607abbbc4330`.
From the repository root with Python 3.10+ and assertions on,
run the original [controls](README.md#9-scope-and-checks) and
the new [two.py](two.py).

~~~sh
python3 -B RamseyRelative/Parallel/02-resilient/check.py
python3 -B RamseyRelative/Parallel/02-resilient/two.py
~~~

The new script checks (1) by independent-set recursion on all
forbidden subsets of even cycles of orders 4 through 16. It
generates the actual contact indices for all 100 inner decoys,
checks separation and parity switches, and compares all pairs
of their cell patterns. The opposite-parity tests quotient
the positions by sector and, inside the empty sector, by order.
They cover both orders, including $x=y$ in index notation.
The script checks (3), a reduced count for (4) with three slots
and two representatives per slot per pool, and the three-path
groups and release counts for paths of lengths 6, 8 and 10
in vertices. All inputs are fixed in the scripts.

Actual additional output with Python 3.12.16 follows.

~~~text
Cycle formula, forbidden subsets 87376
Cycle rank, decoys, distinct pairs 606000 100 4950
Opposite-parity erasure patterns including all five choices 550
Slots, labels, penalty cycles, block rank 3 3 7425 4499550003
Slots, labels, penalty cycles, block rank 128 160 10318400 6252950400128
Reduced block loss tests 32768
Path length, cycles, release multisets 6 138 38503
Path length, cycles, release multisets 8 255 130816
Path length, cycles, release multisets 10 408 334153
~~~

The two-erasure quantifiers, simultaneous witness selection,
mixed safe cap and live lift follow from the proofs above,
independently of these checks.
