# Restoring the deleted vertex after a failed spoke clause

**Both legs can be blocked everywhere.** For any fixed integer $k\ge1$
there are K₄-free hosts of arbitrarily large exact safe cap $C$ with
a genuine one-step live deletion $a$. After this deletion, in **every**
good terminal signing the alternating boundary has all four outside
minima equal to $2(C-3)$ and no independent outside transversal.
The full spoke formula has ten clauses, five of each sign. Every one
is removable, has both witnesses of [Joint §3](../../Traces/Joint.md)
and has **no usable centre**. Even simultaneous erasures and arbitrary
additions of old host edges cannot pay for $a$ within its original link.

There is a sharp distinction between two costs in these same examples.
For either original side, count changes on unordered pairs of old labels
only. In both upper bounds we retain **all** bare spokes at $a$.

| Allowed new neighbourhood of $a$ | Minimum old pair changes | What the construction preserves |
| --- | ---: | --- |
| Any subset of the original host neighbourhood | $k+1$ | The signed exterior $J$ stays induced. Delete $k$ old bare edges and add one old nonedge of the host. |
| One extra neighbour outside that neighbourhood allowed | 0 | The entire signed side stays induced. |

Even the first lower bound allows all other old pairs to change freely
and all original spokes to be omitted. It forces at least $k$ **old bare
losses** and an old host nonedge addition. This refines the distinction
in [Release](../../Traces/Release.md) between guard protection and
changing the new neighbourhood. The examples are positive comparisons
of order $N+1$, paying their entire debt. They give no lower bound on
the cost of an unrestricted comparison for a general host.

**A second live family admits the spoke repair itself.** In §7 the
minimum with original neighbours only is $\lambda+2$ old changes
on either side of a specified signing, for arbitrary $\lambda\ge0$.
For $\lambda=0$ erase one clause edge and add one usable leg.
For $\lambda>0$ first clear $\lambda$ blocking paths at that leg.
These changes all use host pairs. The proof gives an exact simultaneous
cost for every assignment covering the opposite link edges.

## 1. The single clause theorem

Let $G$ on $F\sqcup\{a\}$ have no K₄ and no safe set larger than $C$.
A safe set has neither a triangle nor an edge bare in $G$ (an edge in
no triangle). Keep the marking of $G$. Sign the marked edges in $F$
so every surviving triangle is split. Each $H_i$ keeps the bare edges
and marked edges of sign $i$, so it is triangle-free and each of its
independent sets is safe. Write $N=|F|$. At $a$ the bare neighbours
$B$ are isolated in the host link and its other vertices $M$ are the
marked neighbours. The link is triangle-free. Every link edge is
marked via $a$.

Fix $i$ and put $H=H_i$, $\bar H=H_{1-i}$. On $M$ let $U$ be
the vertices assigned sign $i$. The clauses forbid both endpoints
in $U$ on an $H$ edge and require an endpoint in $U$ on a $\bar H$
edge. Suppose the **full** formula is unsatisfiable but removing
the clause $e=xy$ of $H$ makes it satisfiable. Take any solution
after that removal. Necessarily $x,y\in U$, $H[U]$ has just $e$
and $U$ covers all opposite link edges. A minimal unsatisfiable
subformula would give no control over clauses left out of it.

**Erase $e$ and join $a$ to $W=B\cup U$.** This graph is triangle-free.
The only possible new triangle uses $a$, and $W$ is independent after
the erasure. The independent sets containing $a$ are exactly
$\{a\}\cup S$ for $S$ independent in the **original** $H[F-W]$.
No erased edge is available on those labels. In fact these sets are
safe in $G$. The only new host triangle could use an edge of the
link on $M-U$, but all opposite edges are hit and $S$ avoids the
chosen edges. Thus none exceeds $C$.

On the old labels the only newly independent sets have the form
$$
  \{x,y\}\cup I,\qquad
  I\text{ independent in }H[R],\qquad
  R=F-(N_H[x]\cup N_H[y]).
$$
This is exact by inspection of the sole erasure. Since $I+x$ is
independent in $H$, the only overshoots have size $C+1$, with
$|I|=C-1$. Call this family of $I$ the residual family.

**Paired test.** On $\bar H$ keep every old edge and try
$\bar W=B\cup(M-U)$. This is independent. Failure is equivalent to
an independent $C$-set $S$ of $\bar H$ avoiding $\bar W$.
Then $S+a$ fails safety and must use a link edge in $S\cap U$.
The only possible host edge there is $xy$, so it occurs and is unique.
In particular one such $S$ is necessary for *each* assignment that
fails this test. The mere presence of an opposite maximum containing
$xy$ would not check avoidance. We need only one successful side.

## 2. Opposite centres, exact leg test and a further repair

Put $D_e=N_{\bar H}(x)\cap N_{\bar H}(y)$. Every $z\in D_e$ lies
outside the whole link of $a$ by K₄-freeness and both legs are marked
in the opposite sign. In particular $D_e\subseteq R$. The centres
are pairwise nonadjacent even in $G$, again by K₄-freeness at $xy$.
For every residual $I$, $\{x,y\}\cup I$ has no bare edge and exceeds
the safe cap. It contains a triangle, which must use an $H$ edge by
splitting, necessarily $xy$. Both other legs are opposite. Thus
$I\cap D_e\ne\varnothing$. This uses safety on the **original**
host and the explicit list of edges in the set.

A leg $uz$ with $u\in\{x,y\}$ is legal exactly when $u,z$ have
no common neighbour in $H-e$. The new vertex cannot be a common
neighbour since $z\notin W$. Call a centre usable if at least one
leg is legal. Add one legal leg at every usable centre. No triangle
uses one addition by legality, two at a common endpoint by independence
of the centres, or three because the additions are bipartite.
There is no second addition at one centre. This move succeeds **if and
only if** the usable centres meet every residual $I$. Each old
overshoot already contains both endpoints, so the choice of leg at
a hit is immaterial. Even taking both legs when possible would not
improve coverage. A missed $I$ is a genuine obstruction to
this move and contains at least one centre blocked on both legs.

**A necessary blockage in every live case.** If *all* centres are
usable then even a full good signing extends after recolouring old
edges. Move $xy$ to the opposite side and the chosen legs to $H$.
The opposite side loses a leg at every common neighbour of $x,y$,
so adding $xy$ there makes no triangle. Its new neighbourhood
$\bar W$ remains independent since it avoids both endpoints.
The chosen side is triangle-free as just proved. Thus for a
noncolourable host every removable clause has some blocked centre.
The usable centres alone can still hit every residual set (§7).

**Clearing one endpoint.** For $z\in D_e$ put
$Q_x=N_H(x)\cap N_H(z)$. Erase $xy$ and all $xq$ for $q\in Q_x$,
add $xz$ and attach $a$ to $W$. The resulting graph has independence at most $C$
if and only if every independent $C$-set of $H-x$ meets
$(N_H(x)-(Q_x\cup\{y\}))\cup\{z\}$. Indeed this is the new
old-label row at $x$. It is independent and misses $W-\{x\}$.
Sets using $a$ avoid $x$ and still pass, and among old sets
only those through $x$ can grow. This checks the new traces made
possible by clearing the leg.

Here is a sufficient test without those extra trace lists.
Suppose $D_e=\{z\}$ and for every $q\in Q_x$ the edge $xq$
has **no** common neighbour in $\bar H$. The move succeeds.
Indeed an oversized old set must contain $x$ and omit $z$. All
erased edges are marked, and
$Q_x\cup\{y\}\subseteq N_G(x)\cap N_G(z)$ is host-independent.
A forced triangle uses exactly one erased edge and two opposite legs.
For $xy$ this requires $z$ and for $xq$ it contradicts the test.
Thus even a doubly blocked singleton can be repaired unless each
endpoint has a blocker whose incident erased edge has its own opposite
centre. Under this stronger sufficient test the recolouring extends
too. The newly opposite edges form a star, and its ends other than
$x$ are host-independent. All touch $x$, outside $\bar W$. This last test is mainly useful for a
fixed signing of a colourable host. The exact row test also applies to
noncolourable hosts. No minimality, saturation or assumption on $p$ enters §§1–3.

## 3. Simultaneous erasures

For any $U\subseteq M$ covering the opposite link edges, erase
$L=E(H[U])$ and attach $a$ to $B\cup U$. The same proof caps all
sets containing $a$. Enumerate **all** independent $(C+1)$-sets $S$
of $H-L$. Larger sets are detected by their subsets. Each $S$ has
a triangle in $G$, and that triangle has just one chosen edge
$uv\in L$ and two opposite legs to a centre outside the link.
Indeed two chosen edges would put all three vertices in $U$.

At $uv\in L$ take candidate legs $uz,vz$ for every
$z\in N_{\bar H}(u)\cap N_{\bar H}(v)$. Test each distinct leg
in $H-L$. With a Boolean variable for each legal leg the exact
remaining conditions for this move are

* for each $S$, use at least one leg with both ends in $S$,
* forbid using $uz,uz'$ together when $zz'\in H-L$.

These conditions allow a leg to hit $S$ without the rest of its
triangle in $S$. They are sufficient because every leg runs from
$U$ to outside the link, $U$ is now independent, and $a$ sees no
centre. They are necessary by the surviving sets and triangles.
When $L$ is a matching there are no conflicts, by K₄-freeness at
each erased edge. For the smallest overlapping pair $xy,xv$, use
all legal legs at $y,v$ first. Only the remaining $x$ legs need
an independent choice covering the still missed sets. In particular
one cannot just take the union of the single-erasure lists.

If $U$ need not cover all opposite edges, additionally test that it
hits every independent $C$-set of $H$ missing $B$, as in
[07 §5](https://github.com/Drefetr/open-math-agents/blob/e077088376417b29c0a609f8863c92d523abf7b3/RamseyRelative/Parallel/07-blocked/README.md#5-using-the-one-deleted-vertex).
For the stated leg moves this is exact since those sets avoiding $U$
can use neither an erased edge nor a new leg. Sections 4–6 give
simultaneous failures even allowing *every* batch size.

## 4. A fixed obstruction with actual triangle witnesses

### Link and forcing

Use two pentagons meeting at vertex 0 only, in cyclic orders
$(0,1,2,3,4)$ and $(0,5,6,7,8)$. In those orders starting at 0
give the edges signs $01010$ and $10101$. Join $a$ to all nine
vertices. These are exactly $M$. In the first pentagon, assigning
0 the sign 0 propagates the opposite sign across each successive edge
and fails on closing. In the second the same holds starting with 1.
Removing any clause leaves a path in the damaged pentagon. Choose
the shared spoke as forced by the intact pentagon, alternate the
other four spokes there (walk along the first four edges alternating
from the shared spoke, so the last equal pair avoids the last edge
colour), and properly two-colour the path from the shared vertex.
This proves full unsatisfiability and all ten individual removals.

For each edge $e=xy$ of colour $i$ put in a private $z_e$ seeing
$x,y$ by colour $1-i$. For each $u=x,y$ put in a private $q_{eu}$
seeing just $u,z_e$ by colour $i$. These triangles are split.
There is no K₄ since the cone link is triangle-free and each
successive addition has only two earlier neighbours.

To get an actual noncolourable core, use the distant positive and
negative senders proved in [Forced §1](../../DegreeThree/Forced.md).
The input is a K₄-free graph imposing equality or inequality between
two signal edges at endpoint distance at least four, both allowed
assignments extendible. Attach a separate sender from each of the
ten link edges to one fresh reference edge to force its sign up to
global inversion. Senders have private interiors. A clique involving
a private vertex lies in its sender, since the only old neighbours
it can see are on a single signal. Thus no mixed triangle or K₄
is introduced. These attachments avoid $a$. Fix an extension of the
displayed signing off $a$.

Account also for centres created by the senders. For **every**
additional common neighbour $z\ne a$ of a link edge having both legs
opposite in this extension, add the two private blockers exactly as
for $z_e$. Force the signs of both legs at **all** common neighbours
other than $a$, including mixed ones, and of all private blocker
edges, by a second round of private senders to the reference. Each
new signal on the core has at most one endpoint in $M$ and is
disjoint from the reference by the first separation. This round
cannot create a further common neighbour of a link edge. No blocker
itself sees two link points. All enforced signs extend simultaneously
off $a$. Delete any core edges in no triangle. This affects no
triangle constraint or signal. Call the resulting fixed graph $D$.

The link of $a$ in $D$ is unchanged. The graph $D-a$ is colourable
and $D$ is not, since an extension would solve the ten clauses.
In every good signing after deletion both legs of **every** opposite
centre are blocked by two-edge paths on the chosen side. Those
paths survive deletion of *all* link edges. In what follows we only
add bare contacts to this graph.

### Selector and the two traces

Let $q=|D|$ and let $t_0$ be its number of triangles. Use the
triangle selector of [Release](../../Traces/Release.md) without
its auxiliary pairs. Make a marker $p_u$ adjacent to each $u\in D$,
and a leaf $y_T$ for every triangle $T$ adjacent to the three markers
indexed by $T$. Take a full binary tree on these leaves. At each
internal node put an adjacent pair, its two members seeing respectively
the leaves of the two child subtrees. There are no other new edges.
The added edges are bare since mates have disjoint leaf sets and
each marker sees just one core point and otherwise leaves.
Write $X$ for this graph and
$$
                  c=q+t_0-1 .
$$
Any selection respecting the pair and leaf edges takes at most
$t_0-1+\mathbf1_{\text{some leaf}}$ tree vertices. With $j>0$
leaves selected exactly $j-1$ branching nodes have both children
represented (suppress unary nodes in the spanned tree). Each such
pair is lost. With a leaf $y_T$ selected, its three markers are
unavailable, and safety forbids taking all of $T$. At least one
of the $q$ vertex-marker pairs is therefore empty. This proves
the safe cap $c$, attained by all markers and one per internal pair.

For a triangle $T$, write $L(T)$ for the leaf $y_T$, one compatible
member per internal pair, and all markers outside $T$. It has size
$c-2$. The only edges on $L(T)\cup T$ are the three edges of $T$.
Thus on the same labels and for each $e=xy$ of sign $i$ we have

* $L(xyz_e)\cup\{x,y,z_e\}$ of size $c+1$ with sole side-$i$ edge $e$,
* $L(axy)\cup\{x,y\}$ of size $c$ independent on the opposite side,
  avoiding the bare contacts of $a$ and having just $x,y$ in the link.

Here and below a triple denotes the triangle on those labels.
The second witness misses the opposite proposed neighbourhood for
**every** corresponding clause assignment. The first survives after
erasing $e$, even if all other link edges are also erased. With
no erasure, a side using only host spokes must cover every opposite
edge by the second witnesses and avoid selecting both ends of every
own edge by triangle-freeness. This would solve the formula.

More strongly, a triangle-free graph on $X$ using only host pairs
must miss all of some core triangle $T$. Colour $E(D)$ by membership
in the graph and use noncolourability of $D$. Then $L(T)\cup T$
is independent of size $c+1$. We will keep this argument valid in
a much larger graph, even under a budget of old bare deletions.

## 5. Embedding at four-way saturation

Here we use the **unprotected** path and target construction of
[Components/Obstruction §§2–5](../../Components/Obstruction.md)
and its [bare separation lemma](../../Components/Separation.md).
We give the modifications before sampling and check the estimates.
Fix $k$ first, and then take $h$ sufficiently large. Set
$$
 n=h^{20},\qquad s=h^4,\qquad t=h^{18},\qquad
 b=n+s,\qquad C=b+1,\qquad m=C-3 .
$$
The boundary consists of the root $r$, its sole bare neighbour $p$
and four marked link neighbours. Write $P$ for the other terminal
labels, $J=H_i[P]$ on each sign, and $A_w=N_{H_i}(w)\cap P$.
Outside a shore means in $P$ minus the union of its two rows $A_w$.
Tops, nears and lower traces are all independent sets in $J$ of
sizes $b,b-1,m$, respectively.
Choose one link site $\ell$. The two shores of two sites have the
alternating matching colours and opposite constant root spoke colours.
As in [Components/Live](../../Components/Live.md), force the marked
edges of the two original 40-point cores and the link away from $r$
by distant senders to a **separate** reference. These attachments
avoid $p,r$. Their new vertices go into a small extra class below.
Thus every terminal signing has the required alternating link and
the forcing tops of the original construction, up to colour inversion.
No prescribed edge or triangle joins the two systems of senders.

Recall the original exterior classes. There is a bare path $Q$ on
$2s$ points outside the sampling set, two bulk classes $X_\pm$ of
size $n$ with one distinct designated neighbour of each link site
in each, two path-forcing classes and the target classes. The
path-forcing classes have the imported 40-point cores, bare pairs
for path nonedges and single fillers split between the two anchors
on their own shore. Their bound with $j$ path points is
$b-1+j-\binom j2$, less any missing fillers and core loss.
An ordinary target class uses a tree on at most $t$ ordinary bulk
points. A designated target class uses a pair of designated points
from different shores in one bulk. Each class together with its
target contributes at most $b$, losing a unit per missing filler.
Their fillers have cyclic path contacts
$$
                  2j,\quad 2((j+1)\bmod s)+1 .
$$
These disjoint pairs of nonadjacent points have odd path distance.
We keep all those prescriptions and target exemptions.

### New classes and guards

Add a class $W_0$ containing the entire $X$ of §4, **including $a$**,
and $b-1-c$ new independent fillers. Give each filler the same
cyclic path contacts, cycling through the displayed pairs. Give
each of the three link sites other than $\ell$ a different filler
as a bare neighbour. Reserve an unassigned filler $f$. The fillers
miss $X$ and the two boundary labels $p,\ell$. Before guarding,
$W_0$ contributes at most $b-1$ to a safe set and every missed
filler subtracts one.

In a single small class put the boundary sender vertices and reference,
$h^6$ new vertices each adjacent just to $a$, and the following
guards. Their purpose is to protect **every old nonedge** within
$$
                 Y=(W_0-\{a\})\cup\{p,\ell\}.
$$
Write $Y_0=(X-\{a\})\cup\{p,\ell\}$. Partition the fillers into
nonempty packets of size at most $t$, with $\{f\}$ a packet and
$O(h^2)$ packets in total. To each row below give $k$ private
guards, each adjacent to precisely that row at this stage.

1. Every two-element nonedge of $Y_0$.
2. Each packet together with each single member of $Y_0$.
3. Each packet alone and every union of two distinct packets.

These rows are independent **in the host**. No guard sees $a$ at this stage.
The only guards seeing both $\ell,f$ are the $k$ for that pair.
All new contacts just described are bare. In particular $p$ is
no leaf. The root has gained no contact. Every point in the
sampling set still sees at most one site per shore. In the case
of guards only $\ell$ can be such a site.

### Check of the separation input

Use the same sampling set as in Components, enlarged by both new
classes, so that even $a$ is sampled. Use all fillers of $W_0$ as
its destination and all points external to it in the sampling set
as its source list. The small class has empty lists. New points are
external sources for every old class. Select eligible pairs as before
across classes only, excluding common prescribed neighbours anywhere.
Also **forbid a sampled edge from $f$ to any prescribed neighbour
of $\ell$ or $a$**. Since $\ell$ is outside sampling,
this rules out any further common neighbour of $\ell,f$. For $a,f$
we also exclude coincidences involving a sampled edge at $a$ below.

* The small class has $O_k(h^6+h^4)$ vertices. The packet guards use
  $O_k(h^4t)=O_k(h^{22})$ prescribed incidences. Maximum prescribed
  degree **inside** the sampling set stays $O_k(t)$, including
  $O_k(h^2)$ packet incidences per filler or fixed old label,
  $O_k(t)$ per guard and $h^6+O_k(1)$ contacts at $a$.
* The original exclusions by neighbours in one or two steps remain
  $o(n)$ per point **across classes**, apart from the separate
  boundary check. Indeed the new potentially large two-step sets
  through guards from $W_0$ return to $W_0$ or the boundary.
  From a guard through $W_0$ one reaches only other small-class
  points, the fixed selector and the path or boundary. The $h^6$
  leaves at $a$ give only $o(n)$ exceptions. Each vertex still
  has at most two path contacts and each path point gains
  $O(n/s)=o(n)$ neighbours. No new point has a target exemption.
* There are only $O_k(h^2)$ new contacts to $p$ or the four sites.
  As in the original construction the common-boundary exclusions
  between disjoint collections of classes are $o(n^2)$ pairs on
  two sets of size $\lceil n/1000\rceil$. The extra ban at $f$
  costs at most $O_k(n)$ pairs there. Thus at least half the
  pairs are eligible. Every class with required sources has
  $n+o(n)$ destination points before exclusions. A common
  link site can exclude at most half up to rounding in a path
  class and $O(1)$ elsewhere. For the special source $f$ the
  ban acts as one link contact to $\ell$ (it had none), plus
  $o(n)$ further exclusions. For other sources it costs at most
  one partner. At least $n/3$ remain.
* In the independent sampling at probability $h^{-19}$, the chance
  of two sampled edges to a common neighbour of $a,f$ is at most
  $O_k(h^{22}h^{-38})=o(1)$. For a prescribed neighbour of $f$
  gaining an edge to $a$, there are just $O_k(h^2)$ guards and
  two unsampled path points, so this costs $O_k(h^2h^{-19})=o(1)$.
  There is no prescribed common neighbour of $a,f$. The other
  mixed direction is covered by the ban. These extra exclusions
  hold jointly with the high probability events in Separation,
  and persist after triangle deletion.

Apply that lemma. The new edges are bare, have maximum added degree
$O_k(h^3)$, separate large sets and expand small sets by a factor
of ten into each required destination. In particular $a,f$ have
no common neighbour, and $\ell,f$ have just the $k$ specified
guards. The selector, its witnesses and all old forcing tops are
undisturbed. No new bare neighbour of $a$ lies in $W_0$ or at
$p,\ell$, so the opposite witnesses still avoid all bare spokes.

### Cap and saturation

Consider the exterior part $I$ of a safe set, counting $a$ here if
present. If $|I|\le b-5$, all six boundary points still fit. Otherwise
the path contributes at most $s$, and separation puts all but fewer
than $\lceil n/1000\rceil$ of $I-Q$ in one dominant class. The small
class cannot dominate. For an original dominant class the estimates
of [Components §4](../../Components/Obstruction.md#4-safe-cap-and-classification-of-high-exterior-traces)
apply unchanged. Each external point off the path other than the
exempt target costs ten destination points collectively. Thus for
$j$ such points the bulk and path bounds are $b-9j$. In a target
class with $u$ path points, path contacts cost at least $10u$ fillers,
possibly overlapping the other losses, giving $b-8\max(j,u)$.
So there are no extra points in these high sets. Each chosen link
site is paid by its own designation, filler or core loss as in the
original proof, and at most one of $r,p$ can occur.

For $W_0$ dominant count all external off-path points in $j$.
Each path point sees at least $\lfloor(b-1-c)/s\rfloor$ of its
fillers, each filler only two path points. Thus
$$
 |I|\le b-1+j+u-10\max(j,u)\le b-1-8\max(j,u).
$$
Again $j=u=0$. Each selected site other than $\ell$ among the
four link vertices costs its own filler. The free site $\ell$
and at most one of $p,r$ fit in the two remaining places. This
gives the ambient cap $C$ in all cases. Old path tops with $r$
give equality.

In the terminal exterior $P$ every independent set on either sign
is safe. The case $W_0$ cannot supply a top. Hence the original
classification of all tops still holds. For clarity, outside either
shore's two signed rows take $Q$ and the two bulk classes minus
that shore's two designated labels per class. This is bipartite
with size $2s+2(n-2)=2m$. It meets every top by the bulk, path
or target classification. Conversely each path point is the sole
outside point of a planted top for that shore. A bipartite outside
transversal therefore contains the path and cannot contain a member
of an old target class, by its odd-distance path contacts. The
single ordinary target tops force each ordinary bulk label and the
designated pair tops force the outside member of each pair. All
these tops use the original labels and their original anchor
incidences. This proves saturation for both shores of both signs.
There is no independent outside transversal since $2m>b$.
The original top and joint near tests follow from safe insertion
as in [Split](../../Alternating/Split.md). No independence is
transported from one sign to the other.

### Actual live step

All triangles are in the fixed marked systems. The system containing
the boundary is colourable and separate in triangles from $D$.
Every minimal noncolourable marked witness is in $D$ and contains
$a$, since $D-a$ is colourable. Deleting $a$ makes the entire
remainder colourable. In particular $a$ is live. It even wins the
initial maximum-payment trial of
[Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean).
Up to constants the two maximisations compare $2d_m+4d_b$ and
$3d_m+2d_b$ on live points, with marked degree into the live support
and bare degree into the remainder before the pick. All live marked
degrees are bounded, and all other live bare degrees are $O_k(h^3)$
by the guard and sampling bounds. The $h^6$ bare contacts at $a$
give strict superiority for both. Thus this is a genuine adaptive
one-deletion example, no tie required. We claim every signing after
this deletion, without quantifying over rules choosing arbitrary
other live vertices.

## 6. Lifting the witnesses and proving the exact price

For every witness of §4 add all $b-1-c$ fillers of $W_0$ and the
two points $p,\ell$. This adds exactly $C-c$ labels without internal
or cross edges to the witness. Thus the two sets have sizes $C+1$
and $C$ respectively. In the first remove $x,y$ to get an actual
residual $I$ containing $z_e$. The second avoids $B$ and still
traces exactly $x,y$ on $M$. Every opposite centre is blocked,
including at the sender edges, with the blocking paths intact
after any simultaneous link erasure. In fact the argument using
$L(T)\cup T$ for a missed triangle works with *any* old host-edge
changes and host spokes.

**Lower bound with arbitrary old additions.** Suppose the restored
vertex uses only original neighbours, with arbitrary omissions, and
a triangle-free graph on $F+a$ loses fewer than $k$ old bare edges.
Every nonedge in $Y$ has $k$ distinct two-edge paths through guards
using old bare edges. For each pair these paths are edge-disjoint.
A surviving path bars the new edge. Consequently on $Y+a$ the graph
uses only host pairs. By noncolourability of $D$ some triangle $T$
is missed entirely. Its selector witness extended by the fillers and
$p,\ell$ has size $C+1$, impossible. The same argument always
requires an old nonhost addition within $Y$ even with unlimited
deletions. This proves the two independent necessities.

**Matching upper bounds.** On either sign try either of these graphs.

1. Join $a$ to $B$ only. Delete the $k$ old edges from $\ell$ to
   the guards of $\{\ell,f\}$ and add $\ell f$.
2. Keep the entire old side and join $a$ to $B\cup\{f\}$.

The old-edge deletion in option 1 destroys every common neighbour
of $\ell,f$. Neither endpoint belongs to $B$. In option 2 the
lack of a common neighbour of $a,f$ in the host suffices. Bare
spokes have independent other ends, so both graphs are triangle-free.
Only the first changes old pairs and every change there touches a
boundary site. In particular $J$ is unchanged in both.

Here is a direct cap check in the output graphs. Every selected
separation edge remains, even those at $a$. All path contacts and
all original class bounds still apply to independent sets on their
labels by the original signing. On $X-a$ independence is at most
$c$, so on $X$ it is at most $c+1$. This last bound also follows
just from the marker pairs and the tree. In an independent set use
the same dominant-class argument as in §5. In original classes
nothing changes in the counting proof. In $W_0$ the bound increases
by at most one to $b-8\max(j,u)$, so in the high range $j=u=0$.
All three other link sites still pay their own distinct fillers.
To exceed $C$, equality in the $c+1$ bound is necessary, as are
$\ell$, one of $p,r$, and **every** filler other than the ones
paying for selected sites. In particular $f$ is necessary, and
so is $a$ to exceed $c$ on $X$. The edge $\ell f$ in option 1 or
$af$ in option 2 excludes this. This proof does not treat a
rewired independent set as ambient-safe.

There is also an upper bound keeping the assignment of §1 literally.
In option 1 attach $a$ to $B\cup U$ and erase $E(H[U])$ as well.
The same proof works for **any** $U\subseteq M$ since the marker
and tree bound $c+1$ still holds. Here $X-a$ might itself exceed
$c$, but $\ell f$ alone still prevents the overshoot. For one
removable clause the exact cost with that fixed neighbourhood is
$k+2$ old changes. The extra marked erasure is
forced by the triangle at $a$. More generally the cost is exactly
$k+1+|E(H[U])|$ for that neighbourhood, counting all forced
marked erasures separately from the old bare losses. Such a
nonempty erasure set changes $J$, since $M\subseteq P$ here.

## 7. A live family where clearing the legs is optimal

The previous family puts a leaf on every core triangle. We can force
a precise cost for the proposed operation by changing
which triangles have leaves. Fix an integer $\lambda\ge0$.
In the following version both signs of one specified terminal signing
have these properties under four-way saturation.

* With $a$ confined to its original host neighbours, the minimum
  number of changed old pairs is exactly $\lambda+2$.
* For **every** $U$ covering the opposite link edges, the exact
  minimum with neighbourhood $B\cup U$ is
  $(\lambda+2)|E(H[U])|$. It is attained by one paid leg per
  erased edge. This changes $J$ but uses only host edges.
* At $\lambda=0$ a single leg suffices despite the necessary
  blockage in §2. At positive $\lambda$ even that leg starts
  blocked. In both cases erasure alone fails on every removable
  clause and the opposite maximum is present.

### Changes to the construction

Keep the two pentagons, $a$ and the first round of senders on the
link edges, so $D$ is still noncolourable and $D-a$ colourable.
For each link edge $e=xy$ of sign $i$ give its designated $z_e$
exactly $\lambda$ private blockers **per leg** in place of one,
each with the two incident edges of sign $i$. Also put $\lambda$
more private common neighbours of $x,y$ with no blockers, called
copies. The legs of $z_e$ and the copies have sign $1-i$.
Do not use the second round of senders or block any other centres.
Choose the indicated signing off $a$, extending across the first
senders. Thus $z_e$ sees only $x,y$ and its own blockers in the
core. Attach selector leaves **only** for the twenty triangles
$$
                 axy,\qquad xyz_e\qquad(e=xy).
$$
Use $t_0=20$ in the selector count. The safe cap proof and both
witnesses of §4 still apply. The argument from an arbitrary missed
core triangle no longer applies. Make the lift of §5 with
$k=5(\lambda+2)$ guards per row. All changes before the lift have
fixed size, so the cap, saturation, live trial and witness calculations
are unchanged. The following simple selector fact replaces the
missed-triangle argument.

If an output keeps all non-core selector edges, including the
marker–leaf incidences, and retains at least one edge on **each
listed triangle**, its independence on $X$ is at most $c$. Indeed any selection of size $c+1$ must take a leaf
and fill every vertex-marker pair. At that leaf all three core
vertices would have to be selected.

### Upper and lower counts

Given a cover $U$, attach $a$ to $B\cup U$. For each $e=xy$ in
$L=E(H[U])$, erase $e$, choose either endpoint $x$, erase its
$\lambda$ edges to the private blockers of $xz_e$, and insert
$xz_e$. Those blockers were the only possible common neighbours
on this sign. In fact a common host neighbour would make a
triangle, so neither the bare lift nor the selector can add one,
and $y$ misses $z_e$ on this sign. The centres for distinct
edges are independent and $a$ misses them. All additions are
simultaneously triangle-free. The $axy$ triangles are covered by
a retained edge or a spoke since $U$ covers the opposite edges.
The $xyz_e$ triangles are covered by the original edge, opposite
legs on the chosen side, or the inserted leg. The selector fact
gives cap $c$ on $X$. The separation and boundary count of §5
now gives cap $C$ on the output, since it retains every separation
edge and all original classes. There are five chosen link edges
before erasure, so the cost is at most $k$.

For the lower bound consider any comparison with only original
neighbours allowed at $a$ and cost below $k$. On $Y+a$ it uses
only host pairs by the guards. Write $U$ for its actual neighbours
in $M$, even if it drops bare spokes. Each $e=xy\in E(H[U])$
must disappear. Its lifted $xyz_e$ witness then requires at least
one of $xz_e,yz_e$ to be added, since there are no other host
pairs within the witness. That leg forces at least $\lambda$
deletions, one on each distinct two-edge path through its blockers.
These charges use disjoint pairs across erased link edges, even at
a shared endpoint. Thus the lower bound matches the displayed
cost for every cover, also when that cost is $k$.

If $U$ misses an opposite edge $xy$, its lifted $axy$ witness of
size $C+1$ including $a$ instead forces adding $xy$. The $\lambda+1$
old paths via $z_e$ and its copies each force a distinct deletion. Thus this
case too costs at least $\lambda+2$. Some clause must fail by unsatisfiability,
and a one-clause assignment attains $\lambda+2$. This proves the
unrestricted minimum within the original neighbourhood. It counts
changes from the **specified** side. No forcing of all private
signs in all terminal signings is used. As in §6, allowing $af$
instead pays the step with every old edge fixed.

## 8. Scope and reproduction

In general §§1–3 modify the old side whenever $e$ is erased.
They preserve the signed exterior induced exactly when no changed
old pair is internal to $P$. An unchanged-side extension by one
vertex is equivalent to an independent transversal of the old
independent $C$-sets, by taking its neighbourhood. This is a
different question from the outside transversals of exterior tops
or the two spoke assignments. See also [Blocker](../../Traces/Blocker.md).
Both live families admit such an extension. Whether an arbitrary
comparison is always possible under the question's assumptions
remains open here. No argument iterates a comparison as though
it were an original signed side. A longer walk of debt $d$ needs
order $N+d$ at the cap, and another signing or route can suffice.

### Paper proof, finite evidence and Lean status

Sections 1–7 are mathematical proofs. Existence for the live families
uses the cited distant senders, the original Components construction
and its probabilistic separation proof. The finite checks do not
instantiate those large hosts. No Lean verification of these results
is claimed. There are no new axioms, endpoint edits or solver inputs.

Run from the repository root with Python 3.10 or later and assertions
enabled. The recorded run used Python 3.12.16.

```sh
set -eu
here=RamseyRelative/Parallel/19-spoke
out=$(mktemp)
python3 -B "$here/check.py" > "$out"
diff -u "$here/Checks.txt" "$out"
rm "$out"
```

[inputs.json](inputs.json) lists the ordered edges, signs, blocker
choices, packet partition and parameters. [check.py](check.py)
constructs the labelled graphs without senders or outer classes.
These **colourable controls** have the specified failed terminal
signing. An alternative good colouring of each full core is checked.
The script reconstructs triangles and marks, tests K₄-freeness and
the two witnesses for each clause, and checks triangle-freeness
of the actual edited graphs. For the cap test all output graphs
in the replay retain the selector edges and use only host pairs.
A missed listed triangle gives the explicit set $L(T)\cup T$.
Otherwise the selector bound of §7 applies. Thus no independent-set
solver or assumption of safety after an edit is needed.

[Checks.txt](Checks.txt) records both complete witness sets for edge
0, the first assignment per removed clause and the following counts.

* The 198-vertex control has cap 79. For each sign 135 of the
  512 choices cover the opposite edges. There are five single-failure
  assignments per clause. Among the 56 covers erasing two edges,
  41 give a matching and 15 overlap. No batch passes by just
  inserting legal legs. All 50 one-endpoint clearing moves per
  sign at a single failure succeed.
* In the 148-vertex control of cap 59 each designated centre has
  one free leg. All 135 covers per sign now pass with the legs.
  A separate guard count checks every one of 20,631 old nonedges
  of the indicated packet example with $k=1,2,5$.
* For $\lambda=0,1,3$ the selective version checks both signs
  and every choice of endpoints across all 135 covers. This gives
  $50+224+336+176+32=818$ successful choices per sign and parameter
  with exactly the predicted costs. The script also checks the copy
  paths for missed opposite edges. The price lower bounds against
  arbitrary rewiring in the live families are paper arguments.

### Provenance

Fork [Drefetr/open-math-agents](https://github.com/Drefetr/open-math-agents).
The refreshed `research/rr-12-synthesis` HEAD was
[c2abbfcc9dec9371162213c0e5f47e5d15284953](https://github.com/Drefetr/open-math-agents/commit/c2abbfcc9dec9371162213c0e5f47e5d15284953),
identical to the reference. There were no intervening changes.
Direct Git transport failed TLS verification. The GitHub connector
created `research/rr-19-spoke` at that exact base after an absence
check. The local isolated source snapshot used the synthesis files
at that commit. Pinned reports were read separately and checked
against [Sources.json](../12-synthesis/Sources.json).

* [07-blocked §5](https://github.com/Drefetr/open-math-agents/blob/e077088376417b29c0a609f8863c92d523abf7b3/RamseyRelative/Parallel/07-blocked/README.md)
  supplies the simultaneous erasure setting.
* [04-signed §§1–3](https://github.com/Drefetr/open-math-agents/blob/457aa059d64c43eae3a9a307f44d8ac6e2f67cdc/RamseyRelative/Parallel/04-signed/README.md)
  distinguishes opposite witnesses from independence transfer.
  The present argument needs none of its singleton or empty-row
  hypotheses. The comparison targets are those of the
  [synthesis](../12-synthesis/README.md) and
  [Seven §1](../../Private/Seven.md).

All work on the branch is confined to `RamseyRelative/Parallel/19-spoke/`.
