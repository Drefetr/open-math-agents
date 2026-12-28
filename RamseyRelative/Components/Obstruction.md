# Both parts forced to the lower rank on all four orientations

**Theorem.** There are genuine K₄-free signed hosts with the
one-bare alternating root on which the following hold for
**each** sign and **each** choice of the original anchor shore.

1. There is a bipartite outside transversal and there is no
   independent outside transversal.
2. The [seven sites](../Private/Seven.md) with those two anchor
   rows admit a simultaneous solution of the entire top and near
   tests, with all the triangle constraints.
3. **No choice** of the five remaining rows passes all three
   ranks. The failing test can always be taken at $C-3$ once
   the upper tests pass.
4. Removing one exterior contact from one anchor suffices if
   the other five rows can be chosen freely. Even an extension
   of the original side with all old pairs fixed is possible.

The [live version](Live.md) gives the same obstruction after every
live route of any prescribed positive length and every good signing.
The proof below first uses just a specified good signing. Both
signed exteriors are connected. This is an existence proof using
an elementary probabilistic argument to add bare edges.

## 1. The obstruction in the trace data

Use $P$ for the common exterior, $J$ for the chosen sign there,
$b=C-1$ and $Z=P-(A\cup A')$ for the points outside the anchors.
The ranks are $b,b-1,b-2$. Use the site rows
$A,Y,A',U,V,W,T$ in order $x,y,z,u,v,w,t$. Two necessities are
$$
  L=Y\cup V\subseteq Z\text{ hits all tops},\qquad
  K=U\cup W\text{ hits all independent }(b-2)\text{-sets in } Z .
$$
Both $Y,V$ are independent, and $K\cap V=\varnothing$.
This follows from the independent site sets $yv,xzuw$ and
the edges from $v$ to $u,w,x,z$ and $y$ to $x,z$.

We will exhibit a bipartite set $L_*\subseteq Z$ of size
$2(b-2)$ hitting all tops and **contained in every bipartite
outside transversal**. Since $\alpha(J[Z])\le b-2$ by the old
joint near test, $L=L_*$, and the two classes each have size
$b-2$. In particular $V$ itself is an independent lower trace
avoiding $K$, whatever the component flips. The sites $xzuw$
together with $V$ witness size $b+2=C+1$.

The forcing has two steps. Singleton projections first force a
path. Every other point seeing two nonadjacent opposite classes
of the path is then unavailable to a bipartite support. We use
tops with many such contacts and one remaining choice to force
all other points of $L_*$. This avoids the
[singleton-projection restriction](Gadget.md).

## 2. The planted graph

Fix a sufficiently large integer $h$. Put
$$
             n=h^{20},\qquad s=h^4,\qquad t=h^{18},
             \qquad b=n+s,\qquad C=b+1 .
$$
Here $n$ is a class size, not the order of the host. Write $v_0$
for the old root to distinguish it from the new site $v$.

Start with $v_0,p$ and two shores $R,B$ of two link vertices
each. Use the bare edge $v_0p$, the two constant opposite spoke
colours and the alternating cross edges as in
[Example §1](../Bipartite/Example.md#1-construction).
There are no other contacts to $v_0,p$.

In the exterior put a path $Q$ with labels $0,\ldots,2s-1$
in order. Make two independent sets $X_+,X_-$ of $n$ vertices
each, with no edges to $Q$. In **each** set designate four
different points, one per link vertex, and join each to that
vertex. We add edges between $X_+$ and $X_-$ later. Denote by
$X$ the union $Q\cup X_+\cup X_-$. The graph on $X$ is bipartite.
The only members of $X$ in any anchor row are that anchor's
two designated points. All edges described from here on are
bare except those in the explicitly imported 40-point cores,
including their marked contacts to the link.

### Two classes forcing the path

Make one class for each shore. For the $R$ class write $a_0,a_1$
for $R$ and $c_0,c_1$ for $B$, interchanging names for the $B$
class. In the class put the 40-point core with its contacts
from [Example §§1–2](../Bipartite/Example.md). We record the exact
facts used.

* A safe selection takes at most 32 points there. At 32 it
  prohibits both $c_j$ by triangles, at 31 at least one of them.
* In either sign there is an independent 32-set entirely in
  the two $a$ rows. No core point sees both members of a shore.

For each nonedge $ij$ of the path make a fresh pair of adjacent
points. Join the first to $i,a_0$ and the second to $j,a_1$.
Write $q$ for the number of nonedges. Finish with
$b-1-32-q$ single points, each adjacent to just one of
$a_0,a_1$, split as equally as possible. These numbers are
positive since $q=O(h^8)$. Only the single points will be
called **fillers** in this class.

An independent selection of $k$ path points empties at least
$\binom k2$ of the pairs. Thus the class and path together
contribute at most
$$
                 b-1+k-\binom k2\le b.                     \tag{1}
$$
This estimate applies to safe selections. Each missing filler
and each unit of loss in the core subtracts one more. For a
single specified path vertex, take the indicated 32-set, all
fillers and one available endpoint of every pair. Together with
that vertex this is a top whose only outside point for the
specified shore is the path vertex.

### Classes forcing the other labels

Partition the nondesignated points in each $X_\pm$ into groups
of sizes at most $t$, using $O(h^2)$ groups. For each group $D$
of size $l$ create a fresh class with target $D$.

* Make a balanced binary tree with the $l$ points as leaves,
  splitting as equally as possible. At each internal node put
  a fresh adjacent pair into the class. Join one endpoint to
  every leaf under its left child, the other to every leaf under
  its right child. There are $l-1$ such pairs.
* Add $b-l$ fillers. Give each of the four link vertices a
  different one of these fillers as a bare neighbour.

For each sign of the subscript $+,-$ pair its two designated
$R$ points bijectively with its two designated $B$ points.
For each of the resulting four pairs $D$ make a further class
with that target. Use just $b-2$ fillers, again assigning one
different filler to each of the four link vertices. No tree
is used in these four classes. All targets lie in a single
$X_\pm$.

In **every** class of this subsection, join every member,
including each endpoint of a tree pair, to a pair of path
points
$$
             2j,\quad 2((j+1)\bmod s)+1\qquad(0\le j<s).
$$
These pairs partition $Q$. The two points are nonadjacent and
at odd distance in $Q$. Assign the pairs cyclically through the
fillers and then through the tree endpoints, with mates consecutive
so their assigned pairs differ. In particular every path point
sees at least $\lfloor(b-t)/s\rfloor$ fillers in each such class
for large $h$.

Selecting $k\ge1$ leaves in a tree target empties exactly $k-1$
pairs by their leaf adjacencies alone. These are the branching
nodes in the subtree spanning the selected leaves, after ignoring
unary nodes. The class and target contribute at most
$$
              b-l+(l-1)-(k-1)+k=b.                          \tag{2}
$$
At $k=0$ the bound is $b-1$. Every single leaf attains $b$ with
all fillers and one available point of each pair. In a designated
pair class equality requires both targets and all fillers. In
both constructions every missing filler costs one point from
the applicable bound.

### Prescribed triangles

The only triangles are those of the root and the two imported
cores with the link. Indeed mates of a new pair have disjoint
specified neighbours apart from one another, path contacts of
a single vertex are independent, tree leaves have no link
contacts, and the two endpoints assigned to a path nonedge
touch different anchors. No filler has two link contacts.
These facts also check that all bare edges stay bare at this
stage. In particular the marked part is K₄-free and is split by
the given signing.

## 3. Separating the classes

Use [Separation](Separation.md) with $P_*=P-Q$. The classes are
$X_+,X_-$ individually and all the additional classes of §2.
The subset $D_i$ in that lemma is the whole class for $X_\pm$
and the fillers elsewhere. For a class with target $D$, **forbid
every additional edge** between that class and $D$. In either
direction this is the same forbidden pair. Eligible pairs are
all remaining pairs across classes that are nonedges with no
common neighbour in the prescribed graph.

For a class with target $D$, its list $E_i$ is all external
vertices in $P_*$ except $D$. For every other class, including
$X_\pm$, use all external vertices in $P_*$. In particular a
vertex of a class targeting some points in $X_+$ must still
expand into the rest of $X_+$.

Here are the size and eligibility checks.

* There are $O(h^2)$ classes of size $O(n)$ and $O(h^{22})$
  vertices. The graph induced on $P_*$ has maximum degree
  $O(t)$ and $O(h^{22}\log h)$ edges. A leaf belongs to a
  single tree and sees $O(\log h)$ ancestors. A tree endpoint
  sees at most $t$ leaves and its mate. All other internal
  degrees are bounded. In particular any vertex reaches
  $O(t\log h)=o(n)$ vertices in one or two steps inside $P_*$,
  using the separate descriptions for leaves and endpoints.
* Any vertex has at most two path contacts. Each path point
  has $O(h^2 n/s+s)=o(n)$ neighbours in $P_*$ by the cyclic
  assignment and the path nonedge pairs. Thus common path
  neighbours also rule out only $o(n)$ partners per vertex.
* Outside the two path-forcing classes only $O(h^2)$ labels
  touch the link. Within those two classes all but $O(1)$
  link contacts go to their own shore. Thus a common link
  neighbour forbids $o(n^2)$ pairs across any two sets of
  order $\lceil\eta n\rceil$ using disjoint classes. The
  target exclusions also cost only $O(nt)=o(n^2)$ pairs
  between such sets, counted from the class targeting the
  leaves or designated pair. This proves the large-set hypothesis.
* For the individual lists into $X_\pm$ only $O(t)$ points can
  be lost to targets at any one vertex. For other classes the
  targeted vertices are excluded from $E_i$. Their fillers
  number $n+o(n)$. A common link neighbour can cost at most
  half of these up to rounding in a path-forcing class, since
  an external vertex sees at most one member of its shore.
  Elsewhere it costs at most four points. This leaves at
  least $n/3$ eligible partners in every required list.

Add the edges supplied by Separation. They are bare, so no
triangle changes and both signs retain the same added graph.
No displayed top witness uses an added edge, since it is
contained in a class with just its target or path. The
exteriors are connected. For example every vertex of $P_*$ outside the
two $X$ classes has added neighbours in both. Between $X_+$
and $X_-$ itself every component has at least
$\lceil\eta n\rceil$ points in each part by small-set expansion.
Indeed two parts below threshold are impossible by expansion of
the larger one. Once one part reaches the threshold, expand a
threshold-sized subset of it into the other. Two such
components contradict large-set separation. Path vertices see
fillers.

## 4. Safe cap and classification of high exterior traces

Let $I$ be the exterior part of an ambient-safe set. It contains
no added edge. We prove $|I|\le b$ and the global bound $b+1$.
When $|I|\le b-5$, even all six old boundary vertices fit.
Otherwise $I-Q$ has at least $4\lceil\eta n\rceil$ points.
By Separation there is a dominant class with fewer than
$\lceil\eta n\rceil$ points of $I-Q$ outside it.

### A bulk class $X_+$ or $X_-$ dominates

Let $j$ count the other points in $I-Q$. They cost at least
$10j$ distinct points of the dominant class. The path contributes
at most $s$, so $|I|\le b-9j$. Thus $j=0$ in the range under
consideration. Each of the four link vertices taken costs its own
distinct missing designated point of the dominant class. At most
one of $v_0,p$ can be taken. This proves both bounds in this case.

### A path-forcing class dominates

Again let $j$ count the other points of $I-Q$. These force at
least $10j$ missing fillers. Apply (1) with those losses to get
$|I|\le b-9j$, hence $j=0$. For the total cap, each chosen
link vertex on the class's shore costs a distinct missing filler.
The number taken on the opposite shore is at most the loss from
32 in the core. The losses are disjoint and again $v_0,p$
contribute at most one together.

### A class with target $D$ dominates

Now let $j$ count the other points of $I-Q$ **excluding** $D$,
and put $k=|I\cap Q|$. The former cost at least $10j$ fillers
by the added edges. The path points cost at least
$k\lfloor(b-t)/s\rfloor/2\ge10k$ fillers by their prescribed
contacts, since a filler sees only two path points. These costs
may overlap. We lose at least $10\max(j,k)$, hence
$$
       |I|\le b+j+k-10\max(j,k)\le b-8\max(j,k)
$$
by (2) or the designated pair count. Thus $j=k=0$.
Each link vertex taken now costs a different missing filler.
This completes the upper bounds.

The witnesses of §2 are independent in the chosen sign. Any
independent set in either sign is ambient-safe by bare preservation
and triangle splitting. Adding $v_0$ to an exterior witness still
gives an independent set, so the exact safe cap is $b+1$ and
$\alpha(J)=b$ on both signs.

Two useful consequences hold in either sign.

* Every top uses a path point, at least one ordinary target,
  both points of a designated target, or an entire $X_\pm$.
  The bulk case follows by equality and the bound $s$ on the path.
* Every independent exterior set of size $b-j$ for $j=0,1,2$
  contains all but at most $j$ of the fillers of its dominant
  class, counting the whole class for $X_\pm$.

## 5. Exact bipartite transversal and failure at the lower rank

Fix the sign and original anchor shore arbitrarily. Put
$$
                      L_*=X\cap Z .
$$
It consists of the path and all but two points of each bulk
class. It is bipartite and has size $2(b-2)$. The first consequence
of §4 shows it hits every top. In the designated target case one
point belongs to each shore's rows and the other avoids them.

Let $L$ be *any* bipartite outside top transversal. By the
path-forcing class of the anchor shore, each path point is the
only outside point in a top. Hence $Q\subseteq L$. No vertex of
any target class can be in $L$, since it sees two path points
of opposite parity. This would give an odd cycle entirely in
$J[L]$. The top through each single ordinary leaf now forces
that leaf into $L$. In each designated pair the top containing
the pair forces the unique member outside the anchors. We have
proved $L_*\subseteq L$.

For clarity the bound $\alpha(J[Z])\le b-2$ also follows directly
from safety. To an independent near set in $Z$ add $v_0$ and
both anchors. There is no bare conflict, the two anchors are
nonadjacent and a triangle at one of them using two exterior
points would be monochromatic. This would give $b+2$ safe
vertices. The argument of §1 now rules out the repair on all
four orientations. It even forbids overlap of $Y,V$: the size
of $L_*$ exhausts their combined capacity.

## 6. All upper tests really do pass

Orient $L_*$ by putting $X_+\cap Z$ and the even path points in
$V$, the other part in $Y$. Take an independent set $K$ as follows.

* In $X_+$ take both designated points belonging to the anchor
  shore. In $X_-$ take two nondesignated points missing both
  selected points.
* In each other class take two fillers, avoiding previously
  selected neighbours.

Set $U=W=K$. For $T$ use one anchor-shore designated point in
$X_-$ and one more filler per nonbulk class. Choose the latter
to be distinct from the $K$ points and independent within $T$.

These choices exist greedily. In a prospective class the
$O(h^2)$ previous choices forbid $O(h^5)=o(n)$ points by added
edges. Prescribed tree edges do not go to fillers, and
$O(1)$ exceptional points per class can also be avoided.
There are $n+o(n)$ choices per class before exclusions.
The initial two points of $X_+$ are independent. We need
disjointness, not anticompleteness, between $T$ and $K$.

Thus $K$ avoids $V$, and $T$ avoids $Y\cup K$. By §4 $K$
meets every near set and every top. A top missing $V$ cannot
be dominated by $X_+$ and meets $T$ in its dominant class.
Together with $L_*$ this proves all upper and triangle tests.
Here $K$ has only isolated vertices. Even removing all its
component conflicts cannot solve the lower obstruction.

## 7. Exact cost of releasing an anchor contact

Choose an independent row $L'$ with one filler per nonbulk class
and one nondesignated point of each $X_\pm$. Avoid the four
link-attached fillers of each target class. The same greedy
argument applies. In the path-forcing class of the anchor shore
choose a filler attached to the first anchor. This is the **only**
point of $L'$ in the anchor union. Delete this one anchor incidence.
The new anchors still hit the tops individually and the near sets
jointly. Only traces containing the chosen filler can be affected.
By §4 they are dominated by that class, which has many other
fillers attached to both anchors.

The row $L'$ meets every top. Use $Y=V=L'$, $T=\varnothing$.
Take $U=W$ to be an independent row consisting of three further
fillers per nonbulk class and three further points per bulk class,
disjoint from $L'$. This row meets **every** top, near and lower
trace by §4. Thus the changed anchor rows pay with the very same
nine site edges. The minimum number of changed anchor incidences
is exactly one with the other five rows free.

In fact this last row alone permits a new vertex over the entire
unchanged old signed side. Every independent $C$-set has at
most three points on the boundary by the link matching and
$v_0p$, hence at least $b-2$ exterior points. The row hits it.
The new vertex has independent neighbourhood and cannot enlarge
such a set. Thus the failure proved here concerns the prescribed
seven-site construction specifically.
