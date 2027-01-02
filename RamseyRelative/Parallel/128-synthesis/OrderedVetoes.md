# Forcing three steps even with common neighbours

In the same extremizer as [AllLinkTypes](AllLinkTypes.md) we
can dispense with **all two-step hub routes** if we allow
one use per interior role. More fundamentally the deletion
inequality now counts physical points only once and does not
ask for deletion of hub–centre overlaps. The device is to
order the centres and change which copy carries an isolated
contact as we pass its owner.

## 1. Statement

Use the maximum order $L(C)$, cumulative profile objectives
and essential bare edges of AllLinkTypes. The graph $G$ is
four-clique-free and a safe set excludes triangles and bare
edges (edges with no tip). Take an independent label set
$\{h\}\cup P$ with marked hub $h$. Put $t=\lambda(h)$, its
highest connected link type. Each centre in $P$ has lower
highest type (including unmarked), or highest type $t$ with
class size at threshold $t$ at least the hub's. Thus one hub
still works for every independent extension at a failing cap.

Use the split $H,U,V$ of [AllLinkTypes §2](AllLinkTypes.md)
on $X=N(h)$. In each nontrivial link component one may
prescribe a point of $H$ before doing anything else. We use
that $H,U$ are independent, $U$ contains all isolates,
$H$ is anticomplete to $V$, and each component on $V$ has
strictly lower type than its source. The split is constant
on equal nonempty open neighbourhoods in the link.

**Physical deletion theorem.** For any nonempty $Q\subseteq P$
delete $Y$ outside $\{h\}\cup Q$. If

* the remaining neighbourhoods of the **centres in $Q$**
  are pairwise disjoint, and
* no path $h,x,y,i$ survives with $i\in Q$ and $x\in X-H$,

then $|Y|\ge |Q|$. In particular, $y$ is allowed to lie in
$X$. Neither a common neighbour of $h,i$ nor a two-step
route to $i$ counts as a surviving path in this test.

## 2. The ordered construction

Number the $r=|Q|$ centres arbitrarily. Let $W$ be the exterior
after removing the labels $h,Q$ and the deletion $Y$. Write
$R_j=N(j)\cap W$, $R=\bigcup R_j$. Primes denote intersection
with $W$. The no-path assumption gives
$$
                     E_G(U'\cup V',R)=\varnothing
$$
in the sense of no edge between the sets, even where they
overlap. Indeed an edge gives the two distinct interiors
of an allowed path. In particular every point in
$(U'\cup V')\cap R$ is isolated both in $G[R]$ and in
$G[U'\cup V']$.

Replace the labels by two sites $a_j,b_j$ for each centre.
Both see $R_j$. Also put $U'-R$ on every $a_j$ and $V'-R$
on every $b_j$. For $z\in U'\cap R_k$ use the rule
$$
 \begin{array}{c|ccc}
          &j<k&j=k&j>k\\ \hline
  z\text{ sees}& b_j & a_j,b_j & a_j .
 \end{array}                                                     \tag{1}
$$
The middle entry is already supplied by $R_k$. No extra
placement is needed for $V'\cap R$, since these points lie
on no surviving edge of $V$. Join $a_j$ to $b_k$ exactly
when $j<k$. There are no other site edges.

The two site rows across each such edge are disjoint. For
an overlap point of owner $l$ a collision would require
$j\ge l\ge k$. The other portions are disjoint directly.
Thus every site edge is bare. The moved contacts of (1)
are isolated within their rows, including on the owner's
copies. The remaining row edges are in a centre neighbourhood
or in $V$, hence already supported originally. No original
bare edge gets a tip. No four-clique arises, since each row
is triangle-free and no triangle uses two sites.

In an output safe selection, each represented centre can
return once with the selected exterior. All its bare
neighbours are excluded and its opposite triangle pairs
are tested. At most one centre is represented twice, since
any two doubled centres would select an ordered edge.
For a double at $j$, the two rows together exclude all
of $U'$ by bare contacts and test every surviving edge of
$V$. This also clears every blocker at $h$. Hence $h$
can return for the second copy. The returns coexist by
independence. The order change is $r-1-|Y|$.

## 3. Equality and the actual profiles

It remains to exclude $|Y|=r-1$. For each threshold $s\ge t$
use the transport of [TopComponents §3](TopComponents.md).
For clarity, in the link of a surviving exterior point,
keep old profile edges away from the removed labels and
deletions. Lift surviving edges through a centre to both
copies. Lift $hz$ to every $b_jz$ only when the exterior
point and $z$ both lie in $V'$. Filter by retaining components
still at or above $s$.

This formula has **no owner-order bit**. All moved contacts
are isolated within rows, and no site edge is in a triangle.
In particular no surviving edge of $V$ uses a point of $R$.
The link at each exterior point maps into its old link,
with copies involved in a centre lift sent to that centre,
and copies in a hub lift sent to $h$. The two kinds do not
coexist at that point. Thus lower old components cannot
contribute. The full old neighbourhood at $h$ is visible
whenever any edge at $h$ occurs in the old profile, so the
split bit is determined there. When no such edge occurs,
there can be no hub lift at this threshold. A copy has the
surviving centre link plus components strictly below $t$ and
isolates. Equal old profiles therefore give equal new profiles,
including ties with centres. Empty profiles stay empty.

Above $t$ no nonempty class gains members. At $t$ a centre
tied with $h$ loses its entire profile, since any surviving
edge of that profile would have both endpoints in $R_j\cap X$
and at least one outside $H$. It would supply a forbidden
surviving path. Consequently either the class count improves
or the hub class shrinks while no smaller class grows.
As in AllLinkTypes this contradicts the cumulative objective,
proving the physical theorem.

## 4. Routing and physical collisions

A spanning tree on the labels exists using two steps between
centres and **exactly three** on every edge from $h$, starting
outside $H$. A point can be used at most once as a hub first
step and once as a centre-side interior (including a connector
between two centres).

Indeed use [RootedPaths §2](RootedPaths.md) with a resource
for each $y\in N(P)$, lists $S_y=N(y)\cap P$ and
$A_y=N(y)\cap(X-H)$, and no formal two-step resources.
Treat first steps and resources as separate roles even for
the same physical point. In a subpartition test with $b$
blocks and first-step cut $Z$, delete $Z$ and the $q$ paying
resources. Pick one centre per block. Any surviving common
neighbour of representatives would pay. So would any surviving
second point of an allowed three-step path to a representative.
Section 1 yields $b\le |Z|+q$, as required by that formula.

If centres have pairwise disjoint neighbourhoods, the tree
is a full fan. It contains at least $\lceil 2|P|/5\rceil$
physically interior-disjoint three-step paths to distinct
centres. Orient each middle edge from first to second point.
Indegree and outdegree are at most one, so take alternating
edges on each directed path or cycle, dropping the last on
odd cycles. A two-cycle pays one. A triangle is impossible
since it would lie inside the triangle-free link of $h$.
Thus the worst fraction is $2/5$. If the two roles cannot
overlap the whole fan is physically disjoint. The original
theorem with two-step hub options remains available when
physical disjointness of the whole tree is required.

## 5. Pairs with shared higher types

For nonadjacent $h,i$ with different full profiles, orient
as in AllLinkTypes §3 at the highest threshold $t$ where
they differ. Set aside the nontrivial components identical
in both links (same physical edge set) and split the remaining
link of $h$. There is a three-step path to $i$ whose first
point belongs to that remaining link outside $H$. This
allows arbitrary edges between common and private points.

To see this, keep the shared components intact on both copies
of $i$. They have no edge to either residual link, by the
component condition. On the residual links apply Section 2
with one centre, no deletion. In the absence of a path the
two copies pay both labels as before, with shared edges
tested by either copy. Every residual source component at
$h$ has type at most $t$, since higher components agree.
At each $s\ge t$ use Section 3 on the residual links and
lift through $i$ on shared components. There the edges
through $h$ already have identical counterparts through
$i$ in the same exterior link component. The shared case is
recognizable from the old profile whenever an edge at $h$
is present, by its corresponding edge at $i$. Indeed a
residual edge present in both links would itself give an
allowed path since $H$ is independent. The copies therefore
inherit $i$'s profile, equal old exterior profiles do not
split, and the class comparison is exactly AllLinkTypes §3.
This proves the assertion. In particular either a bare
first step works or one residual component has at least
two distinct possible first steps.

[Checks](ordered_vetoes.py) test both ownership directions,
bare support, cap and the threshold reconstruction on local
controls. The unresolved issue is converting these forced
contacts into an order gain in the original graph. No
universal comparison is asserted.
