# Both component choices can fail well below the size bound

**Theorem.** Fix an integer $k\ge1$ and use the parameters of
[Host](Host.md) for sufficiently large $h$. For any two integers
$k+1\le d_+,d_-\le h^2$, there is a genuine signed K₄-free host
of exact safe cap $C=b+1$ with the following properties on **each**
shore of **each** sign. Here $m=b-2$, $J$ is the chosen exterior
on $P$, $A,A'$ are the original anchor rows, $B=A\cup A'$ and
$Z=P-B$.

* There is a connected bipartite top transversal $L_*\subseteq Z$
  with part sizes $m-d_+,m-d_-$. Every bipartite top transversal
  $L$ with $|L\cap B|\le k$ contains $L_*$. Thus for every
  $R\subseteq B$ of size at most $k$ the unique minimum in
  $Z\cup R$ is $L_*$, of size $2m-d_+-d_-$. There is no
  independent transversal in any such region.
* The direct nine-edge graph admits **one fixed choice** of its
  five other rows per orientation passing all the triangle, top
  and near tests after **every** deletion of at most $k$ anchor
  incidences.
* No direct repair has $|B-(X\cup X')|\le k$, even with arbitrary
  transfers and additions at the two anchors and arbitrary choices
  of the other five rows. Erasing $k+1$ incidences at one anchor
  suffices. These bounds also hold with the live lift of Host.

Both parts fit the individual site degree bounds even when placed in
the smaller row. The failure uses one lower trace and one top **for
each flip**, and persists for larger supports. The construction
combines the blocker idea of
[03](https://github.com/Drefetr/open-math-agents/blob/69264e76f81e0ce51ddb8a8604ac2be58bed93cb/RamseyRelative/Parallel/03-frontier/README.md)
with the protected path classes of Host. Paths inside the anchor
union prevent a blocker being moved into either new anchor.

## 1. Changes to the construction

Use $s=h^4$, $t=h^{18}$, $n=h^{20}+O_k(1)$, $b=n+s$, the single
path $Q$ with positions $0,\ldots,2s-1$, and the two path classes
of Host. Write $R_0,R_1$ for the link shores. We use the following
facts from its block proof.

1. The path class for $R_i$ and $Q$ contribute at most $b$ to
   any safe set. A top uses a path point. The charges for missing
   whole leaf blocks and for taking link vertices still apply.
   A top leaves at least $k+2$ full core copies out of $2k+2$.
2. For any bipartite $L$ meeting that shore's signed anchor union
   at most $k$ times, each specified path point alone can be completed
   to a top using just path-class points off $L$. In particular
   a bipartite transversal with that budget must contain all of $Q$.
3. In the path class for $R_i$ choose $k+1$ vertex-disjoint induced
   paths of length three in the alternating bare anchor contacts of
   the devices. Choose them with no edges between paths, away from
   the leaf units used for expansion. All four vertices of every
   path are in the union of the two anchor rows on either sign.

Replace the bulk prescription of Host completely, **omitting its
two internal matching edges** in each class. Here $+$ and $-$ index
bulk classes, independently of the edge signing. For each
$\sigma\in\{+,-\}$ take an independent set $X_\sigma$
of size $n$. Designate two disjoint subsets $D_0^\sigma,D_1^\sigma$
of size $d_\sigma+2$ each, one per shore. Attach the points of
$D_i^\sigma$ by bare edges one apiece to the two vertices of $R_i$
in alternation. Call the other points of $X_\sigma$ ordinary.
In each bulk class put, in addition to $X_\sigma$, two disjoint
independent groups $B_i^\sigma$ of $d_\sigma$ new points each.
Call these points blockers. Give each member of $B_i^\sigma$ precisely
the following prescribed neighbours.

* All of $D_i^\sigma$.
* Both endpoints of every one of the $k+1$ paths chosen for $R_i$
  above.

There are no edges between blockers. Add a bridge from position
$0$ of $Q$ to one ordinary point $e\in X_-$, with no other
bulk-to-$Q$ edge. Use a singleton ordinary target group for $e$.
Use the ordinary target classes from Host on all remaining ordinary
points, in groups of size at most $t$.

For designated targets number each $D_i^\sigma$ cyclically from
$0$ to $d_\sigma+1$. Use a separate class for each pair of
indices $(j,j+a)$ on the two shores of the same bulk, computed
modulo $d_\sigma+2$, for $0\le a\le k$. Every designation therefore
has $k+1$ distinct partners. Use the two-point target rule of Host,
with $b-2$ fillers and no tree. As for the ordinary targets,
assign $k+1$ distinct fillers to each of the four link vertices
by bare edges, with all $4(k+1)$ choices different. Keep the
cyclic path-contact assignment of Host in every target class.
Blockers are never targets.

The prescribed neighbours of each blocker are independent. In
particular no designation sees a path-class vertex and the two ends
of each chosen path are nonadjacent. The bridge has no common
neighbour since $e$ has no tree or link contacts. The target fillers
each see at most one link vertex. Thus no new triangles occur and
the original marking, K₄-freeness and signing arguments apply.

## 2. Separation and all safe sets

Use the quotient and expansion lists of Host with the following
change. The expansion destination of a bulk class consists of
**only the ordinary points** of $X_\sigma$. Every external point
on the projected ground set is required to expand there. In a
target class its own target remains exempt, and all added edges
between the class and its target are forbidden. In particular the
blockers count as external points for the path and target classes.

Here are the extra checks for the separation argument. The
parameter $k$ is fixed throughout.

* There are $O_k(h^2)$ designated target classes. The added prescribed
  incidences at the link total $O_k(h^2)$ outside the two path
  classes. There are still $n-o(n)$ ordinary bulk destinations
  per class. The bridge costs only one extra path contact.
* On the projected ground set the extra complete bipartite pieces
  and path endpoint contacts add $O_k(h^4)$ edges and maximum
  degree $O_k(h^2)$. Their points are disjoint from all ordinary
  tree leaves and endpoints. The selected device paths are in
  bounded blocks, so two-step losses remain
  $O_k(t\log h+h^4)=o(n)$ per point there. No extra contacts
  involve a contracted leaf. Target prohibitions still cost
  $O_k(nt)$ pairs in the large-set test by counting from the
  targeting endpoint.
* Common link neighbours rule out no ordinary bulk destinations
  and at most $4(k+1)$ target fillers per class. The blockers see
  no link vertex and each designation sees just one. The original
  half-list estimate for path-class destinations persists. The
  quotient fibre size, list constants and triangle deletion estimates
  of Host are unchanged.

Fix the resulting bare edges. No planted witness inside one path
class and $Q$, or one target class and its own target, is changed.
The prescribed bulk subgraphs remain induced. We now check the
additional case of the cap calculation, for an arbitrary ambient-safe
set whose exterior part is $I$.

Suppose the $\sigma$ bulk class dominates. Count $j$ selected
outsiders to this class off $Q$, $r$ shores with at least one selected
blocker in this class, and $\ell$ selected link vertices on the
remaining shores. At most $rd_\sigma$ selected blockers exclude
$r(d_\sigma+2)$ designations. The $\ell$ link vertices cost at least
$\ell$ different further designations. The expansion loss of at
least $10j$ ordinary points is disjoint from these charges. Since
$Q$ supplies at most $s$ vertices,
$$
 |I|\le n+s+rd_\sigma-r(d_\sigma+2)-\ell+j-10j
      = b-2r-\ell-9j.
$$
This pays for all link choices, at most $2r+\ell$, and allows one
of the root and $p$. For path and target dominance the proof in
Host applies verbatim to the upper bounds. The bridge and extra
blocker edges can only forbid selections there. In particular all
mixed safe sets satisfy the same bounds. The even positions of
$Q$ with $X_+$, and the odd positions with $X_-$, give tops in
both signs. Either extends by the root, proving exact safe cap $C$.

An independent exterior trace of size $b-i$, $0\le i\le2$, is
ambient-safe on the original sign. In the bulk case it has $j=0$
and misses at most $i$ ordinary points. For $i\le1$ it uses no
blockers and misses at most $i$ points of $X_\sigma$ altogether.
In the other cases it misses at most $i$ whole units of its
dominant class, using the $k+1$ leaves of a leaf block or one
target filler as a unit. In particular **each top meets either
shore's anchor union in at least $k+1$ points**.

* In a bulk top the whole $X_\sigma$ occurs. In a target top all
  fillers occur.
* A path-class top meets its own shore through every leaf unit.
  On the other shore, a full core copy prohibits each opposite
  link vertex by a triangle with two selected points. Their edge
  cannot be retained in the chosen sign. Triangle splitting therefore
  supplies a retained spoke to at least one selected point of
  that copy. Use the $k+2$ distinct full copies.

The live lift of Host may be made before selection. The added
contacts above are bare, the marked prescription is unchanged,
and the extra classes still expand into the ordinary bulk
destinations. The $-9j$ term in the displayed estimate is the
same outsider charge as in Host. Its route and signing arguments
apply, as do its separate recovery arguments using that charge.

## 3. The forced connected support

Fix any sign and anchor shore $R_i$. Put $Q_+$ equal to the even
positions, $Q_-$ equal to the odd ones, and
$$
 L_\sigma=Q_\sigma\cup(X_\sigma-D_i^\sigma),
 \qquad L_*=L_+\cup L_- .
$$
The two parts are independent, outside $B$, of sizes $m-d_\sigma$.
Each bulk top contains its whole $X_\sigma$. A path-class top
uses a path point, an ordinary target top uses at least one
ordinary target leaf, and a designated target top takes both
designations. Thus $L_*$ hits every top.

Take any bipartite top transversal $L$ with $|L\cap B|\le k$.
The path witnesses force $Q\subseteq L$. Each target-class point
sees two positions at odd distance in $Q$, excluding it from $L$.
The top for each single ordinary leaf now forces the leaf itself.
For an opposite-shore designation, at least one of its $k+1$
partners on the chosen shore is absent from $L$. The top on
this pair forces that designation. Thus $L_*\subseteq L$.

The added cross graph between the ordinary sets in the two bulk
classes is connected. Indeed the larger part of any component
must reach the separation threshold, since a nonempty part below
threshold has more than twice its size in neighbours in the
opposite ordinary set. Expanding
a threshold-sized subset then forces the other part to reach
the threshold too. Two such components violate large-set separation.
Each designation also has a neighbour in the opposite ordinary
part by singleton expansion. The bridge fixes the parity of this
connected graph relative to $Q$. Consequently $J[L_*]$ is connected
and has exactly two ordered colourings. This proves the minimum
support and uniqueness assertions, independently of whether a
successful repair could be trimmed.

## 4. Either flip forces a missed trace

Use sites $x,y,z,u,v,w,t$ with rows $X,Y,X',U,V,W,T$ in order
and edges $xy,yz,xv,zv,yt,uv,vw,wt,tu$. Suppose these sites
repair the graph with $|B-(X\cup X')|\le k$. The nonedge $yv$
forces $L=Y\cup V$ to hit every top, and it avoids $X\cup X'$.
Hence $L$ is a bipartite transversal with $|L\cap B|\le k$.
Every point of $L_*$ has a neighbour there, so no such point
can be duplicated in $Y,V$. For one $\sigma$ we must have
$L_\sigma\subseteq V$, $L_{-\sigma}\subseteq Y$.

Every point of $D_i^\sigma$ has a neighbour in the opposite
ordinary part, which is in $Y$. Thus even released designations
cannot be used in $Y$. The top
$$
 I_\sigma=Q_\sigma\cup X_\sigma=L_\sigma\cup D_i^\sigma
$$
misses $Y$. The independent pairs $yu,yw$ force **each** of
$U,W$ to meet $D_i^\sigma$, since both rows avoid $V$.

At least one of the $k+1$ disjoint three-edge paths chosen for
$R_i$ survives entirely in $X\cup X'$. Its adjacent labels must
alternate between the two independent rows, with no duplication.
Thus both $X$ and $X'$ have a neighbour of every point of
$B_i^\sigma$. Neither row can contain any such point. It follows
that the independent lower trace
$$
 M_\sigma=L_\sigma\cup B_i^\sigma,\qquad |M_\sigma|=m,
$$
misses $X\cup X'$. Its independence holds because its only bulk
designations are on the opposite shore and the blockers miss $Q$.
The independent four-set $xzuw$ requires $U\cup W$ to hit this
trace, necessarily through $B_i^\sigma$. Whichever row does so
cannot meet $D_i^\sigma$ since the two groups are completely joined.
This contradicts the independent-pair tests. It treats every
superset of the forced support and both orders of the anchors.

## 5. Attaining the two upper ranks and the exact edit cost

Fix $V=L_+$ and $Y=L_-$. Use $U=W=K$ and choose $K,T$ as follows.

| Class | $K$ | $T$ |
| --- | --- | --- |
| Plus bulk | Two home-shore designations | Two ordinary points |
| Minus bulk | Two ordinary points | Two home-shore designations |
| Each path or target class | Two units | Two further units |

Use independent, mutually disjoint rows. In each row choose the
two specified designations first, then choose greedily. There are
$\Omega_k(n)$ choices per pool after excluding link-attached
target fillers, the bridging leaf and the bounded set of blocks
using the chosen paths. Earlier choices rule out $O_k(h^5)=o(n)$
possibilities by the added edges. The chosen units have no
prescribed cross edges. In particular $K$ avoids $V$ and $T$
avoids $Y$. All row and site-edge triangle tests hold after
any $k$ or fewer anchor erasures.

Both $K$ and $T$ meet every top and near set by §2. Every independent
site triple contains one of $u,w,t$. The only independent pairs
without them are $yv,xz$. Use $L_*$ for the first, and the
$k+1$ guaranteed anchor contacts for the second. Thus the same
choices work through both upper ranks for every allowed erasure.

For the positive repair use the whole-unit selection from Host.
Take one unit per class in an independent row $R$, using ordinary
points for bulk units. Avoid all link-attached target fillers.
In the chosen shore's path class take one leaf block of one type.
Its $k+1$ leaves are exactly the contacts of $R$ with $B$, all
on one anchor. Erase them there. Any top or near set affected
must be dominated by that path class, since the leaves are
outsiders everywhere else. Such a trace meets many remaining
leaf blocks of both types, so the individual top and joint near
tests of the anchors persist. Take $Y=V=R$, $T=\varnothing$ and
$U=W$ equal to a second independent row of three further units
per class disjoint from $R$. This latter row hits every top, near
and lower trace, including the lower traces using blockers by
the ordinary-point loss bound. All independent site sets using
$u$ or $w$ therefore pass. Among the rest each independent pair
has an anchor or $R$, and the only independent triple is $xzt$.
This proves the cap with $J$ induced. It also illustrates why
the obstruction concerns preservation of old anchor labels.

## 6. Finite controls

Run `python3 -B RamseyRelative/Parallel/12-synthesis/hybrid.py`.
The script checks the changes above on finite local inputs, including
the two flips, the blocker and link budgets, protected paths, the
cyclic partner lists and the site occupation tests. It takes the
path-class forcing and separation properties as inputs. It does
not realize the asymptotic host or certify its safe cap by enumeration.
The graph in this control has $n=36,s=5$ and a fixed connected
cross graph. For each flip it tests every independent pair of row
choices on the available labels of the displayed top and lower
trace. Path omissions and designated omissions are enumerated
separately because each argument only uses its own set of labels.

~~~text
k d+ d- partner-tests budget-tests local-edits projected-row-pairs
1 2 3 22 1280 38 3764
2 4 3 76 5120 292 15524
3 4 5 212 20480 2150 63044
4 6 5 524 81920 16274 254084
~~~
