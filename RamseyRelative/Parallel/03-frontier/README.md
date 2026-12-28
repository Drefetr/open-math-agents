# One point below saturation still fails

**Answer.** No. Even a **unique connected minimum** outside bipartite
transversal of size $2m-1$ on **each** of the four orientations,
with all top, near and triangle tests passing together on that
support, need not allow any direct repair with the original anchors.

**Theorem.** For all sufficiently large integers $h$ and each integer
$1\le d\le h^2$, there is a K₄-free host with a good signing and the
specified alternating root. Set
$$
 n=h^{20},\qquad s=h^4,\qquad t=h^{18},\qquad
 b=n+s,\qquad C=b+1,\qquad m=b-2.
$$
Its exact safe cap is $C$. The following hold on either sign and
either anchor shore.

* Every bipartite outside top transversal contains the same connected
  bipartite transversal $L_*$ **for that orientation**. Its parts have
  sizes $m,m-d$. Thus $\tau=2m-d$ and there is no independent outside
  transversal.
* On $L_*$ one can pass both upper ranks with $U=W$. Adding one point
  to their union gives a bipartite support hitting **all** required
  sets, including the lower traces. It has just one nontrivial
  component, a three-vertex path. Both flips fail the colour test.
* No choice of the five rows works, even on **larger** supports.
  At $d=1$ the upper solution has $\alpha(J[F_0])=m-1$, with a unique
  maximum and just one outside completion. That one pin already
  rules out all completions of the rows.

The construction changes the bulk classes of
[Components/Obstruction](../../Components/Obstruction.md) and uses
[its separation lemma](../../Components/Separation.md). The new
obstruction is local once the support is forced. A lower trace
requires a point in $U\cup W$ that sees **every available contact**
of a top that $U$ and $W$ must each hit.

Base and reference `abf2f98c4966e44b27619648dad3607abbbc4330`
are identical. The refreshed `research/ramsey-relative-recurrence`
had no intervening changes. This work belongs to
`research/rr-03-frontier`, under `RamseyRelative/Parallel/03-frontier/`.

## 1. The exact test and the frontier

Work in one sign. Write $P$ for the common exterior labels and $J$
for the chosen triangle-free exterior. Use the
[original anchors](../../Alternating/Split.md) $A,A'$ of one shore
and $Z=P-(A\cup A')$. Then $\alpha(J)\le b$, each anchor is
independent and meets all tops (independent $b$-sets), and their
union meets all near sets (independent $(b-1)$-sets). In particular
$\alpha(J[Z])\le m$. A lower trace below means an independent
$m$-set in $Z$. No argument here transfers independence across signs.
No independent-transversal exclusion is assumed for these reductions.

Use sites $x,y,z,u,v,w,t$ with rows $A,Y,A',U,V,W,T$ and edges
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. Write $L=Y\cup V$ and $K=U\cup W$.
Independence of each row and disjointness across each site edge
are exactly the triangle tests. For an independent set of sites $S$
the largest extension has size
$$
 |S|+\alpha\left(J\left[P-\bigcup_{a\in S}\mathrm{row}(a)\right]\right).
$$
This uses only the new graph. In particular a site's row together
with all its site neighbours is independent. The three neighbours
of $y$ and the four of $v$ give $|Y|\le m$ and $|V|\le m-1$ in
a repair. The pair $yv$ forces $L$ to hit the tops, and the four
site edges to the anchors put it outside their union. These facts
still hold relative to the new rows if the anchors change.

For the rest keep the original anchors. By
[Seven §1](../../Private/Seven.md#1-an-exact-three-rank-test)
the remaining tests are exactly the following.

| Family | Required hits |
| --- | --- |
| Every top | $L$, $V\cup T$, $K$ |
| Every active top, meaning one missing $Y$ | $U$ and $W$ separately |
| Every near set missing at least one of $A,A',Y$ | $K$ |
| Every lower trace | $K$ |

Indeed the independent pairs not already covered by an anchor are
$yv,vt,uw,yu,yw$. Triples containing $xz$ are covered by the joint
anchor test. The others are $xuw,zuw,yuw$, and $xzuw$ is the only
independent four-set. No larger one exists. Thus a successful test
would give order $|P|+7=N+1$ at cap $C$ with $J$ induced.

If $\tau=2m-1$, any repair attains both row bounds, $Y\cap V$ is
empty and $|L|=\tau$. More generally on any bipartite such $L$ of
size $2m-1$, sum the absolute differences of component part sizes
to get $\Delta$. Taking the larger part in every component gives
$(2m-1+\Delta)/2\le m$. Parity forces $\Delta=1$. Exactly one
component has imbalance one and its larger part must go in $Y$.
Each balanced component has two choices. This includes isolated
vertices as components of sizes $(1,0)$. There is no trimming
assumption.

## 2. From the last row to forced colours

Fix a candidate frontier split and an independent $T$ disjoint
from $Y$ with $V\cup T$ hitting the tops. Delete $T\cap V$ from $T$
henceforth, since the only hit using $T$ is by $V\cup T$. Put
$$
 R=V\cup T,\qquad D=T\cap Z,\qquad F_0=Z\cap R=V\cup D .
$$
Every point of $R$ is forbidden to $K$.

**Lower pins.** The points of $Z-V$ anticomplete to $V$ form a
clique, since two nonadjacent ones would raise the rank in $Z$ to
$m+1$. There are at most two by triangle-freeness. Each is forced
into $K$ by extending $V$, so none can be in $T$ and two must have
opposite colours. Recompute these pins whenever the split changes.

An independent $m$-set in $F_0$ is fatal. Otherwise, for **every**
independent $(m-1)$-set $S$ there, pin
$$
                         Z-N_J[S]\ \subseteq\ K .
$$
Here $N_J[S]$ includes $S$. These are exactly the lower demands
with one possible point left outside $R$. Each list of completions
is again a clique. The union of the lists need not be a clique.

**Enumerating the pins by matching.** For $B=D$ or $T$ we have
$$
 \alpha(J[V\cup B])=m-1+
     \max_{H\subseteq B}\bigl(|H|-|N_V(H)|\bigr),
 \qquad N_V(H)=N_J(H)\cap V.
$$
After choosing $H$ on one independent side we may take all of
$V-N_V(H)$ on the other. Thus $D$ must match into $V$, by Hall's
criterion. The full list of $(m-1)$-sets in $F_0$ then consists of
$H\cup(V-N_V(H))$ for the tight $H\subseteq D$ with
$|H|=|N_V(H)|$, including the empty choice. For the near tests
$R$ must have rank at most $m$, since it misses both $Y$ and $K$.
The same formula allows deficiency at most one for $T$ and
enumerates the $m$-sets in $R$ by equality at one.

**Near pins.** For each such $m$-set $S\subseteq R$, every point
$q\in P-N_J[S]$ must go into $K$ if $S+q$ misses any of $A,A',Y$.
Here and below $S+q$ means $S\cup\{q\}$. This forces all of
$B_S=P-(Y\cup N_J[S])$ and also those completions in $Y$ for
which $S$ misses an anchor. Two points of $B_S$ impose a colour constraint.

* An edge forces opposite colours.
* A nonedge gives an active top by adding both to $S$. Only these
  two contacts can supply its two colours.

Consequently any two **nonisolates of $J[K]$** in $B_S$ must have
opposite colours, so there are at most two. Also
$\alpha(J[B_S])\le2$ by adjoining $S$. Thus $|B_S|\le3$, with
equality requiring an edge and a third vertex isolated throughout
$J[K]$. Indeed the isolates together with any one remaining point
are independent. In the equality case all neighbours of the third
point are excluded from $K$.

**Joint test.** Reject a pin in $R$, an odd cycle in the pins or
inconsistent forced colours. A pin on $L$ requires $Y$ there.
For a candidate $K\subseteq P-R$ containing the pins, check the
remaining ordinary hits in §1 and bipartiteness. Duplicate each
isolate in both rows, and try the two flips of each nontrivial
component. Every active top must see both colours, possibly from
different components. This is exact by
[Selector §1](../../Bipartite/Selector.md) and
[Flips §1](../../Components/Flips.md), since only isolates can
occur twice. As a pruning step, whenever a point is forced into
a particular row, exclude all its neighbours from that row and
propagate any singleton required hit. For example a pin $q$ and an active top
$I$ with $I-R\subseteq N_J(q)$ are already incompatible. The row
containing $q$ cannot hit $I$. Propagation alone need not decide
the full system.

### A case with just one independent row left to find

Suppose $q\in Z-(R\cup Y)$ is anticomplete to $R$ and belongs
to no active top. At the frontier, the fixed $Y,V,T$ extend
**if and only if** there is an independent
$H\subseteq P-(R\cup N_J[q])$ meeting every active top.

For necessity $V+q$ pins $q$. Remove $q$ from a row containing
it to get $H$. Conversely take
$$
                     U=H+q,\qquad W=N_J(q).
$$
These rows are independent, avoid $R$, and cover $N_J[q]$.
Maximality makes every active top meet $W$, every top meet $K$
and every lower trace meet $K$ (use $q\in Z$ for the latter).
A near set missing $K$ gains $q$ to become a top. This top meets
both anchors and $Y$, since no active top contains $q$. All
three hits were already in the near set. This proves sufficiency.
The hypothesis on active tops matters in this argument.

## 3. An actual signed host

Use $n,s,t,b,C,m,d$ as in the theorem, with $t$ now a group
size bound. The host itself is the terminal set. We specify all
edges before adding the separating edges. Edges are bare except
in the root and core triangles described below.

### Boundary and bulk classes

Take root $v_0$ with bare neighbour $p$ and link shores
$R_0,R_1$ of size two. The only other root edges are the four
spokes of sign $i$ to $R_i$. Join opposite shores completely,
with sign $1\oplus j\oplus k$ between indices $j,k$. Give $p$
no other edges.

In $P$ take a bare path $Q$ on $0,\ldots,2s-1$ in order and
independent sets $X_+,X_-$ of size $n$ each. For $i=0,1$ use
disjoint designation sets
$$
 D_i^+\subset X_+,\quad |D_i^+|=d+2,\qquad
 D_i^-\subset X_-,\quad |D_i^-|=2 .
$$
Attach each designation to exactly one link vertex on $R_i$,
alternating the two vertices in each list. All other points of
$X_\pm$ are called ordinary. Add disjoint sets $B_0,B_1$ of
$d$ new points each. Join every point of $B_i$ to **all** of
$D_i^+$ and give it no other prescribed neighbour. There are no
edges inside $B_0\cup B_1$. For separation use the two classes
$$
                     X_+\cup B_0\cup B_1,\qquad X_- .
$$
The points of the $B_i$ are never targets. Pick an ordinary
$e\in X_-$, reserve it as a singleton target group, and add the
edge $0e$. This is the only edge from $Q$ to the bulk classes.
It fixes their parity relative to $Q$.

### Path and target classes

Use the following classes from
[Obstruction §§2–3](../../Components/Obstruction.md), spelling
out the features needed for the changed bulk.

1. For each shore take one path-forcing class. Denote its shore
   by $a_0,a_1$ and the other by $c_0,c_1$. Import exactly the
   40-point core with link contacts and signs from
   [Example §§1–2](../../Bipartite/Example.md). The core is
   K₄-free with the link and has all triangles split. A safe
   selection takes at most 32. At 32 it prevents taking either
   $c_j$ by triangles, at 31 at least one of them. On each
   sign there is an independent 32-set in the $a$ rows.
   These are the 24 guards and the eight points of that sign.
   No core point sees both members of a shore.
   For every nonedge $ij$ of $Q$ put a fresh edge in this class
   whose ends see $i,a_0$ and $j,a_1$ respectively. If there are
   $r$ such pairs, finish with $b-1-32-r$ fillers, each seeing
   just one of $a_0,a_1$, divided as evenly as possible.
   Here $r=O(s^2)=o(n)$.
2. Partition the ordinary points of each bulk into groups of
   size at most $t$, using $O(h^2)$ groups including $\{e\}$.
   For each group $D$ of size $\ell$ make a class with a balanced
   binary tree on the target leaves $D$. Each internal split
   contributes one new edge whose ends see all leaves below the
   left and right child respectively. Use $b-\ell$ fillers.
   A singleton uses no tree edges.
3. For each of $+,-$ pair the $R_0$ designations bijectively
   with the $R_1$ designations. Each such pair is a target $D$
   for a new class of $b-2$ fillers only. There are $d+4$ such
   classes.
4. In every target class give each of the four link vertices
   its own distinct filler as a neighbour. Attach every point
   of the class, including tree endpoints, to one of the pairs
   $$
                   2j,\quad 2((j+1)\bmod s)+1,\qquad 0\le j<s .
   $$
   Assign them cyclically through the fillers then through
   endpoints, mates consecutive. Each pair is nonadjacent and
   at odd distance in $Q$.

There are no other prescribed edges. The new points of $B_i$
see an independent set. The singleton $e$ has no tree contact
and no link contact, so $0e$ has no common neighbour. Tree mates
have disjoint leaf sets and disjoint path pairs. The path-forcing
mates see distinct anchors and path points. These checks, and the
single link attachment of each filler or designation, leave only
the imported core and root triangles. Their signing is good and
the prescribed graph is K₄-free.

### Separation with the new points

Apply [Separation §§1–3](../../Components/Separation.md) to
$P_*=P-Q$ with the classes just defined. For a bulk class use
**only its ordinary points** as the expansion target (the lemma's
$D_i$). Use the fillers elsewhere. The external list $E_i$ for a
target class omits precisely its target from the other classes.
All other lists include every external point of $P_*$. Eligible
pairs run across classes, are nonedges with no prescribed common
neighbour anywhere, and obey two exclusions. Forbid pairs between
a target class and its target, and pairs from $B_0\cup B_1$ to
the four designations of $X_-$.

The last exclusion is convenient for $T$. Here are checks of
the hypotheses, uniform for $1\le d\le h^2$.

* There are $O(h^2)$ classes, each of size $O(n)$, and the
  expansion targets have size $n+o(n)$. In $P_*$ the tree
  leaves see $O(\log h)$ ancestors and an endpoint sees at
  most $t$ leaves and its mate. The new complete bipartite
  pieces have maximum degree $O(h^2)$ and $O(h^4)$ total
  edges. All other internal degrees are bounded. Thus there
  are $O(h^{22}\log h)$ edges, maximum degree $O(h^{18})$,
  and at most $O(t\log h+h^4)=o(n)$ points reachable from any
  vertex in one or two steps within $P_*$. The last bound
  follows by following each leaf to its ancestors and their
  leaves, or each endpoint via leaves to their ancestors.
* Every point meets at most two path vertices. A path vertex
  sees $O(h^2 n/s+s+1)=o(n)$ points of $P_*$ by the cyclic
  allocation, nonedge pairs and the bridge. Thus common path
  neighbours exclude $o(n)$ partners per point.
* Each link vertex has all but $O(h^2)$ of its exterior
  contacts in its own path-forcing class. Across two sets of
  $\lceil n/1000\rceil$ vertices using disjoint collections of
  classes, common link neighbours therefore exclude $O(nh^2)$
  pairs. The target bans cost $O(nt)$ pairs by counting from
  the targeting endpoint. The extra ban costs $O(h^2)$.
  Altogether only $o(n^2)$ pairs are lost, leaving at least
  half eligible.
* In an individual required list into a bulk class the target
  ban removes at most $t$ points, and ordinary points have no
  link contacts. Into a target class its own target is already
  exempt from expansion and at most four fillers are link
  neighbours. Into a path-forcing class an external point
  sees at most one vertex of that shore, so at most half the
  fillers up to rounding share a link neighbour. The other
  losses above are $o(n)$ per point in these lists. Each list
  has at least $n/3$ eligible partners.

Fix an outcome from the lemma. It gives bare edges only, maximum
added degree $O(h^3)$ and separation of the two large sets above.
Every set of $j$ listed external points, $1\le j\le3n/1000$,
has at least $10j$ added neighbours in the expansion target.
No witness within a class and its target or the path is spoiled.
The new edges retain triangle splitting and K₄-freeness.

## 4. Safety and high traces

Let $I$ be the exterior part of an ambient-safe set. If
$|I|\le b-5$ even six boundary vertices fit. Otherwise $I-Q$
has at least $4\lceil n/1000\rceil$ points and no added edge.
By separation all but fewer than $\lceil n/1000\rceil$ of
these points lie in one class. Call it dominant.

**Plus bulk.** Count $j$ points of $I-Q$ outside this class,
$r$ shores with $I\cap B_i\ne\varnothing$, and $k$ chosen
link vertices on the remaining shores. There are at most $rd$
selected new points, costing $r(d+2)$ distinct designations.
The $k$ links cost at least $k$ other designations. Expansion
costs at least $10j$ *ordinary* points, disjoint from both
charges. The path contributes at most $s$. Hence
$$
               |I|\le n+s+rd+j-r(d+2)-k-10j
                    = b-2r-k-9j .
$$
Thus $j=0$, and at most $2r+k$ link vertices and one of $v_0,p$
can be added. No top or near set in this class can use any $B_i$.
The minus bulk has the same estimate with $r=0$ and $k$ the
total number of chosen links. The bridge can only decrease these
upper bounds.

**Path-forcing class.** Write $j$ for the other points of $I-Q$
and $k=|I\cap Q|$. Their path selection empties at least
$\binom{k}{2}$ pairs, because any two selected path points are
nonadjacent. Before expansion the class and path thus contribute
at most $b-1+k-\binom{k}{2}\le b$. Each missing filler and each
loss from 32 in the core subtracts one further. Expansion gives
$|I|\le b-9j$, so $j=0$. Every chosen link vertex of this shore
costs a distinct filler, and the number chosen opposite is at
most the core loss by the imported core property.

**Target class.** Exclude its target from the count $j$ of other
points in $I-Q$, and put $k=|I\cap Q|$. With $a>0$ selected
ordinary leaves exactly $a-1$ tree pairs are emptied by these
leaves, one for each branching node in their spanning subtree.
Before filler losses the class and target contribute at most
$b-\ell+(\ell-1)-(a-1)+a=b$, and at most $b-1$ if $a=0$.
For a designated target the bound is $b$ with equality requiring
both designations. Each missing filler costs one in either bound.
Expansion costs at least $10j$ fillers. Since each path vertex
sees at least $\lfloor(b-t)/s\rfloor$ fillers and each filler
sees two path points, the path costs at least $10k$ fillers.
These two losses may overlap. Thus
$$
          |I|\le b+j+k-10\max(j,k)\le b-8\max(j,k).
$$
This forces $j=k=0$. Each link vertex taken costs a distinct
filler.

In the last two cases again at most one of $v_0,p$ can be used.
This proves the exterior bound $b$ and the ambient bound $b+1$.
The set $X_+$ with the even path vertices witnesses sharpness
in either sign. It is independent and one may add $v_0$. Every independent set
in a sign is safe in the original host by bare retention and
triangle splitting, so the classification applies to each sign
separately. A trace of size $b-j$ for $0\le j\le4$ with a nonbulk
dominant class has all but at most $j$ of that class’s fillers.
If minus-dominated, it has all but at most $j$ points of $X_-$. The same holds
in the plus class for $j=0,1$.

## 5. Forcing, both flips and arbitrary supersets

Fix either sign and anchor shore $R_i$. With $Q_e,Q_o$ the even
and odd path vertices, let
$$
 V_* = Q_e\cup(X_+-D_i^+),\qquad
 Y_* = Q_o\cup(X_--D_i^-),\qquad L_*=Y_*\cup V_* .
$$
These are independent parts of sizes $m-d,m$ respectively.
The bridge goes from even to minus. Within the path and bulk
labels only the designations of $R_i$ belong to the two anchor
rows. Hence $L_*\subseteq Z$.

**Transversality.** In a bulk-dominated top the entire corresponding
$X_\pm$ is present. A path-class top uses a path point. A target
top uses an ordinary leaf or both members of a designated pair,
one outside the anchors. Thus $L_*$ hits every top.

**Containment.** Let $L$ be any bipartite outside top transversal.

1. Every path point $x$ occurs alone outside the anchors in a top
   of the path-forcing class of $R_i$. Take $x$, the indicated
   independent core 32-set in the chosen sign, all fillers and
   one endpoint of each pair avoiding $x$. This gives $b$ points,
   so $Q\subseteq L$.
2. No target-class point can belong to $L$. Its two prescribed
   path neighbours have odd distance, giving an odd cycle with it.
3. For each ordinary leaf, that leaf with all its class fillers
   and one available endpoint of each tree pair is a top. The
   singleton bridge leaf also works because the top uses no path
   point. Each designated pair together with its fillers is a top.
   Removing target-class points and anchor contacts leaves just
   the ordinary leaf or the opposite designation, respectively.

This forces $L_*\subseteq L$. In particular $L_*$ is the unique
minimum, and its path excludes independent outside transversals.
For connectivity take the added cross graph specifically on
$X_+-D_i^+$ and $X_--D_i^-$, omitting the new $B$ points. Any nonempty subset of
one part of size $j\le3n/1000$ still has at least $10j$ neighbours
on the other side, because expansion goes into ordinary points.
In any component the larger part must reach $\lceil n/1000\rceil$,
or expanding it contradicts its being larger. Expanding that many
points forces the other part to reach the threshold too. Two
components now violate large-set separation. The bridge joins
this connected graph to $Q$.

**Obstruction.** A repair would give $L=Y\cup V$ as above.
No vertex of $L_*$ can be in both rows, since it has a neighbour
in $L_*$. The restriction to $L_*$ must therefore be one of its
two proper colourings. Putting $Y_*$ in $V$ leaves the lower
trace $Y_*$ disjoint from $K$. In the other flip $V_*\subseteq V$
and $Y_*\subseteq Y$. Consider
$$
                I=V_*\cup D_i^+,\qquad M=V_*\cup B_i .
$$
The first is the top $Q_e\cup X_+$ and is active, since $Y$
contains no point of $V_*$ and cannot use an anchor contact.
The second is a lower trace in $Z$ of size $(m-d)+d=m$.
There are no added edges within the plus class or at the path.
Thus
$$
 K\cap B_i\ne\varnothing,\qquad
 U\cap D_i^+\ne\varnothing,\qquad W\cap D_i^+\ne\varnothing .
$$
Indeed $K$ avoids $V_*$ and both rows must hit $I$. But every
member of $B_i$ sees all of $D_i^+$. Whichever row contains the
required point of $B_i$ fails independence. This is a contradiction
for **every** $L$ and $T$, including additional contacts in either
row. For $d=1$ it is exactly one forced completion against the
three available contacts of $I$.

## 6. Both upper ranks pass on the minimum support

Use $V=V_*$ and $Y=Y_*$. Build an independent row $K_0$ in three steps.

1. Take two designations from $D_i^+$.
2. Add three ordinary points of $X_-$.
3. Add three fillers in every nonbulk class.

Keep all choices after the first two points nonadjacent to the
previous choices and to $B_i$. For $T$ take one point of $D_i^-$
and one further filler per nonbulk class, keeping $T$ independent,
off $K_0$ and anticomplete to $B_i$. The extra separation ban
guarantees this last condition at $D_i^-$. All choices exist.
In any prospective class $O(h^2)$ earlier points and points of
$B_i$ exclude at most $O(h^5)=o(n)$ candidates by added edges.
The prescribed tree contacts do not go to fillers. Within each
pool the candidates are independent and only constantly many
used points need be skipped. All ordinary and filler pools have
$n+o(n)$ points.

Put $U=W=K_0$. These rows avoid $V\cup T$, and $T$ misses $Y$.
By §4, $K_0$ hits every top and every near set, even in the plus
class where it has just two points. Every top missing $V$ has
dominant class other than plus and hits $T$. Together with §5
this proves all upper and triangle tests with these exact rows.

**What is left for the lower rank?** In a nonbulk class or in the
minus bulk the three chosen points hit every lower trace by §4.
A plus-dominated lower trace in $Z$ is confined to $Q$ and the
plus class. It lacks $D_i^+$. With $a=|I'\cap B_i|$ for this trace
$I'$, and $\epsilon=1$ if it uses the other blocker group and
zero otherwise, we get
$$
                 |I'|\le b-(d+2)+a-2\epsilon .
$$
The other group costs its own $d+2$ designations if used and
returns at most $d$. Equality at size $m$ requires $a=d$ and
$\epsilon=0$. In particular **every** such lower trace contains
all of $B_i$.

Take any $q\in B_i$. The support $K_1=K_0\cup\{q\}$ therefore
hits every required trace. It avoids $V\cup T$, and its only
edges are from $q$ to the two selected designations. The active
top $I$ of §5 meets $K_1$ exactly in these two leaves. In either
flip they are in the same colour. This shows the component failure
even after the uncoloured lower hits have all been supplied.

**The precise one-point deficit.** Now $d=1$ and $B_i=\{q\}$.
The only point of $Z-V$ anticomplete to $V$ is $q$. All minus
and nonbulk points have added neighbours in the ordinary plus
set by singleton expansion. Every odd path point sees an even one,
and the other blocker sees the opposite designations in $V$.
Moreover $F_0=Z\cap(V\cup T)$ has no blockers, no minus points,
and at most one filler in each nonbulk class. Any independent
set of size $m-1=b-3$ there must be plus-dominated by §4
(the nonbulk count would require all but three fillers). Then
$j=0$ in that estimate, so the set lies in $V$ and equals $V$.
In particular there is no independent $m$-set in $F_0$.
The only forced lower pin from §2 is $q$, and it is anticomplete
to $V\cup T$. No top contains $q$ by §4. The one-row test in
§2 fails because $I$ has empty intersection with
$P-((V\cup T)\cup N_J[q])$.

## 7. Finite replay and scope

Run at repository root with Python 3.10+ and assertions enabled.

~~~sh
set -e
python3 -B RamseyRelative/Parallel/03-frontier/replay.py
python3 -B RamseyRelative/Parallel/03-frontier/plant.py
~~~

[Checks.txt](Checks.txt) contains stdout. These checks require no
solver. All 191,314 assignment comparisons agree. The proof in
§§3–6 uses the paper separation lemma and does not depend on the
finite runs.

[replay.py](replay.py) gives the full inputs as `CASES` (order,
edge list and two anchor rows). These are **abstract one-sign**
controls. It enumerates all independent subsets and all induced
ranks, verifies triangle-freeness and anchor tests, computes
$\tau$, and lists all ordered covers of every bipartite support
by component flips. Each isolate can be in either row or both.
The list is checked against the Cartesian square of all independent
rows in the allowed region. It retains $Y,V$ hitting the tops
jointly, all normalized independent $T$ with $V\cup T$ hitting
the tops, then all $U,W$ off $V\cup T$. It compares upper-only
and full outcomes **per assignment** with the independent site
formula in §1. This includes the reverse flips, overlaps and
larger supports that fail the capacity bound. The matching shortcut
for $R$ is applied only to the disjoint frontier split.

| Output | Meaning |
| --- | --- |
| `YV`, `minimum`, `live` | All top-covering pairs, those on minimum supports, those with $\lvert V\rvert<m$ |
| `extraPins` | Live triples $Y,V,T$ passing the two internal rank bounds with a lower pin beyond the completions of $V$ |
| `singleRow` | Instances of the one-row equivalence checked against full feasibility |
| `tested`, `upper`, `full` | Assignments checked, passing all upper tests, passing all tests |

In `pin` the singleton projections force the path $0,1,2$.
The viable flip has $V=\{1\}$ and point 3 completes it. The active
top $\{1,4,5,6\}$ has every available point adjacent to 3.
Of the 24 assignments passing the upper tests, none passes the lower test.
The `open` control deletes 3 and relabels, and has 12 full
successes. The `swap` control exercises a new pin from a tight exchange. The `empty`
and `extend` controls exercise the two outcomes of the one-row
criterion.

[plant.py](plant.py) uses the indicated $(n,s,t,d)$ inputs, the
repository core and tree routines, and a small fixed connected
cross graph in place of random separation. For each skeleton it
checks marking by common neighbours, K₄-freeness, splitting, the
plus-class blocker and link budgets, and all four orientations.
It verifies the path and target witnesses, connectivity, sizes,
both flip obstructions, the two-leaf component, upper hits on
the displayed tops and every single deletion from them. The top
and deletion counts include orientations. These small skeletons
are **not** asserted to have the global cap or a complete top list.

**Scope.** The stated implication and its stronger upper-feasible
version are false. The deficits here are unbounded as $h$ grows.
This does not locate a sufficient smaller threshold, settle changed
anchors or different site graphs, or require a live route,
criticality or extremality. The result is a mathematical existence
proof with finite controls, without a Lean formalisation or any
change to the numerical work.
