# The row at t can have any positive cost

**Theorem.** Fix integers $1\le k\le d$. There are connected finite
$K_4$-free graphs of arbitrarily large exact safe cap $C$, with all
labels terminal, one good signing and one alternating boundary, for
which **on each of the eight orders** the following minima hold.

| Allowed repair after deleting $xv$ | Minimum $\lvert T\rvert$ |
|---|---:|
| Keep the two ordered anchors, free the other five rows | $k$ |
| Additionally require $T\subseteq E$ | $d$ |

In particular $\tau=k$. The choices $(2,2)$ and $(1,d)$ give a
counterexample to singleton sufficiency and an arbitrarily large
separation for the restriction to $E$, respectively. Both upper bounds
even allow $Y=\varnothing$ and $U=W$. All four outside bipartite
minima are two, with no independent outside transversal. No saturation
or criticality hypothesis is used.

This is an asymptotic **paper construction** with local computational
controls. The same graph and signing work throughout. The rows may be
chosen separately on each order. There is no claim about every signing
or live route. The first remaining implication for this edit is whether
the four outside hypotheses with the four independent blockages imply
$\tau<\infty$. The construction proves no failure of unrestricted repair.

## 1. Why the direct packing fails, and what replaces it

Use [Split](../../Alternating/Split.md), [Seven §1](../../Private/Seven.md)
and the [synthesis](../24-synthesis/README.md). Put $b=C-1$.
On a single side the exterior $J$ is triangle-free. Tops, nears and
lowers are all independent sets of sizes $b,b-1,b-2$. The root gives
$\alpha(J)\le b$. The two individual anchors hit tops and their union
hits nears. In particular every near missing $A$ is maximal in $J-A$.
Throughout the fixed rows are $A,A'$ at $x,z$ and the remaining edges
are $xy,yz,zv,yt,uv,vw,wt,tu$. The site masks $yv$ and $xvt$ require
$Y\cup V$ on tops and $A\cup V\cup T$ on nears. We have
$V\cap A'=\varnothing$ and $Y\cap(A\cup A'\cup T)=\varnothing$.

Suppose a full family of nears missing $A$ consists of a core $L$
and every choice of one end of each edge of a disjoint matching
$\mathcal M$ outside $L$. It passes $xvt$ exactly when $V\cup T$
hits $L$ or the two independent rows take opposite ends of some
matching edge. Otherwise choose an available endpoint on every edge.
For $L\subseteq A'$ the core hit has to come from $T$.

There is a rigidity here. In $P-A$ the support of this family equals
the set of points with **no** neighbour in $L$. Indeed both endpoints
of every pair occur. For any additional such point choose a nonneighbour
on each edge, possible by triangle-freeness. It would extend a near to
a top missing $A$. Thus if $L\subseteq A'$ every support contains
$A'-A$, which is nonempty as soon as there is such a near. If the pairs
avoid $A'$ this forces $L=A'-A$. Even if anchor endpoints are allowed,
any $c\in A'-A$ gives $T=\{c\}, V=N_J(c)$ passing **all** $xvt$ and
$vt$ tests by maximality. It need not pass the other tests.

More generally, with the other rows fixed and their tests passed,
$T$ has to be an independent transversal off $Y\cup U\cup W$ of
the tops missed by $V$ and the nears missed by $A\cup V$. These are
exactly its remaining requirements. An inclusion-minimal choice has
a private such trace at each point. One can also weight families
requiring a hit, giving each nonnegative weight and bounding the sum
at a label by one. Summing gives a lower bound on the number of hits.
The common anchor contacts limit the direct packing above.

We instead **condition on $V$ meeting a target $B$**. A core may now
also contain points adjacent to *every* point of $B$. Such points are
unavailable to $V$ under that condition. We force the condition for
at least one target by using $yv$ on two particular tops. This permits
disjoint supports for the conditional demands. The extra points also
let us control all omitted contacts of an anchor.

## 2. Outline of the witnesses

Index the links by $0,1,2,3$ in shores $\{0,1\},\{2,3\}$. An order
is $(i,s)$ with sign $s$ and second anchor $i$ at $z$. Its mate
$l=i\mathbin{\mathrm{xor}}1$ is at $x$. The rows are their actual
signed exterior contacts. A top support $P_\Theta$ for shore $\Theta$
contains **all** exterior contacts at its two links in the ambient
graph, together with one global bare edge $q_0q_1$ having no boundary
contacts. All constructions use the same labels. We will have the
following properties.

* In each order $K_i^s\cup\{q_0\}$ and $K_i^s\cup\{q_1\}$ are tops,
  with $A'\subseteq K_i^s\subseteq A\cup A'$. Partition $K_i^s\cap A$
  into targets, and use the singletons $\{q_0\},\{q_1\}$ as two more.
* For each target $B$ there are $d$ families as in §1, with cores in
  $A'\cup\bigcap_{v\in B}N_J(v)$. The first $k$ trace supports are pairwise
  disjoint for this target, except that for $B=\{q_j\}$ they share
  $q_{1-j}$. Each of the $d$ trace supports meets $E$ just in its own
  private point. Neither $q$ point lies in $E$.

**Lower bounds from these properties.** Suppose $|T|<k$, or
$T\subseteq E$ with $|T|<d$. If $V$ meets a target, $T$ must meet
every trace support for it by the matching rule. Thus $V$ misses
$K_i^s\cap A$ and hence all of $K_i^s$. If $V$ takes $q_j$ then
$T$ must take $q_{1-j}$, excluding that point from $Y$ by $yt$.
It is already excluded from $V$ by independence. This loses $yv$ on the
other top. If $V$ takes neither point then $Y$ alone would have to take
both. This proves both lower bounds irrespective of $U,W$ and without
assuming $Y$ empty.

## 3. The top supports

Start with root $r$, bare edge $rp$, spokes of colour equal to the
shore index, and cross links of colour $1\oplus u\oplus v$ on local
indices $u,v\in\{0,1\}$. These are all the boundary edges. Edges called
bare below will be checked to be outside all triangles. A coloured edge
is marked and kept just on its assigned sign.

### The old cores and new mates

Use two disjoint copies per shore of the 40-point core of
[Example §§1–2](../../Bipartite/Example.md), as in
[15 §2](https://github.com/Drefetr/open-math-agents/blob/6ffb64189c5b13884111468b3f4497d4f8a77c31/RamseyRelative/Parallel/15-three/README.md).
Here is the recipe and the part of its verification needed below.
For own links $a_u$ and opposite links $c_v$, take $h_{tuj}$ with
$t,u$ bits and $0\le j<4$. Give it a spoke to $a_u$ in $t$, and for
$j<2$ one to $c_j$ in $u\oplus j$. For $j<2$ put $h_{t0j}h_{t1j}$
in $1-t$. Match $h_{0uj}$ to $h_{1,1-u,\bar j}$ by a bare edge,
where $\bar j=1-j$ for $j<2$ and $j$ otherwise. For each $u,j,v$
with $\max(j,v)\ge2$ make a guard bare at $a_{1-u}$ and form a
triangle with $h_{0uj},h_{1uv}$. The latter edge has colour 0 and the
guard edges have colours 1 and 0 respectively.

The triangle and $K_4$ check is exactly that of Example §1 on this
piece. Copies meet just at the boundary. Each core gives at most 32
safe points by the eight bare pairs. At equality all guards are used
and all chosen $h$ have one $t$. Indeed in slots $(u,j)$ indexed by
their 0-end, taking 0 forces 0 at $(1-u,\bar v)$ whenever
$\max(j,v)\ge2$ by the guard triangle. These implications are
bidirectional and connect all slots via columns 2 and 3. Hence both
opposite links are prohibited by triangles at equality. Choose the 24
guards and eight $h$ of colour $t=s$ for the own-shore top. They are
independent on $s$.

In the **other** top support, just the $h$ touching that shore occur.
For each such $h$ touching one link give it a new mate by a bare edge,
the mate bare at the other link of that shore. These new points see
only two nonadjacent vertices. The old bare pairs here touch opposite
indices with equal spoke colour on this shore. Each resulting path
of four vertices contributes at most two by the two new end edges.
Choose both end-edge slots as follows. Always take the new mate at
$i$. In the other slot take the old $h$ at $i$ if its spoke is $s$,
and its new mate at $l$ otherwise. All selected old $h$ here have
the same column and own index within a copy, and no edge between the
two possible $t$ values. This includes every signed contact at $i$.

### Helpers and targets

At each link $i$ put $D=4k+1$ pairs $d_{i,j,0},d_{i,j,1}$ with
$j$ modulo $D$, having spokes in their last colour. Join each pair
in colour 0. Give it a guard bare at $l$, joined to each endpoint
of colour $t$ in $1-t$. Each triple contributes at most two by its
triangle. Select the guard and the endpoint of colour $s$.

For each marked contact $h$ at $i$ of colour $1-s$, assign a list
of $2k$ helpers $d_{i,j,s}$ and join $h$ to them in $s$. Use indices
$0,\ldots,2k-1$ for the old contacts, and the next $2k$ cyclic
indices after $m$ for $h=d_{i,m,1-s}$. No edge is requested in
both directions. At a fixed link the old contacts of one colour are
ambient-independent by the indices of the two kinds of core. The new
contact edges run between opposite colours at that link. No triangle
on exterior contact points uses a new helper edge, since its new
endpoint works at only one link, its contact neighbours there have
one colour, and its own guard sees just its own pair and the mate link.
The triangles at the link and on the guard split and have no fourth
common neighbour. These edges preserve the chosen signed tops. In
particular every old point selected at a link in this shore has
a bare or colour-$s$ spoke there.

Use a large primary pool $U_i^*$ of private bare contacts at each $i$
(the star distinguishes it from the site row). There will also be
private secondary pools $S_g$ at $i$, marker points $m_{i,j}$ bare
at $i$ for $0\le j<k$, and bare guards at $i$ for §4. At each link
partition the secondary contacts into three groups, taking a third
of each $S_g$ in each group and putting the markers and §4 guards
in the first. Another bare pair $e_g$ per family at $i$ has one
endpoint bare at each of the two **opposite** links. In that opposite
shore top choose the end at the second anchor, budgeting one per pair.

Select all remaining single bare contacts on the shore, including
both primary pools, all secondary groups and the auxiliaries below.
This and the previous choices define $K_i^s$. For now omit the
auxiliaries. Target the primary pool at $l$ as a whole, each secondary
group at $l$ as a whole, and every other selected contact at $l$
individually. Include the two singleton $q$ targets. The pool and
group targets have no neighbours inside $P_\Theta$. No $e_g$ endpoint
or old point of the other shore's cores is a first-link target.

One final provision makes the list closed. Call an edge visible if
bare or of colour $s$. For a first-link singleton target $a$, whenever
a visible neighbour $h$ in $P_\Theta$ misses $i$, it is a marked
contact at $l$ of colour $1-s$, by independence of the signed row at
$l$. For each such $(i,h)$ put $2k$ auxiliary vertices $w_{i,h,j}$
bare at $i$ and join each to $h$ in $s$. Their marking is witnessed
in §4. Include these vertices in the tops and target them individually
when at the first link. No further provision is needed since these edges
cross the two links. A new $w$ has just $h$ as a neighbour in this
support. The colour is absent on the side selecting $h$ at $l$.
If $h$ is in another top support then $w$ is outside that support.

Thus the target counts are fixed in terms of $k$, independent of
pool sizes. The §4 guards go into existing groups and create no new
target or internal top edge. Let $b$ be the top budget, summing
the indicated bounds, one per remaining single contact and one for
$q_0q_1$. Equalize the two budgets by padding primary pools. The
displayed selections attain $b$ with either $q$ point on their sign.

## 4. Planting the conditional nears

For each $(i,s,B)$ make $d$ families $g$ indexed by $0\le u<d$.
Write $j=u\bmod k$. For the primary target $U_l^*$ **use the same
$d$ families for both signs**. Their recipe has no coloured edges
and no sign dependence. No other identifications are needed.

For each $g$ take a core containing

* the marker $m_{i,j}$ and the private $S_g$ bare at $i$, with one
  point $p_g$ of $S_g$ bare at $p$ as well,
* a private independent filler pool $F_g$ with no boundary contact,
  joined completely by bare edges to $B$,
* for a target $\{q_t\}$, also $q_{1-t}$.

The $p_g$ give the entire row $E$ on both signs. Use $e_g$ as one
matching edge. The next step accounts for vertices whose adjacency
to the target prevents sampling edges to the fillers.

Let $H_g$ consist of all ambient neighbours of $B$ in $P_\Theta$,
omitting the $q$ mate already included. These lists include the
auxiliary edges. They are empty for the nonsingleton targets and
the two $q$ cases. Otherwise write $B=\{a\}$. For each $h\in H_g$
put two helpers $y_0,y_1$ into the core by the following rule.

1. If $ah$ is coloured $1-s$, use two fresh points without boundary
   contacts, each joined to $a,h$ in $s$.
2. If $ah$ is visible and $h$ sees $i$, its spoke there is of colour
   $1-s$ since the planted top includes all of $A'$. Use positions
   $2j,2j+1$ of its helper list at $i$, numbering from zero.
3. If $ah$ is visible and $h$ misses $i$, take the auxiliaries
   $w_{i,h,2j},w_{i,h,2j+1}$.

In all three cases $hy_t$ has colour $s$. The helpers are distinct
within this family and outside $H_g$. To see the only possible
list collision, case 2 occurs at most once for fixed $a$. An old
own-core $h$ target has at most its bare partner of this kind, since
the other cross-index edge and edges to guards across the links have
colour $1-s$. A core guard or a guard of a $d$ pair has just one
visible opposite-colour neighbour at $i$. A path mate or an auxiliary
has at most its one original neighbour. A $d$ target has just its
guard across the links, invisible. For the guard of a $d$ pair the
cyclic assignment skips the pair's index. No case-3 helper is next
to $a$ since its only contact inside the support is $h$. Reuse across
different targets is allowed.

Adapt the guarded pair of
[16 §3](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Separation.md).
For this $h$ make one fresh matching edge $z_0z_1$ of colour $s$.
Join both ends to $h$ and each $z_t$ to $y_t$ in $1-s$. Give it
two fresh guards in the core, each bare at $i$ and joined to both
ends in $1-s$. Use no other prescribed contacts there. Complete the
matching with private plain bare pairs without boundary contacts
until core size plus edge count equals $b-1$. Write $M_g$ for the
pool of **plain endpoints**. The near support $P_g$ consists of
the core, all matching endpoints, **and** $H_g$. The trace support used in §§1–2 excludes $H_g$.
Those extra labels are needed only for the upper count.

**Triangles and independence.** At each guarded pair the triangles
are $hy_tz_t$, $hz_0z_1$ and the two guard triangles. They split
and have no fourth common neighbour. In particular every auxiliary
edge is justified by at least one case-3 use. The auxiliary sees
its link, the point $h$ missing that link and individual ends of
different pairs. The fresh case-1 helpers see just $a,h$ and one
end missing $a$, giving also the split triangle through $ah$.
These checks exhaust the new triangles. The filler targets are
ambient-independent, each $e_g$ has separate boundary neighbours and
the distinguished points of $p$ are mutually nonadjacent. The new
guards have no neighbours in their own top support. This verifies
the prescribed markings and $K_4$-freeness.

On $s$ the core points are in $A'$ or see every point of $B$ on
this sign. They form an independent set, since those at $i$ are in
one row and the others have no selected edge to the core. The only
edges on the core and matching endpoints in this side are the
matching edges. Nothing there meets $A$. Thus every endpoint word
gives a near missing $A$ once the supports are protected. For a fixed
target the first $k$ copies have different markers and use disjoint
helper positions. All other trace labels are private, apart from the
stated $q$ exception. Each trace support meets $E$ just at $p_g$ because
no ordinary secondary point is in $H_g$. These are the properties
of §2.

**Ambient budget for $P_g$.** Count one per core label and one per
edge. Group the two guards with their edge for a budget of three.
Taking both ends loses both guards by triangles. Equality needs both
guards and one end. Charge each extra selected $h$ to a deficiency
in its group or, at equality, to the missing $y_t$ forced by the
triangle $hy_tz_t$ at the selected end. These charges are disjoint,
even if the links are omitted. This gives at most $b-1$. Losses in
$S_g,F_g$, at the marker and on $e_g$ are all still available to
subtract. In particular at equality both pools and the marker are full.

## 5. Separating the supports

Here are the simultaneous sampling details. The complete joins
$F_g$ to $B$ have unbounded degrees. We handle them explicitly before
using the sparse triangle-deletion argument of 15 and 16.

Write $L$ for the total number of families, a constant for fixed
$k,d$. Set $n=h^{20}$ with integer $h$ sufficiently large. Initially
give each primary pool $n$ points. Give each $S_g$ a multiple of
three within three of $\sigma n$, and each $F_g$ size
$\lfloor\phi n\rfloor$, where
$$
 \sigma=10^{-5}/(L+1),\qquad \phi=10^{-6}\sigma/(L+1).
$$
After top equalization the primaries have between $n$ and $1.01n$
points, $2n\le b<2.02n$, and each $M_g$ consists of between $1.9n$
and $2.02n$ pairs. Indeed the remaining counts per family, apart
from those plain pairs, are constant or the two specified pools.

Reserve finitely many points in advance for the rows of §7 and
exclude sample edges between any two of them. The number is bounded
in terms of $k,d$ only. Use ordinary primary points, ordinary
secondary points away from $p_g$, and one filler per family as
needed. Include the markers and $p_g$ among the reserved labels.

### Private neighbours

Call the members of all $F_g$ fillers, excluding the separate case-1
helpers. Give each filler in $F_g$ 20 private ordinary neighbours
in a primary pool of **each shore** and 20 in **each** $S_f$ with
$f\ne g$. Use bare edges, globally distinct destinations, outside
its target $B$ and away from reserved and distinguished points.
For its own shore use $U_i^*$, for the other use either primary.
At most $20L\phi n$ places per pool are requested. At most a third
of any other secondary pool is in the target. Every destination
had only its link and possible filler neighbours. Thus all these
assignments are possible and create no triangle. No assignment
is internal to a protected support. In particular an ordinary
secondary point of $S_f$ belongs to just its top support and $P_f$.

### Eligible samples and tests

On the exterior use only nonedges without a common prescribed
neighbour anywhere in the graph. Forbid pairs in any common top or
near support and the reserved pairs above. Allow samples at a filler
of $F_g$ **only** to the associated top support $P_\Theta$.
This restriction is important. No triangle with two sampled edges
can have a complete-join edge $vb$ ($v\in F_g,b\in B$) as its
third edge. The other sampled neighbour of $v$ would be in
$P_\Theta$, where sampling to $b$ is forbidden. After disregarding
complete-join edges, the prescribed graph on the exterior has
bounded degree depending only on $k,d$, including the private
assignments.

Set $\epsilon=\phi/[10^5(L+1)]$, $e=\lceil\epsilon n\rceil$ and
$\delta=10^{-4}/(L+1)$. Use these tests.

1. Require an edge between every two $e$-sets in distinct $M$ pools,
   and between every $e$-set of $M_g$ and every $e$-set of a primary
   pool or of another $S_f$. Also require an edge between every two
   $\lceil\delta n\rceil$-sets in primary pools on opposite shores
   **after** removing the private destinations.
2. For each top support, require expansion from nonfiller outsiders
   into its primary pools, up to $0.01n$ sources.
3. For $P_g$ with shore $\Theta$, require expansion from nonfiller
   outsiders off $P_\Theta$ into $S_g$ and from nonfiller outsiders
   in $P_\Theta-B$ into $F_g$, each up to $\phi n/100$ sources.
   The points of $B$ already see all of $F_g$.

Expansion means at least 20 distinct new neighbours per source in
aggregate. In tests 2 and 3 an outsider is an exterior label outside
the support being tested.

**Eligibility.** In test 1 the plain matching endpoints have no
boundary or filler contacts, and occur only in their own near
support. The two unassigned primary pools across shores have
different link contacts and no common filler neighbour, since a
primary target uses just one link. Thus each test has $\Omega(n^2)$
eligible pairs, even with the reservations.

In test 2 an outsider has no link contact on the shore in question.
No primary lies in a near support. Through a complete join a source
could rule out one whole primary by being a private destination of
one filler. It cannot do that to both. Indeed it belongs to no
target on this shore and has at most one private assignment.
After dropping all private destinations from the two destination
pools, at least $0.9n$ partners remain, allowing bounded losses for
ordinary prescribed adjacencies and reservations.

In the first expansion of test 3 the same argument applies to the
ordinary points of $S_g$. They are in no other near support or
other top support. A source off $P_\Theta$ has no contact to $i$
and cannot be in a target on this shore. Its one possible private
assignment excludes at most a third of $S_g$ through that filler's
target. After dropping private destinations and distinguished points
at least $\sigma n/2$ partners remain. In the second expansion the
source cannot see a point of $B$, since such neighbours within
$P_\Theta$ were put in $P_g$, including the exceptional $q$ mate.
A filler belongs only to $P_g$ and has no boundary contacts. Its
private destinations are ordinary labels having no neighbours in
$P_\Theta$ among other nonfillers. Each source can itself be a
private destination at most once. Thus at least $\phi n/2$ partners
remain. This is why the guards for $H_g$ were needed.

**Simultaneous existence.** Sample eligible edges independently at
probability $h^{-19}$. In test 1 the means are $\Omega(nh)$ against
$\exp(O(n))$ choices. For a set of $t$ expansion sources exclude any
$20t$ destinations. The remaining mean is $\Omega(th)$ by the
eligibility margins, against $\exp(O(t\log h))$ choices including
the exclusions. Binomial lower tails give at least half of all
these means simultaneously with probability tending to one. The
maximum sampled degree is $O(h)$ with the same probability.

Delete every sampled edge in any triangle. No triangle has just
one sampled edge. For clarity, expose the sampled star of a vertex,
of size $O(h)$. The other sampled edges inside it or between it
and the bounded prescribed neighbourhood of the centre have
conditional mean $O(h^2h^{-19})$. The fourth factorial moment bound
$O(h^{-68})$ and a union bound give at most three at every centre
with high probability. Here the prescribed neighbourhood omits
complete joins, justified above, and only exterior triangles need
consideration. The probability some star contains two vertex-disjoint
bounded-degree prescribed edges among its sampled neighbours is
$O(n^3h^{-76})=o(1)$ by counting centres and pairs of edges.
Otherwise all such edges meet the two endpoints of any one of them
and hence number $O(1)$. These bounds lose $O(1)$ edges per star,
preserving the large tests and the positive counts after every
destination exclusion. Fix a successful result. All added edges
are bare and the prescribed triangles and protected witnesses are
unchanged.

## 6. The whole safe cap

Let $I$ be the exterior part of an ambient-safe set. It avoids all
added edges. For $|I|\le b-5$ even six boundary points fit. Otherwise
there are just two cases.

**Some $M_g$ supplies at least $e$ points.** By test 1 all other
$M$ pools, all primaries and all other secondary pools supply fewer
than $e$ each. Thus the number $t$ of nonfiller outsiders of $P_g$
is at most $(2L+4)e+O_{k,d}(1)<\phi n/100$. Count the filler
outsiders separately as $f$. They cost $20f$ missing points in
$S_g$ by the private assignments. Of the nonfiller outsiders,
those off $P_\Theta$ cost 20 times their number in $S_g$. Those
in $P_\Theta$ cost 20 times their number in $F_g$, since if even one
belongs to the target then the whole pool is lost. Thus the loss
in the two ordinary pools is at least $\max(20t,20f)$, allowing
all overlap with the private charges. By the unused losses in §4,
$$
 |I|\le b-1+t+f-20\max(t,f).
$$
Hence $t=f=0$.

**No $M_g$ supplies $e$ points.** All nonprimary pools together now
supply fewer than $0.001n$ points, by the sizes in §5 and the
constant number of exceptional labels. At least one unassigned
primary pool supplies $\lceil\delta n\rceil$ points. On the other
shore both primaries after removing private destinations supply
fewer by test 1. Thus the top support of the first shore has fewer
than $0.01n$ outsiders, including all omitted private destinations
in this estimate. Again call their nonfiller and filler counts $t,f$.
Test 2 and the private assignments cost at least $\max(20t,20f)$
points of its two primary pools. Now
$$
 |I|\le b+t+f-20\max(t,f),
$$
again forcing $t=f=0$.

It remains to pay for the **actual boundary**. At most one of $r,p$
can occur. In a top support, each own link used costs a separate
primary point, and even one opposite link costs at least one unit
in each of the two own cores, paying for up to two opposite links.
In a near support at $i$, taking $i$ costs a point of $S_g$ away
from $p_g$, taking $p$ costs $p_g$, and taking both opposite links
costs the $e_g$ unit. These are disjoint losses. Two boundary points
are free at budget $b-1$. Without $r$ these can be the mate and
one opposite link. With $r$, the mate and an opposite link cannot
both occur because of their triangle with $r$. This proves the
ambient bound $b+1$ even for selections not independent in either
side. The planted tops plus the root attain it. The graph is
connected. In particular each plain matching endpoint reaches
primary pools by test 2, and all other pieces have paths to the
boundary already or via the targets.

Every signed independent trace is safe, so the counts apply on each
sign separately. Every top is in a top support at equality and uses
one $q$ point, all primaries there and all ordinary secondary pools
there. The two planted tops for the chosen shore project outside
its anchor union to the separate singletons $q_0,q_1$. Thus the
outside edge works and no independent set outside works. Original
mixed nears must still meet $E$ by adding $p$ and the two nonadjacent
links on their old side otherwise. In particular the construction
does not impose an artificial substitute for the opposite link rows.

## 7. Repairs, including the lower rank

Fix any order $(i,s)$ on shore $\Theta$ with mate $l$. Use the
reserved points of §5. Set $Y=\varnothing$. For $U=W$ take three
ordinary points from every $S_g$, away from distinguished points.
For $V$ take the following.

* One primary point at $l$.
* In every family based on the opposite shore, one ordinary point
  of its $S_g$ different from those above.
* In every family based on $\Theta$ except the $d$ families at
  $i$ targeting $U_l^*$, one point of $F_g$.

Take $T$ to consist either of the $k$ markers at $i$ or of the
$d$ points $p_g$ of the excepted families. Use distinct points
where required. These rows are independent. In particular the
selected fillers miss the one selected primary since its targeting
families were excepted. Their targets are on $\Theta$ and they
have no private assignments into the reserved points. The exclusion
on sampled edges preserves these checks. The primary at $l$, the
opposite secondary points and the fillers all avoid $A'$. This and
the specified disjointness verify every site edge.

At ranks $b,b-1,b-2$, §6 puts the trace inside one support. In a
top support it loses at most two single secondary points, and in
a near support at most one. Thus $U=W$ hits all three ranks.
$V$ hits all tops through the primary at $l$ or the opposite
secondary points. For a near missing $A$, the top support of
$\Theta$ is impossible since it would have to lose the whole primary
at $l$. In the opposite top support at least one of the many
reserved $V$ points survives. In a near support equality is
necessary, so all ordinary secondary points, fillers and its marker
occur. This gives a $V$ hit except possibly in the excepted families,
where either version of $T$ hits.

All independent site masks of size at least two using $u$ or $w$
are therefore paid, including the sole four-set $xzuw$. The other
pairs use an anchor or $V$. The other triples are $xzt$ and $xvt$,
paid by the original shore and the preceding near check respectively.
This is the exact test $|I|+\alpha(J[P-\bigcup_{v\in I}R_v])\le C$
for every independent site set $I$. The output has order $N+1$
with $J$ induced. We used safety only on the original graph. Together
with §2 this proves both claimed minima.

For completeness zero is attained too. Keep the boundary, two
cores per shore and their path mates, the global $q$ edge and equal
large primary pools alone. Omit the helpers, auxiliaries and all
near families. The top calculation and witnesses of §3 are unchanged
with the omitted terms removed. Apply just the opposite-primary test
with threshold $\lceil10^{-4}n\rceil$ and test 2 of §5, with no
fillers or private assignments. The same bounded-degree sampling and
second case of §6 apply. Choose three primary points per link for
$U=W$ and two different primary points per link except $i$ for $V$,
protecting all these choices as before. Use $Y=T=\varnothing$.
Every top or near loses at most one primary and every lower at most
two. The same masks pass. The outside minima are again two and
both contact costs are zero.

## 8. Witnesses, checks and provenance

To specialize the proof to a two-contact example take $k=d=2$.
For example at second link 0 on sign 0, take the primary at 1 for
$V$, and use the points specified in §7 on all families. The two
families excepted there are exactly those for $U_1^*$ at 0. The
two contacts $m_{0,0},m_{0,1}$ can be replaced by the two $p_g$
of those same families. More generally the $u$-th excepted family
has every planted trace missed by $A\cup V$ and paid just by
$m_{i,u\bmod k}$ or just by $p_g$ in the respective rows.
This exhibits private traces for both minima. The lower bound
against **changing** $V$ comes from §2.

All discretionary choices of labels can take the first available
indices in the displayed order, with primary padding at the larger
index of a shore. The existence proof also gives a terminating, very
inefficient deterministic specification if a single graph is desired.
Increase $h$ starting with sizes meeting the stated margins, and at
each size enumerate subsets of the eligible pairs in binary order.
Keep the first triangle-preserving subset satisfying all three tests
of §5. The tests are finite and §5 proves eventual success. This
selection is not required to run the local controls.

**Finite controls.** [control.py](control.py) uses only standard
Python. It regenerates the site masks, tests the conditional two-row
matching rule through five edges, checks the local guarded loss and
the equality words of the old core, and builds the prescribed
pieces in four cases. It uses six points per secondary pool, one
filler per family, and primary padding for equal budgets. It counts
the isolated plain pairs symbolically via the positive residual
$b-1$ minus the core size and the number of other pairs. It
recomputes markings by common neighbours and checks triangle
splitting and absence of $K_4$. On all eight orders it checks
the two top witnesses, the target partition, the induced matching
and avoidance conditions for the full near families, disjointness
of the first $k$ trace supports up to the $q$ exception, and the
specified row choices on the rigid pools. Here the rigid pools are
those proved full at equality in §4 and §6.

| $k$ | $d$ | Families | Vertices built | Edges built | Triangles |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 956 | 20,924 | 63,094 | 14,596 |
| 1 | 2 | 1,912 | 41,280 | 165,862 | 28,636 |
| 2 | 2 | 3,640 | 77,892 | 312,874 | 53,676 |
| 2 | 3 | 5,460 | 116,328 | 584,850 | 80,020 |

These counts precede the private assignments and sampling of §5.
The small pool sizes do **not** give capped instances of the theorem.
The global separation, cap and negative statements about arbitrary
row choices are paper arguments. There is no computational
infeasibility claim, solver assumption or new Lean result.

Run from the repository root. The transcript [Checks.txt](Checks.txt)
was produced with Python 3.12.16.

~~~bash
set -eu
here=RamseyRelative/Parallel/27-contact
out=$(mktemp)
python3 -B "$here/control.py" > "$out"
diff -u "$here/Checks.txt" "$out"
~~~

**Source.** The refreshed
[research/rr-24-synthesis](https://github.com/Drefetr/open-math-agents/tree/11e151991283a453d6fa95bc38288f297f328b7a/RamseyRelative/Parallel/24-synthesis)
was exactly `11e151991283a453d6fa95bc38288f297f328b7a`, unchanged
from the reference. The previously absent `research/rr-27-contact`
started there. Git transport failed TLS verification. Work used the
GitHub connector and an isolated sparse copy with blob hashes checked.
The only additions are under `RamseyRelative/Parallel/27-contact/`.
Earlier reports were read separately at the [ledger](../24-synthesis/Sources.json)
revisions.

| Input | Revision |
|---|---|
| 15, projected near tests and guarded cores | [6ffb64189c](https://github.com/Drefetr/open-math-agents/tree/6ffb64189c5b13884111468b3f4497d4f8a77c31/RamseyRelative/Parallel/15-three) |
| 16, last row, pivot and matching separation | [e1f3fba8e3](https://github.com/Drefetr/open-math-agents/tree/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge) |
| 21, individual requirements and the paired seed | [50414e359e](https://github.com/Drefetr/open-math-agents/tree/50414e359ec3c5f801335f228e443a14757b42da/RamseyRelative/Parallel/21-search) |

The paired seed of 21 and [Matching](../24-synthesis/Matching.md)
illustrate why counting individual indispensable requirements alone
cannot yield this cost bound.
