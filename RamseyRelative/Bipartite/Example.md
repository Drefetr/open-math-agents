# Any triangle-free graph can be forced into every outside transversal

Consider the [direct seven-site graph](../Private/Seven.md), keeping the two
original rows on one shore as the rows at $x,z$. Write $b=C-1$. For a
chosen sign, $J$ is its exterior on $P$, the $N-6$ vertices outside the
root, its bare neighbour and the four link vertices. A top is an
independent $b$-set in $J$.

**Proposition.** Let $F$ be any nonempty finite triangle-free graph
with $q$ nonedges, $m\ge5$ and $t\ge1$. There is a K₄-free host
with a good signing, of order and exact safe cap
$$
       N=166+2m+8tq+t|F|,\qquad C=73+m+3tq+t,
$$
with the following properties on **both signs and both shores**.

* The region outside the two original anchors contains the blowup
  of $F$ with independent bags of size $t$. A subset of this region
  hits all tops **if and only if it meets every bag**. Each bag occurs
  as the entire outside projection of a top. Every top contains a
  whole bag.
* There is an independent $(C-3)$-set outside the anchors.
* An outside independent transversal exists exactly when $F$ has
  no edges. The direct seven sites with those anchors succeed exactly
  when $F$ is bipartite.

Thus $F=C_5$ gives simultaneous failure even with no top contained
in either anchor union. Longer odd cycles give nonbipartite examples
of arbitrarily large odd girth on the forced vertices, while $t$
makes the minimum outside projection arbitrarily large. Taking
$F=K_2$ gives simultaneous independent blockage but succeeds on
the full three-rank test. We also give the simpler base construction
with $F$ empty, which has tops inside each anchor union.

Deleting **just one exterior contact at one anchor** suffices to
make the very same seven-site graph work throughout the family.
The remaining five rows are free, and the induced exterior is fixed.
These are colourable hosts, with no claim of
first-counterexample minimality, independence-criticality or failure of
earlier repairs. This leaves open the general case in which one
assumes an outside bipartite transversal on each region.

## 1. Construction

Use signs $0,1$. Start with root $v$, bare edge $vp$ and two shores of
two vertices. Give the spokes of shore $d$ sign $d$. The link between
indices $i,j\in\{0,1\}$ on opposite shores has sign $1\oplus i\oplus j$,
where $\oplus$ is addition modulo two. The root has no more neighbours
and $p$ has no others.

For **each** shore, call its vertices $a_0,a_1$ and the opposite ones
$c_0,c_1$. Create a separate set of 40 exterior points as follows.

* There are 16 points $h_{sij}$ with $s,i\in\{0,1\}$ and $0\le j<4$.
  Join each to $a_i$ in sign $s$. When $j<2$, join it to $c_j$ in
  sign $i\oplus j$. Join $h_{s0j}$ to $h_{s1j}$ in sign $1-s$
  for $j<2$. The two columns $j=2,3$ have no $c_j$.
* Put in the bare matching
  $h_{0ij}h_{1,1-i,\bar j}$, with $\bar j=1-j$ for $j<2$
  and $\bar j=j$ otherwise.
* For $i\in\{0,1\}$ and $0\le j,k<4$ with $\max(j,k)\ge2$, create
  a guard $g_{ijk}$ attached to $a_{1-i}$ by a bare edge. Make it
  a triangle with $h_{0ij},h_{1ik}$. The edge between the two $h$
  points has sign 0. The edges from the guard to them have signs
  1 and 0, respectively. This gives 24 guards.

Call this 40-point set the core of the shore. Place one independent
bag of size $t$ for each vertex of $F$ in the common exterior, joining
two bags completely exactly for edges of $F$. For each nonedge of $F$
and each shore, create $t$ fresh disjoint pairs $xy$. In each pair
join $x$ to every point of the first bag of the nonedge and $y$ to
every point of the second. Join $x$ to $a_0$ and $y$ to $a_1$ of
that shore. All edges just added, including the $xy$, are bare.
The core together with its $2tq$ paired points is the module of the
shore, excluding the bags.

Create $40+2tq+m$ more points for each shore, called its neutral
vertices. For each point $w$ of the
**opposite** module, create one neutral vertex joined to $w$ and to
one $a_i$ missed by $w$, choosing the least available index. Such an
index exists by construction. The other $m$ neutral vertices have
indices $0,\ldots,m-1$ and attach to $a_{i\bmod 2}$ at index $i$.
Join all neutral vertices across the two shores except the $m$ pairs
$P_i$ of equal index among these last vertices. All edges involving
neutral vertices are bare. No other edges are present.

For nonempty, noncomplete $F$, the whole host and both signed exteriors are
connected. The neutral graph is connected and each module point has
a dedicated neutral neighbour. Every bag corresponding to a nonuniversal
vertex has neighbours among paired points. A universal vertex is
adjacent to a nonuniversal one. All these connections use bare edges.
For complete $F$ the bags are separate. If a connected host is desired,
join $p$ by bare edges to every point of one bag. This creates no
triangle and leaves the cap proof and exterior unchanged.

**Checks on marking.** The blowup of $F$ is triangle-free. Each paired
point touches just one independent bag, and the two in a pair touch
different bags and different anchors, so these edges make no triangles.
Neutral edges have no common neighbour by the
choice of $a_i$, the separation of the modules and the bipartite
neutral graph. Matched points have disjoint boundary neighbourhoods.
They have no common guard or $h$ neighbour. Indeed a same-sign edge
uses two equal columns below 2, whereas a cross-sign edge other than
the matching requires a column at least 2. A guard's two $h$ neighbours
miss its bare anchor. The triangles are precisely the root triangles,
the triangles $a_i c_j h_{sij}$ for $j<2$, the triangles through $c_j$
on same-sign points, and the two triangles on each guard's $h$ pair
with third vertex the guard or $a_i$. To see exhaustiveness, a third
$h$ point on a same-sign edge would either have to see both indices
by nonmatching cross-sign edges, or use a matching edge. The former
requires equal indices and the latter would put all columns below 2,
where the only cross-sign edges form a matching.
Each listed triangle uses both colours. No triangle has a fourth
common neighbour. For example the two $h$ points on a guard triangle
share only the guard and $a_i$, which are nonadjacent. The list also
puts every coloured edge in a triangle.

## 2. Safety at the two highest ranks

A safe set has at most 32 points in a core, by the eight bare
pairs and the 24 guards. At size 32 its $h$ points have a single
sign $s$ and give both triangles that prohibit inserting $c_0,c_1$.
At size 31 they still have a single sign, giving at least one of
these two prohibitions.

Here is a proof of this rigidity. Regard a matched pair as a slot
$(i,j)$, with states 0 and 1 according to which endpoint is taken.
With all guards present, choosing 0 in slot $(i,j)$ forbids 1 in
slot $(1-i,\bar k)$ whenever $\max(j,k)\ge2$. The directed implications
between slots occur in both directions. On the four slots in columns
2 and 3 they form a bidirected four-cycle. Each other slot joins
both opposite-index slots of that cycle in both directions.
Losing one slot leaves a connected bidirected graph. Losing one
guard deletes just one directed arc, again leaving strong connectivity
by the cycle and the two attachments at every other slot. Thus a
single 0 forces every remaining state to be 0. Otherwise they are all
1. One missing slot can destroy at most one of the two witness pairs.

Put $e=t$ for nonempty $F$, and $e=0$ for the empty base case.
If a safe set meets $k$ bags, their labels are independent in $F$.
Each of their $\binom{k}{2}$ pairs rules out all $t$ of the matching
edges assigned to this nonedge in each module, in the sense that
neither endpoint can be chosen. Each remaining edge contributes
at most one point. Thus the total from bags and paired points of
**one** module is at most
$$
            tq+tk-t\binom{k}{2}\le tq+e.
$$
For nonempty $F$, equality requires $k=1$ or $2$ with each of the
selected bags full.

Put $b=72+m+3tq+e$. If a safe set uses neutral vertices from both sides,
it uses just one exceptional pair. If it uses none, the same upper
bound applies. In these cases its exterior size is at most
$64+2+2tq+e$, enough even after adding all six boundary vertices.

Otherwise let the sole represented neutral shore be the $a$ shore.
Each selected opposite module point costs its own missing neutral
vertex on this shore. If $f$ of the $m$ indexed neutral vertices of
this shore are absent and its core loses $\delta$ from 32, the
exterior size is at most
$$
                  b-f-\delta.
$$
For nonempty $F$, equality requires at least one full bag.
At most $f$ vertices $a_i$ can occur, since each has its own indexed
bare neighbour. At most $\delta$ vertices $c_j$ can occur by the
core argument at losses 0 and 1, and trivially at larger losses.
At most one of $v,p$ can occur. This proves the safe cap $b+1$.

## 3. The four top and lower witnesses

Fix the sign $s$ and the $a$ shore. Write $A,A'$ for the two original
exterior rows of that shore. Take all its neutral vertices, all its
guards, and all its $h_{sij}$, plus one endpoint
of each of its $tq$ extra pairs. If $F$ is nonempty choose any bag and
take the endpoints to avoid its neighbours, always possible. These
$b-e$ points lie in $A\cup A'$ and are independent in the chosen
sign. In particular, edges within the chosen $h$ points have sign
$1-s$. Complete to a top by adding the entire chosen bag when present.
Adding $v$ gives a safe set of size $b+1$, attaining the cap.

For $e=0$ this top proves impossibility of the direct graph because
$Y,V$ must both avoid $A\cup A'$ and must jointly hit every top.
For $e>0$ the displayed tops require an outside transversal to meet
every bag, and §2 shows this suffices. Selecting a representative
from every intersection gives an induced $F$. In particular $Y,V$
cannot work for nonbipartite $F$.

To witness the lower rank start with the same top construction on
the opposite shore. Delete its two $h_{sij}$ with $j<2$ and
$i\oplus j=s$. These are exactly its contacts in the original rows
$A\cup A'$. The resulting independent set of size $b-2=C-3$
misses both anchors and meets every $P_i$.

### Exact projections at three ranks

More generally fix $d\in\{0,1,2\}$ with $d<t$, and $F$ nonempty.
A subset of the outside region hits **all** independent $(b-d)$-sets
of the exterior exactly when it meets every bag in at least $d+1$
points. Indeed a trace of this size has a unique neutral shore. If
it meets zero or at least three bags, the estimate of §2 loses at
least $t$ from $b$. With one or two bags, each met bag is missing at
most $d$ of its points. Conversely any $t-d$ points in a single bag
occur as the whole outside projection by deleting $d$ points from the
corresponding displayed top.

Thus for $t\ge3$ the same graph is forced at *all three ranks*, even
if a different hitting set is allowed at each rank. The condition
concerns projections of **all** traces. The direct lower test on $K$
uses only traces lying **entirely** outside the anchors. These are
different requirements. The preceding construction of lower witnesses
shows that the latter family is nonempty as well.

## 4. Explicit repairs

Every independent exterior set is safe, since every triangle has both
signs and every bare edge occurs in both sides. Thus every exterior
set of size at least $b-2$ independent in a sign has a unique neutral
shore, and missing $k$ distinct pairs $P_i$ costs at least $k$ from
$b$. Each $P_i$ itself is an independent row.

For $e>0$ and $F$ bipartite keep the original anchors. In the notation of
[Seven §1](../Private/Seven.md#1-an-exact-three-rank-test) take
$$
       Y=F_0,\quad V=F_1,\quad
       U=P_0,\quad W=P_1,\quad T=P_2 .
$$
Here $F_0,F_1$ are the parts of the blown-up bipartite graph. The row
disjointness conditions hold. Every top meets the bags
and hits every $P_i$. Every near set hits $K=P_0\cup P_1$. An
independent $(b-2)$-set missing $K$ has spent both losses on indexed
neutral vertices. Its own core is therefore full. If its neutral
shore is the anchor shore it still contains indexed anchor points.
Otherwise its full core rules out both opposite vertices by the
triangles of §2. Since the exterior is independent on the chosen sign,
each such triangle has a spoke of that sign, so the set meets the
anchors in this case too. This proves the lower test.

### One contact at an anchor is enough

Let $o$ be the index-zero neutral vertex of the anchor shore, attached
to $a_0$, and set $A_0=A-\{o\}$. For arbitrary $F$, including the
empty case, use in site order $x,y,z,u,v,w,t$ the rows
$$
           A_0,\ P_0,\ A',\ P_1,\ P_0,\ P_2,\ P_3 .
$$
The opposite member of $P_0$ has no contact to the anchor shore.
Thus $P_0$ avoids both trimmed anchors, and adjacent rows are disjoint.

The trimmed anchors still pass the two anchor tests. With the
anchor shore dominant, any top contains all its indexed neutrals,
including indices 1 and 2. Any near set omits at most one of them.
With the other shore dominant, a top has its core full and a near
set has core loss at most one. The two or one surviving triangle
witnesses from §2 give hits on both or at least one of the trimmed
anchors, respectively. Their contacts lie in the core, away from $o$.
The other top and near tests follow immediately from the indexed
pairs. A lower trace missing $P_1\cup P_2$ again has a full core.
If the anchor shore is dominant, index 3 is still present. If the
other shore is dominant, use the triangle witnesses as before.

This gives the exact minimum number of original **anchor-to-exterior**
incidences that must change for this graph. It is zero in the nonempty
bipartite case and one for the empty base or nonbipartite $F$.
The count does not charge changes to the other five rows or the
site graph relative to the old host.

## Reproduction

Run `python3 -B RamseyRelative/Bipartite/example_host.py` from the
repository root. The standard-library script checks the local loss
cases and, for $m=5$, checks actual marking, triangle signs, K₄-freeness,
connectivity of both signed exteriors for noncomplete $F$,
the four choices of original anchors, individual top, near and lower
witnesses, attainment of the safe cap and repair row compatibility.
The global upper bounds are proved above by counting. The first four
samples have $F$ empty, $K_2$, the three-vertex path and $C_5$ with
$t=1$. The next two use $C_5$ with $t=2,3$. For each bag the script
checks all minimum projections in the applicable ranks, as well as
the original-anchor solution when available and the one-contact repair.
A seventh control checks the modified connected $K_2$ construction
and local two-row test in [Exchange §3](Exchange.md).
