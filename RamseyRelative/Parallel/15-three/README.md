# Removing xv with two empty rows can fail

**The answer is no.** For arbitrarily large caps there are finite
$K_4$-free hosts with one specified good signing, the alternating root,
and a bipartite but no independent outside top transversal on each of the
four orientations. On each host both signs, both shores and both anchor
orders fail on the same labelled exterior ground set.

* In family I, **no independent set even covers the projected nears**
  missing the first anchor. This already excludes $V$ in all eight orders.
* In family II, on a specified order on **both** signs there is an
  explicit $V$ passing its own tests. Every passing $V$ there leaves an
  impossible pair of demands for $U,W$. The other six orders fail at
  the near test for $V$.

These are paper existence theorems. Every top in either family has at least
two hits at every original link. The first obstruction uses the
full near list, even when there are no singleton-anchor tops. No criticality, saturation or leaf hypothesis is
used. The terminal set is the whole host. This concerns one signing,
with $X=A,X'=A'$ and $Y=T=\varnothing$ after deleting just $xv$.
Allowing other $Y,T$, moving the anchors, choosing another signing
or requiring all live routes are separate questions. No obstruction
to the Ramsey comparison is claimed.

## 1. The exact tests

Use the ambient marking and notation of
[Split](../../Alternating/Split.md). An independent set of either original
side is safe, since all bare edges are retained and every triangle is
split. The root bounds $\alpha(J)\le b=C-1$ on the chosen exterior.
A missed top at a link, or a missed near at both shore mates, would
allow insertion of the root and that link or both mates safely. A
triangle through one link into the trace would be monochromatic.
Thus each original row hits all tops and each original shore hits all
nears. The rows are independent, and rows on a retained edge are disjoint.
All trace lists below belong to this one $J$ and include **all**
independent sets of sizes $b,b-1,m=b-2$.

With site edges $xy,yz,zv,yt,uv,vw,wt,tu$ the exact conditions are

1. $U,V,W$ are independent top transversals, with
   $V\cap(A'\cup U\cup W)=\varnothing$.
2. $A\cup V$ and $U\cup W$ each hit all nears.
3. $U\cup W$ hits every lower trace in $Z=P-(A\cup A')$.

Indeed the row tests on adjacent sites exclude precisely the remaining
triangles. Pairs $yu,yv,yw$ require the three transversal tests and
every independent pair then passes. Triples $xvt,yuw$ require the two
near tests. The others $xzu,xzw,xzt,xuw,zuw$ pass by the anchors or
$U\cup W$. The only independent four is $xzuw$, and there is no
larger one. This proves the full independence bound by taking the
site part first, as in [Batches §§4–5](../12-synthesis/Batches.md).
A success gives $|P|+7=N+1$ with $J$ induced. Only independence in
the output graph is being tested.

**First test.** List independent $L\subseteq Z$ hitting all nears
missing $A$, and form
$$
 Q=A-(A'\cup N_J(L)).
$$
There exists a feasible $V$ for its own tests exactly when some such
$L$ has $Q$ hitting all tops missed by $L$. Indeed $L=V\cap Z$ is
necessary, and $V-L\subseteq Q$. Conversely $L\cup Q$ is independent,
avoids $A'$ and has the required two hits. If a top has a unique
$A$-point, deleting that point leaves a near missing $A$. Consequently
$L$ must hit that top in $Z$. In particular a missed top needs at
least two $A$-points. Family I answers the simultaneous obstruction
question via the near projections. Here are two filters for the more
restrictive attempt to use just the singleton-top sublist.

* If those projections admit no independent transversal, then
  **every** $u\in P-A$ with $N_J(u)\cap A'=\varnothing$ must
  occur in a singleton-$A$ top. Indeed $N_J(u)\cap Z$ is independent
  by triangle-freeness. Take a singleton-$A$ top it misses and
  remove the unique $A$ point. All remaining labels are in
  $A'\cup Z$. Unless $u$ is already present, it extends that
  near to a top missing $A$. This applies in particular to every
  $u\in A'-A$.
* Taking the independent $D-A$ in $Z$ shows such a failure would
  also require a top with unique $A$ and unique $D$ hits at the
  **same** $x\in A\cap D$. The opposite triangle argument below
  gives witnesses at both endpoints inside that same top. They are
  different since either one misses the other link in the host.

The full near obstruction below works even with no such tops.

**Second test.** For each such $L$ take every inclusion-minimal
subcover $Q_0\subseteq Q$ of the tops missed by $L$. Use
$V=L\cup Q_0$. Trimming the $A$-part this far preserves both hits
and only frees labels for $U,W$. We keep all $L$. A point of $L$
can be dropped with the other labels fixed exactly when the two hit
tests still hold, equivalently it is the sole hit of neither a top
nor a near missing $A$ in the current $V$. Minimality for the near
list alone need not preserve the top hits.

For fixed $V$ enumerate maximal independent sets of $J[P-V]$ that
hit all tops. For each record the family of misses among all nears
and all lowers in $Z$. Two records, possibly equal, must have disjoint
miss families. This is sufficient by the site list and necessary since
each of $U,W$ can grow separately to maximality off $V$. There is no
edge $uw$. This is the missed-family argument of
[05 §2](https://github.com/Drefetr/open-math-agents/blob/d94f64daa44176a1e20a841d37a1109aca40dbdd/RamseyRelative/Parallel/05-free/README.md)
on a different residual problem. Enlarging $V$ before this step can
delete options. For example a near contained in $V$, or a lower in
$V\cap Z$, is instantly fatal.

### Old-row shortcut and exchanges

With $AD',A'D$ retained, $V=D$ passes its own tests exactly when
$A\cup D$ hits the nears. One sufficient search fixes $U=A'$ and seeks
a top transversal $W$ off $D$ covering all nears missing $A'$ and
all lowers in $Z$. In particular $W=D'$ works if the rows $D,D'$
are disjoint, $A'\cup D'$ covers nears and $D'$ covers these lowers.

Here is a way of trying to release contacts of $D$ when the two
residual rows need them. Choose an independent $D_0\subseteq D$ and
a proposed pair $U,W$ off $D_0$ passing their tests. An exchange
keeping $D_0$ succeeds exactly when the tops missed by $D_0$ and
nears missed by $A\cup D_0$ have an independent transversal in
$$
 P-(A'\cup U\cup W\cup N_J(D_0)).
$$
Add that transversal to $D_0$. In the useful choice $D_0=D-A$,
the near list is empty if $A\cup D$ covers nears. Each missed top
then has a witness triangle $dxy$ with $x\in A\cap D$ and $y$
outside $A\cup D$, where $a,d$ have rows $A,D$. Indeed
inserting the root and $d$ would exceed the cap. Every chosen-side
contact of $d$ is marked via $ad$, so a triangle is necessary.
Its exterior edge is opposite and one contact $dx$ is chosen.
The other vertex $y$ cannot see $a$ by $K_4$-freeness, so $dy$ is
opposite as well. For a common $x$ the witnesses $y$ are mutually
nonadjacent as common neighbours of $d,x$. They may pay the exchange
if they survive the displayed exclusions. This argument uses
[Split §3](../../Alternating/Split.md) without transferring a trace.
In the examples below even unrestricted exchanges cannot solve the
three-row test. In fact a near missing $A,D$ will exist for every
order, including the orders in family II where $V$ is feasible.

## 2. Common construction

We describe the two hosts together. All edge choices are finite.
Family I uses only this section and the separation in §4.
Family II adds §3 **before** separation. Use a large power of two
$h$, $n=h^{20}$ and
$$
 b=4n+65,\qquad C=b+1,\qquad m=b-2.
$$
Use four links $0,1,2,3$ in shores $\{0,1\},\{2,3\}$. Call the
mate of $i$ on its shore $\bar i$. The root $r$ has one bare edge
$rp$ and the four marked spokes of signs 0 and 1 by shore. Put all
four cross links in sign $1\oplus u\oplus v$ on local indices $u,v$.
There are no more boundary edges. For the order with second anchor
$i$, $A'$ is its signed row and $A$ that of $\bar i$.

**Top construction for a shore.** Use two disjoint copies of its
40-point core of [Example §§1–2](../../Bipartite/Example.md).
For clarity the local recipe and facts used here follow. Write
$a_0,a_1$ for this shore and $c_0,c_1$ for the opposite one.

* Join $h_{suj}$ to $a_u$ in sign $s$, for $s,u\in\{0,1\}$,
  $0\le j<4$. For $j<2$ join it to $c_j$ in sign $u\oplus j$
  and join $h_{s0j},h_{s1j}$ in sign $1-s$.
* Match $h_{0uj}$ to $h_{1,1-u,\bar j}$ by a bare edge, where
  $\bar j=1-j$ for $j<2$ and $\bar j=j$ otherwise.
* For each $u,j,k$ with $\max(j,k)\ge2$ put a guard attached by a
  bare edge to $a_{1-u}$. Make a triangle with $h_{0uj},h_{1uk}$,
  giving the edge between them sign 0 and the guard edges signs
  1 and 0 respectively.

As checked in Example, the coloured edges are exactly the marked ones,
all triangles split and none has a fourth common neighbour. A safe
selection uses at most 32 vertices by the matching. At equality the
guards force the eight chosen $h$ points to have one sign. In the
matching slots $(u,j)$, a 0 forces a 0 in $(1-u,\bar k)$ whenever
$\max(j,k)\ge2$. The implications run both ways and connect all
slots through columns 2 and 3. Thus a full core blocks each opposite
link by a triangle. All guards and the $h$ points of sign $s$ are
independent on side $s$.

For each $i$ attach a pool $T_i$ of $2n$ private bare neighbours.
Add one global bare edge $z_0z_1$ with no boundary contacts. The
top construction uses $T_i,T_{\bar i}$, the two cores of this shore
and this edge. Its capacity is $4n+64+1=b$. The indicated signed
selections with either $z$ attain it. All points of those selections
except $z$ are in the two rows of that shore.

**Near construction for $i$.** Give $i$ two additional private bare
pools $R_i^0,R_i^1$ each of size $n/2$. Two distinct points of
$R_i^0$ also see $p$ by bare edges. For each link $i$ make one
private bare edge $e_i$ whose two ends have one bare contact each
to the two opposite links, respectively. Thus $i$ itself receives
two further bare contacts, one from each opposite edge.

Let $E_i^s$ be the marked exterior contacts of $i$ in sign $s$.
There are 12, eight from its own two cores and four from the other
shore's cores. Each such group is independent even in the ambient
graph, directly from the indices above. Give $i$ two private dummy
groups $D_i^0,D_i^1$ of size 12, with no boundary contacts. Put
complete bare edges between consecutive groups of the list
$$
 E_i^0,\quad D_i^0,\quad D_i^1,\quad E_i^1 .
$$
This adds no triangle since the end groups are individually independent,
disjoint and there are no other dummy neighbours. At most 24 points
can be taken by the two complete end pairs. The two selections
$E_i^s\cup D_i^{1-s}$ and $E_i^{1-s}\cup D_i^s$ both attain 24.

Let $\delta_i$ count extra bare contacts in §3, one each at 2 and
3 in family II and zero otherwise. Let $\epsilon_i=1$ just at
$i=0$ in family II and zero otherwise. Give $i$ a private matching
$M_i$ of
$$
 l_i=n+13-\delta_i-\epsilon_i
$$
bare edges without link contacts. The near construction has the
following contents and upper bounds.

| Part | Contribution |
| --- | ---: |
| $T_i,R_i^0,R_i^1$ | $3n$ |
| All remaining bare contacts of $i$ (guards, opposite edge ends, extras) | $24+2+\delta_i$ |
| Marked and dummy groups | $24$ |
| One endpoint of $e_i$ | $1$ |
| One endpoint per edge of $M_i$ | $l_i$ |
| The point $q$ of §3 when $\epsilon_i=1$ | $\epsilon_i$ |
| Total | $b-1$ |

All displayed choices with a full end selection are independent on
the requested sign. Bare contacts of $i$ cannot have edges to any
other contact of $i$, and $e_i$ is separate from them. In §3 there
will also be alternatives to a few $R_0^0$ points. Use the original
points for this table, as required when $q$ is selected.

**Avoidance.** On sign $s$, let $L$ be any independent subset of
$Z$ for second anchor $i$. All the bare contacts and $E_i^s$ are
already omitted by $L$. If $L$ misses $D_i^{1-s}$ take the first
end selection above. Otherwise $L$ misses both $E_i^{1-s}$ and
$D_i^s$ by completeness, so take the second. Avoid $L$ independently
on $e_i$ and all matching edges by choosing one endpoint. There is
no first-anchor contact in this near, since each core point touches
at most one vertex of each shore and the other contacts just listed
are private to $i$ on this shore. Thus for $\epsilon_i=0$ no $L$
works. For $\epsilon_i=1$ the same argument forces $q\in L$.
The argument is uniform in the two signs, including the case where
the opposite-sign marked contacts are used.

In particular $V=D$ cannot work. Apply avoidance to $L=D-A$,
which lies in $Z$ by the retained matching. Even in the exceptional
order $q$ has no link contacts, so the near misses $A\cup D$.

## 3. Family II only

Keep all near constructions. We add another way to fill the near for
$i=0$, followed by classes forcing individual labels. Throughout §3
the first anchor is 1 and the second is 0. The aim is to force
$$
                           R=\{q\}\cup S\cup O\subseteq V
$$
of size $b-10$ in $Z$. The three sets are fresh, mutually disjoint
and together independent. Put $s_0=h^4$, $|S|=s_0$ and
$|O|=b-11-s_0$. Two different points of $O$ have one bare contact
each to 2 and 3 respectively, accounting for $\delta_i$. There are
no other boundary contacts of $R$.

**Forcing $S$.** In $R_0^0$ set aside the two $p$-contacts
$\phi_1,\phi_2$. Use $s_0\log_2 s_0$ other points as $x_j$.
Give each a new mate $y_j$ by a bare edge. All $y_j$ see $q$.
Label $S$ by the binary strings of length $\log_2 s_0$, repeating
each coordinate $s_0$ times. In slot $j$ join the string vertex to
$x_j$ for bit 0 or $y_j$ for bit 1. The slot still contributes at
most one even in the original near construction. With $q$ selected
there only $x_j$ can be used.

Make an independent pool $Y_*$ of size $n/2+l_0$ entirely adjacent
to $q$. This pool has no connection with the empty site row $Y$.
The alternative near for 0 replaces $R_0^1,M_0,q$ by $Y_*,S$,
allowing either state of the slots. With $k\ge2$ strings chosen
at least $s_0$ slots are vacant, so the gain from strings net of
vacancies is at most one. With none it is zero. Thus the capacity
is again $b-1$ and equality needs a string. Each individual string
attains equality by itself with its allowed slot states.

A $V$ passing its own tests includes $q$ by §2. It avoids $Y_*$
and all $y_j$ by independence and all $x_j$ by the second anchor.
For each string take the corresponding full alternative near, using
the avoidance argument for the dummies and $e_0$. This near misses
the first anchor. Only the specified string can pay the hit, proving
$S\subseteq V$.

**Forcing $O$.** Partition $O$ into groups of size at most $t=h^{18}$,
using consecutive groups of $t$ and a final remainder if necessary.
There are $O(h^2)$ groups. For each group $G$ of size $l$ use the
following target class, following the tree count in
[Host §3](../12-synthesis/Host.md).

* Include the same $\phi_1,\phi_2$ in every class. Use one distinct
  $d_G\in T_2$ for each group, away from the representatives below.
* On the $l$ leaves of $G$ take a balanced full binary tree. Each
  internal node gives a new bare pair, its endpoints adjacent
  respectively to **all** leaves of the two child subtrees. The
  tree is an indexing device. Only the pairs and the indicated
  leaf edges are inserted.
* Put in $b-4-l$ private single fillers. Join each filler, each
  pair endpoint and $d_G$ to one member of $S$ cyclically, listing
  fillers first and pair mates consecutively.

With $a\ge1$ chosen leaves, at least $a-1$ pairs are empty,
counting branching nodes in the subtree spanned by those leaves.
At zero leaves there is no leaf gain. Thus the class including
its own leaves contributes at most
$$
                  3+(b-4-l)+(l-1)+1=b-1,
$$
with strict loss at zero leaves. A specified single leaf attains
equality with one allowed point per pair. This near misses the first
anchor and the only possible $V$-hit is the leaf. All other points
are in the second anchor or adjacent to $S$. This forces $O$.

**The last two traces.** Choose two representatives in each $T_i$
away from all $d_G$. Let $K$ be these eight points and
$\phi_1,\phi_2$. Add a fresh independent set $B$ of eight points
complete to $K$ and without link contacts. In this part, called the
bulk, the only edges on $R\cup K\cup B$ are the complete $K,B$
cross edges. Thus
$$
             I=R\cup K\quad\text{is a top},\qquad
             L_*=R\cup B\quad\text{is a lower in }Z.
$$
Both $U,W$ must hit $K$ since $R\subseteq V$. Neither can then hit
$B$, and neither can use $R$. This is a common missed demand in
the second test **for every feasible $V$**. The same mechanism
appears for a different pair of rows in
[Hybrid](../12-synthesis/Hybrid.md).

The claimed first-test witness is
$$
              V_* = R\cup\bigl(K\cap(T_1\cup T_2\cup T_3)\bigr).
$$
The check against **all** traces is in §5.

**Extra prescribed contacts.** These allow us to leave $q,S$ out
of the cross-edge sampling. For each of $q$ and every string assign
20 private neighbours in each of $T_1,T_2,R_1^0,R_2^0,R_3^0$.
Give each string 20 more in $R_0^1$. Use distinct ordinary points
in each pool, avoiding $K,d_G$ and all $p$-contacts. Give $q$
20 distinct fillers per target class. Each string already sees at
least 20 fillers there, with the filler lists disjoint between
strings. All contacts in §3 are bare. No tree mates have a common
leaf or string. Mates of a code slot see disjoint strings, and only
the $y$ end sees $q$. The new neighbours of each individual string
are mutually nonadjacent, as are those of $q$. No bulk representative
has a tree, string or $q$ contact. The two special leaves of $O$
see only one link each and no tree endpoint sees a link. These
observations also check that no new triangle is created.

## 4. Separating the specified sets

Here are details ensuring the existence of all cross edges at once.
They are important because the top and near sets share many labels.
We give the counting argument for both families. The only probability
estimate imported is the elementary bare-edge sampling argument of
[Separation §§2–3](../../Components/Separation.md). We spell out the
changes to its lists and constants below.

A **phase** will mean one of these sets of exterior labels, including
all its alternatives, without any selection yet.

* For each shore, its top construction in §2.
* For each link, its near construction in §2, including both ends
  of every slot, all marked and dummy options and in family II
  the $y_j$ at 0. Only the near at 0 in family II includes $q$.
* In family II, the alternative near at 0, each target class
  **with** its leaves, and the bulk of §3.

Do not add an edge between any two labels sharing a phase. On
$P_*=P-\{q\}-S$ (just $P$ in family I) all other nonedges without
a common prescribed neighbour anywhere in the host are eligible.
All edge statements below refer to newly added edges.

### Large sets and the required expansion

To describe the large tests, discard temporarily the following
exceptional labels from $P_*$.

* All core, dummy, $z$ and designated $e_i$ vertices and the
  $p$-contacts.
* In family II also $K,B,d_G,x_j,y_j$ and the two link contacts
  of $O$.

This is $o(n)$ labels. They are **still sources** in the individual
expansion tests. The ordinary pools are the remaining parts of
$T_i,R_i^0,R_i^1$, the endpoints of $M_i$, and in family II
$Y_*$ and the remaining $O$. A target pool consists of its own
tree endpoints and fillers only. Its leaves are counted in $O$.

Put $\eta=10^{-5}$ and $H=\lceil\eta n\rceil$. Require an edge
between any two $H$-sets in each of the following tests.

1. Distinct ordinary pools with no common phase at the pool level.
   In particular $O$ is tested against every other ordinary pool.
2. Disjoint collections of target pools, or a collection of target
   pools against the union of ordinary pools.

For the second test a target's own leaves remain forbidden even when
testing against $O$. Each target point loses at most $t$ partners
to this ban. In the first test no pair shares a phase. Two labels
having a common link are never tested against one another, since
the corresponding ordinary link pools all occur in that link's near.
On $P_*$ the prescribed graph has $O(h^{22}\log h)$ edges, maximum
degree $O(t)$ and $O(t\log h)$ labels within one or two steps from
each point. For the last estimate a leaf has logarithmically many
ancestors and an endpoint sees at most $t$ leaves and its mate.
All other internal degrees are bounded. The $q$ contacts outside
$Y_*$ number $o(n)$ and those inside $Y_*$ are never tested against
one another. Each ordinary or target point sees at most one string,
and each string sees $O(h^{18})$ labels in total, including its
target assignments. Thus in either test at least $H^2/2$ pairs are
eligible for large $h$.

Once the large tests hold, any set of at least $b-5$ exterior points
avoiding the new edges has **fewer than $30H$ points outside a single phase**.
Indeed, if one target pool supplies $H$, fewer than $H$ come from
all other targets and fewer than $H$ from the ordinary pools. If
none does, at most $3H$ come from all targets, by accumulating pools
to reach $H$ with fewer than $2H$ and testing against the remainder.
Among the at most 18 ordinary pools those supplying $H$ must occur
in one phase. To see this, $O$ stands alone, the two $T$ pools of
a shore can occur together only without any further large pool,
and otherwise the pools lie at one link. At 0 the alternative $Y_*$
excludes both $R_0^1$ and $M_0$. There is no other incompatibility
within either near list there. The small pools and exceptional
labels together give the stated bound.

For each phase assign each source of $P_*$ outside it one destination
from the table. Use only ordinary points in the listed pools.
In a target class use only the single fillers. A missing point in
any such destination costs one unit from the phase bound.

| Phase | Destination for an outside source |
| --- | --- |
| Top for $i,\bar i$ | One of $T_i,T_{\bar i}$ sharing no phase with the source |
| Near at $i$ | $R_i^0$, except that $Y_*$ sources at 0 use $R_0^1$ |
| Alternative near at 0 | $R_0^0$, except that $M_0,R_0^1$ sources use $Y_*$ |
| Bulk | Ordinary $O$ |
| Target for $G$ | Its single fillers |

In the top line every exterior point sees at most one link per shore.
A generic $T_i$ occurs only in its top and the near phases at $i$.
Outside this shore's top a source can belong to both mates' near sets only if
it is a contact of both, or a special label shared across those
sets. The former cannot occur. The two opposite edge ends at each
link are different, the dummy sets and matchings are private, and
the core points lie in at most one near per shore. The extras
$O$ touching 2 or 3 are different and $q,S$ are excluded from
sampling. Thus the choice always exists.

A generic $R_i^0$ is shared only between the two near lists at 0
when $i=0$, explaining the exceptions. No source requested to expand
into $Y_*$ sees $q$. A bulk outsider can be exempted from at most
$t$ ordinary $O$ destinations as a member of one target class.
Here $\phi_1,\phi_2$ are inside the bulk, and a source in the near
at 2 or 3 shares at most the two exceptional link contacts of $O$
through those nears. A target filler belongs to only that target.
Apart from phase bans, common-neighbour losses through $P_*$ are
$o(n)$ as before. A code slot endpoint might see half the strings,
but the cyclic assignment still leaves at least half the target
fillers up to $O(s_0)$ rounding. All other string contacts exclude
$o(n)$ ordinary destinations, since the special string assignments
to old pools use $O(s_0)$ points. A neighbour of $q$ loses only
$o(n)$ points away from $Y_*$. Boundary contacts cause no further
loss except the link restriction already enforced in the table.
Hence every source has at least $n/4$ eligible partners in its
assigned destination.

For each destination on each line require that every set of
$1\le j\le30H$ assigned sources send edges to at least $20j$
distinct points there. A phase has at most two destinations, so
for $j$ outside points of $P_*$ in total the larger source list
already costs at least $10j$.

### Simultaneous selection

Sample eligible edges independently at probability $h^{-19}$.
Each large test has mean at least $H^2h^{-19}/2$ and there are
$\exp(O(n\log h))$ choices. For the individual tests exclude any
$20j$ points of the destination. The remaining mean is at least
$j(n/4-20j)h^{-19}\ge jh/5$. The lower tail below half the mean
is at most $\exp(-jh/40)$ against $\exp(O(j\log h))$ choices,
including the excluded points. Thus all tests have half their means
simultaneously with probability tending to one.

Delete every sampled edge in any triangle. For completeness,
the deletion estimates of Separation apply as follows. No triangle
has just one new edge. All triangles to treat lie in $P_*$.
The maximum sampled degree is $O(h^3)$ and the degree into each
destination is $O(h)$ with high probability by the binomial tail,
since $|P_*|=O(h^{22})$ and each destination has at most $5n$
points. After exposing a star, the expected number of sampled
edges among its neighbours is $O(h^6 h^{-19})$. At most three
occur at each star with high probability by a union bound.
No sampled star contains two disjoint prescribed edges among its
neighbours with high probability, since the union bound is
$O(h^{22}(h^{22}\log h)^2h^{-76})=o(1)$. Each vertex has at
most 60 prescribed neighbours in any one sampled star with high
probability, by the binomial tail with mean $O(t h^{-19})$
over $O(h^{44})$ pairs. Thus prescribed edges among star neighbours
cost only boundedly many incident edges. Finally, from the sampled
neighbours in any one destination to the prescribed neighbours of
the star centre, the conditional mean of sampled edges is
$O(h t h^{-19})=O(1)$. The two sets are disjoint. The probability
of $\sqrt h$ or more is smaller than any inverse polynomial.
These estimates lose $o(h)$ edges per star per destination. The
total expected number of offending triangles is
$O(h^{66}h^{-57}+h^{44}\log h\,h^{-38})=o(nh)$, so the large
tests also survive with high probability by Markov's inequality.
Fix a surviving outcome. Every new edge is bare and all prescribed
markings and phases are unchanged.

## 5. All safe sets and both conclusions

Take the exterior part $I$ of an arbitrary ambient-safe set. It
avoids every new edge. If $|I|\le b-5$ even all six boundary points
fit the cap. Otherwise take a phase as in §4 and let $j$ count its
outsiders from $P_*$ in $I$. In family II let $k$ count the additional
outsiders from $\{q\}\cup S$. These cost at least $10k$ destination
points when $k>0$, by the private assignments or by the string lists
on fillers. More explicitly, the two tops use $T_1,T_2$ respectively.
The ordinary near at 0 charges strings into $R_0^1$, and its
alternative excludes $q$ at the cost of all $Y_*$. The other nears
use $R_i^0$. The bulk already includes all these points. In a target
the strings have disjoint lists of at least 20 fillers each, and
$q$ alone costs 20, allowing overlap. Set $k=0$ in family I.
The two charges may overlap. If the phase bound is $b_0\le b$ then
$$
          |I|\le b_0+j+k-10\max(j,k)\le b_0-8\max(j,k).
$$
Consequently $j=k=0$. The counts apply to safe sets because losses
were charged on bare edges, with the core bound using ambient
triangles as well.

It remains to charge the boundary. At most one of $p,r$ occurs.
With $r$, links can only be taken on a single shore because of the
root triangles.

* In a shore top, each chosen own link loses a distinct point of
  its $T$ pool. Even one opposite link costs both cores at least
  one unit apiece, paying for up to two opposite links.
* In any near construction the capacity is $b-1$. At equality
  $i$ and $p$ are excluded and at least one opposite link is
  excluded by $e_i$. The two remaining links, if both available,
  are across shores, so at most two boundary vertices fit. At
  loss one, $i$ is still excluded and at least one of the two
  $p$-contacts survives. Then at most three boundary vertices fit.
  At loss two, $i$ is excluded by the large private pool, so at
  most four fit. At larger loss the absolute bound five suffices.
  The slot charges in the alternative near are separate from
  $T_i$, the two $p$-contacts and $e_i$.
* A target also has capacity $b-1$. At equality the two $\phi$
  points and $d_G$ exclude 0, $p$ and 2. At loss one at least one
  $\phi$ survives. At loss two either a $\phi$ or $d_G$ survives.
  The same boundary counts apply.
* In the bulk without $B$, each link costs a different representative
  in $K$ relative to $b$. With any $B$ point, all $K$ is absent and
  the exterior bound is $b-2$. Links 2 and 3 still cost distinct
  points of $O$. This pays for all choices including 0, 1 and at
  most one of $r,p$.

Thus the safe cap is at most $C$. The two shore constructions give
tops on each sign, and appending $r$ proves equality. All independent
traces on that sign are safe in the original host. In particular each
top belongs to one of the two shore constructions at equality or,
in family II, is exactly $R\cup K$. Every shore top contains both
own $T$ pools. Each of its two full cores gives a triangle at each
opposite link, hence at least one signed hit there per core because
the exterior pair is independent on this sign. The bulk top has two
representatives per link. Thus every singleton-anchor top list is
empty on these hosts. In family I, $\{z_0,z_1\}$ is
an outside bipartite transversal on every orientation. In family II,
add $q$, which has no link or $z$ contact. No independent outside
transversal exists because the chosen shore's two displayed tops
have singleton projections $\{z_0\}$ and $\{z_1\}$, joined by an
edge. These singleton **outside projections** differ from tops with
a singleton **first-anchor hit**.

The near projections in §2 now prove the first theorem and the six
ordinary failures in family II. For the other two orders $V_*$ of
§3 is independent by the bulk restriction and avoids the row of 0.
It hits both kinds of tops. In a shore construction even a near
cannot omit both representatives of the chosen $T_1$ or $T_2$.
In a near construction equality is required, giving $q$, a string
or a whole $T_i$ with $i\ne0$. A target near uses a leaf and a
bulk near contains points of $R$. Thus $V_*$ actually hits every
near. The forced $R$, the top $I$ and the lower $L_*$ in §3 prove
failure of the full test regardless of the choice of $V$.

### What one free row restores here

Choose two disjoint independent sets $K_1,K_2$ each taking three
ordinary points from every $T_i$, from the single fillers in every
target class and from ordinary $O$ when present. Make the $O$
choices before the fillers. There are no prescribed edges between
these pools. Avoid the private $q,S$ assignments in the old $T_i$
pools and omit the 20 fillers assigned to $q$ per target.
Each greedy choice can avoid all prior neighbours in its own row,
the other row's labels, and any neighbours of $z_0,z_1,q$ as
needed. Indeed $O(h^2)$ choices and maximum added degree $O(h^3)$
exclude $o(n)$ points from each linear pool. These sets hit **all
three ranks** by §5, since missing three ordinary units in a
single dominant phase costs three and there are no outsiders.

Take $U=W=K_1$, $T=K_2$, $Y=\varnothing$. Choose $V$ disjoint
from $K_1$, independently taking one point of $T_{\bar i}$, one
from either $T$ pool of the other shore and one ordinary $O$ when
present. The same greedy argument applies. This $V$ misses $A'$
and hits every top. Every independent site set of size at least
two meeting $u,w,t$ passes at the required rank. On $x,y,z,v$
the pairs pass by the anchors or $V$ and there is no independent
triple. Thus freeing **just $T$** suffices on the examples.

Even the nine original edges work here with both rows free.
Keep $U,W,T$ and put $Y=\{z_0\}$ with $q$ added in family II,
$V=\{z_1\}$. Then $Y\cup V$ hits all tops and the same argument
applies, with all row disjointness conditions as required.
Neither positive construction settles a universal implication
when the other rows are allowed to move.

Conversely, after deleting $xv$, freeing only $Y$ still requires
the entire first test by $vt,xvt,zv$. This fails everywhere in
family I and on the six ordinary orders in family II. On the other
two orders in II take $V=V_*$ and $Y$ any two points of $R$.
For $U$ choose one $B$ point and then three ordinary points per
$T_i$ and per target filler pool as above, avoiding the chosen
point's neighbours. For $W$ choose one $T_0$ representative in
$K$ and an ordinary $T_2$ point avoiding that representative's
neighbours. Both rows miss $V_*$. Outside the bulk, $U$ pays all
three ranks and $W$ hits both kinds of shore tops.
On the bulk top $Y$ pays $yu,yw$ and $W$ pays $uw$. Every bulk
near hits each anchor and $Y$ individually. The only bulk lower
in $Z$ is $R\cup B$, met by $U$, since dropping two points from
$R\cup K$ cannot remove all anchor contacts. The pairs involving
$v$ pass by $V_*$ or the anchors, as does $xvt$ by $V_*$. This
gives the exact effect of freeing either single row on these hosts.

## 6. Reproduction and status

The source was refreshed at
[`c2abbfcc9dec9371162213c0e5f47e5d15284953`](https://github.com/Drefetr/open-math-agents/commit/c2abbfcc9dec9371162213c0e5f47e5d15284953)
on `research/rr-12-synthesis`. It was identical to the reference.
Git transport failed certificate verification. The GitHub connector
created the previously absent `research/rr-15-three` at that commit.
Work used an isolated sparse copy and separately fetched reports.
The pinned README blobs matched [Sources.json](../12-synthesis/Sources.json).

| Reading | Snapshot |
| --- | --- |
| 05-free §2 | [d94f64daa44176a1e20a841d37a1109aca40dbdd](https://github.com/Drefetr/open-math-agents/blob/d94f64daa44176a1e20a841d37a1109aca40dbdd/RamseyRelative/Parallel/05-free/README.md) |
| 06-topology §3 | [a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b](https://github.com/Drefetr/open-math-agents/blob/a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b/RamseyRelative/Parallel/06-topology/README.md) |
| 07-blocked §1 | [e077088376417b29c0a609f8863c92d523abf7b3](https://github.com/Drefetr/open-math-agents/blob/e077088376417b29c0a609f8863c92d523abf7b3/RamseyRelative/Parallel/07-blocked/README.md) |

**Finite evidence.** From the repository root use Python 3.10 or
later with assertions enabled. [Checks.txt](Checks.txt) is the
actual Python 3.12.16 output.

~~~sh
set -eu
here=RamseyRelative/Parallel/15-three
tmp=$(mktemp -d)
python3 -B "$here/check.py" > "$tmp/checks"
diff -u "$here/Checks.txt" "$tmp/checks"
~~~

[check.py](check.py) compares the reduced site tests to every
independent site mask and every permissible hit pattern per rank.
It compares both reductions in §1 to direct choices on all labelled
triangle-free exteriors of orders 3 and 4, all
$\max(3,\alpha)\le b\le |P|$ and all ordered independent anchor rows
with the two original hit guarantees. These are abstract inputs.

The same script supplies explicit, deterministically indexed prescribed
graphs and witnesses for the local checks. It uses $n=256$, four
strings and groups of at most 128 leaves, independently of the
asymptotic scaling. It checks every edge's marking, the split of
every triangle and absence of $K_4$. It checks both signed shore
selections, both dummy choices, either designated endpoint and
the two uniform matching choices for each near, the code distances,
each string witness, a witness for every individual leaf and the
bulk conflict on both signs. It checks independence and avoidance
for $V_*$ on these inputs. The coordinates, slots and chosen rows
are constructed directly in `skeleton`. These finite graphs **omit**
the sampled edges. They are not asserted to be capped examples.
The full hosts, the simultaneous selection, all mixed-set bounds
and the universal quantifiers over repairs are proved on paper.

**Lean.** No part of this new proof is claimed as Lean-checked.
There is no solver dependency, new axiom, endpoint or certificate
change. The general implication with $T$ available and the original
anchors remains open here. The separate question of forcing a
contradiction using only singleton-anchor top projections is also
not needed for the negative answer via the full near list.
