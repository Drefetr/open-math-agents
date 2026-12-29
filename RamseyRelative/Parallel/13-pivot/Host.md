# Obstruction to every full neighbourhood pivot

For arbitrarily large $b=C-1$ there is a finite K₄-free host of exact safe
cap $C$ with a good signing and an alternating root as in the
[main note](README.md). Take the entire host as terminal. On the same
labels, for both signs, both shores and both matching orders, we have
the following conclusions.

* Both shores have disjoint rows. All four outside regions admit a
  bipartite top transversal, none an independent one.
* The sole exterior contact of $p$ is the same bare $e$ on both sides.
  Both near deficit lists are nonempty.
* Fix $X=A,U=A',Y=D',T=D,V=\varnothing$. **No** successful $X',W$
  have $N_J[q]\subseteq X'\cup W$ for **any** $q\in P$.
  Extra contacts and overlap are allowed.
* Yet there are successful $X',W$ with those same five rows fixed.

## 1. Mechanism

We arrange two properties for each ordering.

1. If $q\in A$, it sees $D'$ in $J$.
2. If $q\notin A\cup D$ and $N_J(q)\cap D'=\varnothing$, some
   $I\in F_0$ contains $q$ and lies in $N_J(N_J(q))$.

Suppose the closed neighbourhood is covered with $q\in W$. Then
$q\notin D$ and its entire open neighbourhood must lie in $X'$, hence
off $D'$. Property 1 excludes $q\in A$. By property 2 the independent
$X'$ cannot meet $I$, contrary to the $xzt$ test. If $q\in X'$ reverse
both indices and interchange $x,u$, $z,w$ and $y,t$. This preserves
the nine edges. The argument includes centres touching either added
vertex of $K$.

## 2. Two classes giving the tops

Let $n=h^{20}=b$ for sufficiently large integer $h$. Use the boundary
and two 40-point cores of [Example §1](../../Bipartite/Example.md).
Root $r$ has the bare edge $rp$ and four spokes signed by shore. Sign
the link $a_i c_j$ by $1\oplus i\oplus j$ for $i,j=0,1$. There are no
other boundary edges. Add exterior vertices $e,f$ with bare edges
$pe,ef$. There are no further contacts to $p$ or $r$.

For each shore (temporarily called $a$, with opposite shore $c$)
make a top class. Its core uses vertices $h_{sij}$ for bits $s,i$ and
columns $0\le j<4$. Join these to $a_i$ in sign $s$ and, if $j<2$, to
$c_j$ in sign $i\oplus j$. For $j<2$ join $h_{s0j},h_{s1j}$ in sign
$1-s$. Match $h_{0ij}$ to $h_{1,1-i,\bar j}$ by a bare edge, with
$\bar j=1-j$ for $j<2$ and $\bar j=j$ otherwise. For each $i,j,k$ with
$\max(j,k)\ge2$ add a guard attached to $a_{1-i}$ by a bare edge.
Join the guard to $h_{0ij},h_{1ik}$ in signs 1 and 0 respectively
and join these last two in sign 0. Complete the class with $n-33$
independent fillers split as evenly as possible between bare attachment
to $a_0$ and to $a_1$. The classes are disjoint.

The marking, K₄ check and slot proof are those of
[Example §§1–2](../../Bipartite/Example.md). In brief the core triangles
use a cross pair and an $h$, or $c_j$ and a same-sign pair, or a guard
or $a_i$ and the guard's two $h$ neighbours. They split, with no fourth
common neighbour. The eight matched pairs and 24 guards bound safe
occupancy by 32. At loss zero or one all selected $h$ labels have the
same first bit. Indeed choosing state 0 in a matched slot $(i,j)$
rules out state 1 in $(1-i,\bar k)$ when its guard is present.
The four slots of columns 2 and 3 form a bidirected four-cycle, with
each other slot joined both ways to the two opposite-index slots there.
Deleting one slot or one arc leaves strong connectivity. Thus at 32
both $c_j$ are excluded by the same-sign pairs, and at 31 at least one
is excluded. In either sign $s$ all guards and the eight $h_{sij}$
form an independent 32-set of that side.

Make one additional small class. For each original core point $q$
with a side contact to a link vertex $a$ (bare also counts), and
the retained matching partner $d$ of $a$ on that side, add a fresh
point $g$ with neighbours $q,d$. Do this for both signs and both
shores, using separate points for each request. If $qd$ is absent
both edges are bare. Otherwise $qd$ has the opposite sign by
triangle-freeness of the side, and both new edges get the chosen sign.
The only new triangle then splits and cannot have a fourth common
neighbour. This supplies property 1 for core points. Each $g$ has a
single link contact in the host.

## 3. Classes giving the near sets

Take the following packets. Their number is constant in $h$.

* In each top class divide its fillers into 20,000 nearly equal parts.
* Use a singleton for every core point and every $g$.

Each packet is host-independent. For **each** of the four cross pairs
$a_i c_j$ make one near class per packet and one additional near class.
The class is intended to miss $a_i,c_j$ on the sign missing their edge.
Its $n-2$ vertices are independent. Two are markers attached by bare
edges to $a_{1-i}$ and two more are markers attached to $c_{1-j}$
in the same way. Join $f$ to all markers by bare edges. The remaining
$n-6$ vertices are ordinary, with no link contact.

For a near class $L$ let $Q_L$ be its assigned packet. For an additional
class instead take as $Q_L$ **all markers in other classes**. These
markers remain independent since they share $f$ and we forbid new
triangles. In all cases $|Q_L|\le n/10000$ for large $h$. Match each
$q\in Q_L$ to a distinct ordinary point $d_L(q)$ in $L$ by a bare
edge. Allow no other edges between $Q_L$ and $L$. Call ordinary points
outside the image of $d_L$ free fillers. No matching edge makes a triangle.
An ordinary endpoint has just this one prescribed neighbour and is
itself in no packet. Neither $e$ nor $f$ belongs to any class.

The following sets stay independent even in the host.
$$
 I_L=L\cup\{e\},\qquad
 I_{L,q}=(I_L-\{d_L(q)\})\cup\{q\}\quad(q\in Q_L).
$$
They have size $n-1$. The first is in $F_0$ for the indicated missing
pair, and so is the second whenever $q$ misses the two indicated
rows on that sign.

## 4. Separating the classes

Apply [Separation](../../Components/Separation.md) on the union $P_*$
of the classes, excluding $e,f$ and the boundary. Use all cross-class
nonedges without a common neighbour anywhere in the prescribed host,
except for the exclusions $Q_L$ against $L$. Here are details verifying
the lemma.

* There are $O(1)$ classes and $O(n)$ points. Prescribed degree on
  $P_*$ is $O(1)$ including the matching edges. Thus internal
  distance-one and distance-two restrictions exclude $O(n)$ pairs.
  Common neighbours outside $P_*$ cost $O(n)$ more pairs. Indeed $f$
  sees only constantly many markers, and each link vertex has all but
  constantly many of its contacts in just one class.
* For two threshold sets of size $k=\lceil n/1000\rceil$ in disjoint
  collections of classes, the packet exclusions cost at most
  $2kn/10000$ pairs by summing over the near-class endpoints in either
  set. Thus at least half the pairs remain eligible.
* In each top class use all its fillers as the expansion target and
  all points of $P_*$ outside it as the external list. An external
  point sees at most one link on that shore, losing at most half the
  fillers up to rounding. A near-class point loses at most $n/10000$
  more to its packet exclusion. The bounded internal degrees cost
  $O(1)$, leaving at least $n/3$.
* For a near class $L$ use its free fillers as target and all of
  $P_*-(L\cup Q_L)$ as external list. These fillers have no prescribed
  neighbours. Other packet exclusions cannot remove pairs with them
  because no ordinary filler is in any packet. For the small class
  both lists can be empty.

Fix the resulting bare edges. The maximum degree on $P_*$ is $O(h^3)$.
We make one more deterministic addition. For every ordinary point of
every near class give it a neighbour among the top fillers attached
to **each** link vertex. For each marker, top filler and $g$, do this
for both link vertices on the shore opposite its own attachment.
Use a bare edge, retaining any existing suitable neighbour. For these
requests the target top class always differs from the source class.
Keep all packet exclusions. The source has no contact to the target
link vertex, so there is no common neighbour outside $P_*$ with a
target filler. Within $P_*$ exclude distance at most two. Give any
target filler at most $h$ new incoming edges. There are $O(n)$ requests
in all, so only $O(n/h)$ targets can be full. Degrees stay $O(h^3)$
and at most $O(h^6)$ candidates are lost to internal distance.
At least $(n-33)/2-O(1)$ targets were available before exclusions
and the packet rule costs at most $n/10000$. This proves existence
at every step. No top or near class changes internally.

## 5. Adding the common neighbours

For each $L$ introduce fresh vertices called hubs. They have no edges
to one another, to $f$ or to the boundary. Every hub sees $e$. We
specify the rest of its neighbourhood as an independent subset of
$P_*$. Thus every incident edge is bare.

First cover each $L$ by blocks of at most $h^{16}$ members. Give each
block a hub seeing it and all four markers of $L$. Every member of $I_L$
is now reachable from $e$ or any marker of $L$ by a walk of length two,
including the starting point itself.

We also want a two-step walk from each $q\in Q_L$ to every point of
$I_{L,q}$. Assign distinct binary words of equal positive length
$O(\log n)$ to the points of $L$. Give $q$ the word of $d_L(q)$.
For each bit and each value, take the members of $Q_L$ with this
value and the points of $L$ with the other value. Their union is
independent because the only edges between the two sets of labels
could be matched pairs. Split each side into blocks of size at most
$h^{16}$ and put a hub over every pair of blocks, one from each side.
Different words differ at some bit. Thus each $q$ shares a hub with
every member of $L$ except possibly its matched point, and also has
a two-step walk to itself and to $e$.

There are $O(h^8\log h)$ hubs in total. Enlarge each hub neighbourhood
separately by $h^{10}$ top fillers **at each link vertex** and $h^{10}$
free fillers **in each near class**. This is possible greedily. The
set chosen so far within $P_*$ has size $O(h^{16})$, so it and its
neighbours within $P_*$ exclude only $O(h^{19})$ labels from any pool
of size at least $n/3$. No such label sees $e$. Different hubs may use
the same fillers. All prescribed independent sets from §3 survive.
This finishes the host. In particular good signing and K₄-freeness
follow from §2 and the bare additions. Each exterior vertex sees at
most one link vertex per shore.

## 6. Safe cap and the relevant ranks

Let $I$ be the exterior part of any ambient-safe set. It suffices to
study $|I|\ge n-4$ since the whole boundary has six vertices.
The number of hubs is $o(n)$, and $I$ contains at most one of $e,f$.
By Separation all but fewer than $\lceil n/1000\rceil$ points of
$I\cap P_*$ lie in one class, necessarily a top or near class.

If the dominant class is a top class, let $j$ count all other points
of $I\cap P_*$. At least $10j$ top fillers are lost by expansion.
The core contributes at most 32, so $|I\cap P_*|\le n-1-9j$.
If the dominant class is $L$ of near type, count in $j$ only those
other points outside $Q_L$. Those in $Q_L$ cost distinct matched
points. The $j$ remaining points cost $10j$ **free** fillers, so
$|I\cap P_*|\le n-2-9j$. Both uses of expansion are within its
small-set range.

If a hub is present, in either bound replace the loss $10j$ before
adding back $j$ by at least $\max(10j,h^{10})$. This costs at least
$0.9h^{10}$ net, more than all hubs together plus six. Thus no hub is
present. Now $j=0$ in either case.

* In a top class let $s$ be the number of missing fillers and $\delta$
  the core loss from 32. Then $|I|\le n-s-\delta$. At most $s$ links
  of its own shore are available, by their disjoint bare filler groups.
  At most $\delta$ links on the other shore are available by §2. At
  most one of $r,p$ is possible.
* In a near class let $l$ count missing markers. Then
  $|I|\le n-2-l+|I\cap\{e,f\}|$ since swaps never remove markers.
  At most $2+\lfloor l/2\rfloor$ links are available. With neither
  $e$ nor $f$, even adding these links and one of $r,p$ fits.
  With $f$, all four markers are missing, so even five boundary
  points fit. With $e$, the point $p$ is forbidden. If $r$ is used,
  at most two links are possible by the root triangles. For $l\ge1$
  this gives at most $3$ boundary points, but the bound with $l=0$
  needs care. In that case the only two available links form a cross
  pair, so at most one can accompany $r$. Without $r$ the link count
  alone fits for every $l$.

This proves the safe cap $n+1$. Each side and each top class realize
a top by taking all its fillers, its guards, the eight $h$ labels
of that sign and either $e$ or $f$. The root can be added safely, so
the cap is exact. Every top uses $e$ or $f$ by the counts. In the
class of the chosen anchor shore the two displayed tops project
outside its rows to $\{e\}$ and $\{f\}$. The edge $ef$ is bare.
Hence it is a bipartite transversal and no independent one exists.
Each deficit family has an $I_L$ by §3, in each ordering.

## 7. All centres fail and the direct graph succeeds

Property 1 of §1 follows from the small class in §2 and the final
additions in §4. For property 2, ordinary points and hubs see all
four link rows, as does $f$ via the markers. For $q=e$ use $I_L$
for the specified pair. Every top-class or small-class point has a
packet for this pair. Use $I_{L,q}$ in that class. For a marker use
the additional class of the pair, choosing $I_L$ if already in it
and $I_{L,q}$ otherwise. By hypothesis $q$ misses $A,D$, so these
really are members of $F_0$. The walks in §5 prove the required
inclusion in the double open neighbourhood in **each** sign. This
establishes the simultaneous obstruction.

For a repair take one free filler per near class forming an independent
set $R$ in the host. This is possible greedily since the number of
classes is constant in $h$ and the degree inside $P_*$ is $O(h^3)$.
Put
$$
                  X'=\{f\}\cup R,\qquad W=\{e\}.
$$
Each new row is independent and avoids all link rows. Every member
of $F_0$ is in a near class with possible swaps and contains all
its free fillers. Indeed a near from a top class cannot miss a
specified cross pair, since it loses at most one filler and each
link of its own shore has many. Equality at $n-1$ in a near class
requires every free filler. This pays $F_0$, and $e$ pays $F_1$.
Every independent $b$-set of $K$ meets $\{e,f\}$, since its exterior
part has size at least $n-2$ and contains no hub. Otherwise it could
gain $e$, whose only exterior neighbours are $f$ and the hubs and
which misses $x,u$. The five-cycle test proves the repair. It drops
the inactive neighbours of $e$ and adds the representatives $R$.
No assertion concerns other signings, live routes or a critical host.
