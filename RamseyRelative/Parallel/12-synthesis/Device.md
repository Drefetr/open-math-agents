# A two-trigger device tolerating any fixed number of releases

Fix an integer $k\ge1$. The external vertices are two anchors
$a_0,a_1$ and two distinct triggers $e,f$, all four distinct.
At most one trigger sees an anchor, and it sees at most one.
The following finite device depends only on $k$. Its private vertices
are two sets $E,O$ of size $r$ each and a set of decoys. Join all
of $E$ to one anchor and all of $O$ to the other, choosing the
order as specified below. No decoy sees an anchor.

* All new edges are bare. Add no edge between external vertices.
* A selection avoiding the new edges uses at most $r$ private
  vertices, at most $r-1$ if both triggers are selected.
* With anchors absent and at most one trigger selected, all of one
  of $E,O$ is available.
* With anchors and triggers absent, for **every** bipartite subset
  $L$ of the private graph with $|L\cap(E\cup O)|\le k$, there
  is an independent set of $r$ private vertices disjoint from $L$.
* The graph induced on $E\cup O$ contains $k+1$ mutually anticomplete
  induced paths of three edges.

The idea is to make each selected decoy cost an empty matched pair.
For a full choice avoiding $L$, one coordinate sum puts all released
labels on a common level. Empty that entire level and replace it with
decoys. For upper bounds we must also pay for choices mixing
different coordinate sums.

## 1. Grid and the cost of a change of parity

Set $q=1009$, $d=(q-1)q^k+1$ and $G=(\mathbb Z/q\mathbb Z)^d$.
Use $n=h^{20}$ separate copies, taking the integer $h$ sufficiently
large **after** fixing $k$. All constants below can depend on $k$.
Fix a successful finite device before any asymptotic host construction.
Put $r=nq^d$. Each copy contains the pairs $E_x,O_x$ for $x\in G$
with edges
$$
       E_xO_x,\qquad E_x O_{x+\epsilon_i}\quad(1\le i\le d),
$$
where $\epsilon_i$ is the coordinate unit vector. A **hole** is
an index where neither point of the pair is selected. A selected
decoy or trigger seeing $O_x$ forces $E_x$ unless there is a hole
there. Along a line in coordinate $i$, an interval with no holes
propagates a choice of $E$ forwards. Consequently forcing $E$
at its first index and $O$ at its last costs at least one hole
in the closed interval, including its endpoints.

A direction $\phi$ is the sum modulo $q$ of any $q$ distinct
coordinates. For each direction fix one of these coordinates
$i(\phi)$ and partition each copy into lines parallel to
$\epsilon_{i(\phi)}$. On such a line the level $\phi(x)$ runs
through $0,\ldots,q-1$ in order. Signed levels are read modulo $q$.
Along any grid edge from $E$ to $O$, each direction increases by
zero or one.

Reserve a different copy for each direction. In its reserved copy
choose one line of that direction and join $e$ to the $O$ at level
350 and $f$ to the $E$ at level 360. These are all trigger contacts.
Choose the attachment of $E,O$ to the anchors so no trigger sees
the anchor of its contacts. If both triggers occur, the interval
$[350,360]$ in this copy costs a hole. If at most one occurs we
can take a whole parity avoiding it when the anchors are absent.
In $k+1$ different copies the paths
$O_0,E_0,O_{\epsilon_1},E_{\epsilon_1}$ have the last property
of the statement (subscripts here are grid indices).

## 2. The five packets on each copy

For every copy and direction $\phi$ put five packets numbered
$j=1,\ldots,5$ in cyclic order. In each packet put one decoy
per $\phi$-line of that copy. Join consecutive packets completely
within that copy and direction. Initially these are the only
decoy-decoy edges.

The decoy on a line in packet $j$ sees $O$ at level $-j$ and
$E$ at level $j$ there. It also sees one point at each level
$$
     50+52b+8a+j,\qquad b=0,1,2,3,\quad a=0,1,2,3,4.
$$
The point is $O$ if $j\le b+1$, and $E$ otherwise. The four
bands are disjoint and all lie between 51 and 243.

On any one line, a selected decoy costs a hole in $[-5,5]$.
If there are at least two selected decoys there, say $j<j'$,
use band $b=j-1$. In each of its five rounds $a$, the earlier
contact forces $E$ and the later one forces $O$ unless a hole
intervenes. This gives five disjoint charges, enough for all
decoys on that line. Thus for any fixed direction, all of its
selected decoys can be paid on disjoint indices of its own
lines, in the levels
$$
               W=[-5,5]\cup[51,243].
$$

There is a compatible full choice for **each** packet $j$.
Omit every pair at level zero. Take $O$ at levels
$1,\ldots,\theta_j-1$ and $E$ at levels
$\theta_j,\ldots,q-1$, where $\theta_j=50+52(j-1)$.
These choices are independent across the entire copy since
an edge from $E$ only stays at its level or advances one.
They avoid the indicated packet's contacts. They also avoid
$O$ at levels $-1,\ldots,-5$ and $E$ at levels $1,\ldots,5$
regardless of $j$. Taking the entire packet recovers exactly
the $q^{d-1}$ missing points.

## 3. Extra contacts for mixed selections

Assign each decoy some nonreserved copies. We can require
both of the following.

* Each decoy receives $O(h)$ assignments and each copy is
  assigned to $O(h)$ decoys.
* Every set of $s\le n/100$ decoys has at least $s$ different
  assigned copies in its union.

Indeed the number of decoys is a constant times $n$. Assign
each possible incidence independently with probability $h^{-19}$.
Degrees have means $O(h)$ so a sufficiently large constant times
$h$ suffices simultaneously by the binomial upper tail, or by
counting subsets of that size. For $1\le s\le n/100$, fixing
$s$ decoys and $s-1$ copies, the probability all assignments of
these decoys lie there is at most $\exp(-sh/2)$ since at least
$n/2$ nonreserved copies remain. Summing over
$\exp(O(s\log h))$ choices, then over $s$, gives probability
tending to zero.

For a decoy of direction $\phi$ and packet $j$, in **each**
assigned copy add the following contacts for every other
direction $\psi$. Take a $\phi$-line centred at an index with
$\phi=0,\psi=400$. Such an index exists by using a coordinate
of $\psi$ outside the defining set of $\phi$. The decoy sees
the $O$ at $\phi=-j$ and $E$ at $\phi=j$ on this line.
Its entire charging interval lies at $\psi$-levels in $[395,405]$
since each step changes $\psi$ by zero or one. In particular it
avoids $W$ in direction $\psi$. Repeated edges just count once.

These extra contacts are compatible with every full choice of
§2 in direction $\phi$, even in a copy using a different packet.
All prescribed edges remain bare. For a decoy its $E$ and $O$
contacts are separated in $\phi$-level by cyclic distance at
least two, including across different lines. Thus they are
nonadjacent. Adjacent packets have disjoint sets of contact
levels by their private residues, also for extra contacts.
The complete joins form a blowup of a five-cycle. A grid edge
has no common anchor or trigger, and decoys see neither triggers
nor anchors. No external vertex outside the four named ones has
a private neighbour. This checks all potential triangles.

## 4. Separating directions

Add only edges between decoys of different directions. A pair
is eligible when it has no common neighbour anywhere in the
prescribed graph. Each decoy excludes $O(h^2)$ potential partners
across directions since it sees $O(h)$ grid points and each such
point sees $O(h)$ decoys, by §3 and the constant local sizes.
There are no common decoy neighbours across directions yet.

Put $H=\lceil n/1000\rceil$. We can ensure that every pair of
$H$-sets on disjoint collections of directions has an added
edge between them, while all added edges are bare. To see this,
sample eligible edges independently at probability $h^{-19}$.
Every tested pair has at least $H^2/2$ eligible pairs, so the
mean is $\Omega(nh)$. The binomial lower tail below half the mean
is $\exp(-\Omega(nh))$ and there are only $\exp(O(n))$ tests.
No triangle can have just one sampled edge. There are $O(n)$
prescribed decoy-decoy edges, so the expected number of triangles
with two or three sampled edges is
$$
          O(n^2h^{-38}+n^3h^{-57})=O(h^2+h^3).
$$
By Markov's inequality, with probability tending to one we
can delete all sampled edges in such triangles at cost at most
$3h^5=o(nh)$. The tests still hold. Fix such an outcome.
There is still no added edge between decoys of the same direction.

## 5. Accounting for all decoys and avoiding all releases

Given a selection avoiding all new edges, choose a direction
$\psi$ with fewer than $4H$ selected decoys outside it.
If there are fewer than $4H$ selected decoys in total, any
direction works. Otherwise a direction with at least $H$
selected decoys must exist. If none did, accumulating directions
until reaching $H$ would use fewer than $2H$ decoys and leave
at least $H$ elsewhere, contradicting §4. Once a direction
reaches $H$, fewer than $H$ remain elsewhere by the same test.

Pay the $\psi$-decoys by §2, and if necessary pay one further
hole for the triggers in its reserved copy outside $W$. Since
$4H\le n/100$ for large $h$, Hall's theorem and §3 match the
remaining decoys into distinct nonreserved copies. In each use
the charging interval supplied for this rival $\psi$. These
holes are disjoint from all previous charges and from one
another. There are at most $r$ grid labels available before
holes are counted. This proves the asserted upper bound after
including every selected decoy.

Finally let $L$ be as in the statement. Across all copies
list the at most $k$ grid indices used by $L$, allowing repetitions.
The $d$ coordinate columns of this list have at most $q^k$
different patterns. Some $q$ columns coincide. Their sum $\phi$
vanishes on every listed index. In each copy some packet of
direction $\phi$ misses $L$ entirely, since one representative
from each would give a five-cycle in $L$. Make the full choice
of §2 for that packet in that copy. These choices avoid $L$,
are compatible by §§3–4 and attain $r$. This proves the device
lemma for every fixed $k$.
