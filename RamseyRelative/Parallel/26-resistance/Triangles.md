# All eight triangles at almost every label

**Theorem.** For every $t\ge1$ there is an all-terminal K₄-free host
of order $680+2t$ and exact safe cap $306+t$ with one good signing
satisfying the following.

* Both signed exteriors are connected and every exterior label lies
  on a top of each sign. All four outside bipartite minima are two
  and none admits an independent hit.
* The same $2t$ labels, all but 674 exterior labels, are exceptional
  for all eight orders of [§4](README.md#4-eight-triangles-through-one-point).
  They lie in $Z-N[V_0]$ on each order with the cover from §3.
* Every order succeeds even with $Y=T=\varnothing$ after deletion.
  The nine direct edges work with both anchors fixed and the other
  rows free. A common neighbourhood extends each unchanged side.

Thus the triangle pattern alone does not certify resistance. This
high-degree family gives no sharpness claim for the exponents.

## 1. Construction

[triangles.py](triangles.py) specifies every label and edge. Edges
given without a colour are bare. Use root 0, its bare neighbour 1
and the square with shores $(2,3),(4,5)$. The root spokes have
sign 0 to the first shore and 1 to the second. Cross edges on local
indices $i,j$ have sign $1\oplus i\oplus j$. Add a bare pair
$q_0,q_1$ without boundary contacts.

**Four cores.** Use two copies at each shore of the 40-point core
from [15 §2](https://github.com/Drefetr/open-math-agents/blob/6ffb64189c5b13884111468b3f4497d4f8a77c31/RamseyRelative/Parallel/15-three/README.md).
Write $a_0,a_1$ for the own shore and $c_0,c_1$ for the other.

* For $s,i\in\{0,1\}$ and $0\le j<4$, join $h_{sij}$ to $a_i$
  in sign $s$. For $j<2$ join it to $c_j$ in sign $i\oplus j$
  and join $h_{s0j},h_{s1j}$ in sign $1-s$.
* Match $h_{0ij}$ to $h_{1,1-i,\bar j}$ by a bare edge, with
  $\bar j=1-j$ for $j<2$ and $\bar j=j$ otherwise.
* For each $i,j,k$ with $0\le j,k<4$ and $\max(j,k)\ge2$ put
  a guard attached by a bare edge to $a_{1-i}$. Join $h_{0ij}$
  to $h_{1ik}$ in sign 0 and the guard to them in signs 1 and 0
  respectively.

In one copy all 24 guards and the eight $h$ points with first
index $s$ give an independent 32-set on sign $s$, inside the
two own rows. A safe set uses at most 32 by the matching. At
equality all guards occur. Choosing $h_{0ij}$ forces the zero
choice in slot $(1-i,\bar k)$ whenever $\max(j,k)\ge2$, by the
guard triangle. These implications are symmetric and connect all
slots via columns 2 and 3. Hence the chosen $h$ points have one
first index. Each opposite link $c_j$ makes a triangle with the two
chosen points of column $j$, so either opposite link costs at least
one unit per copy.

The only edges between $h$ points with equal first index are the
cross-$i$ pairs at $j<2$. No third $h$ sees both ends of such a
pair. A matching neighbour would need a nonmatching cross-index
edge between two low columns, while a high-column neighbour would
need both values of $i$. The remaining $h$ edges are bipartite.
Thus the core triangles are the guard triangles, the two-$h$
triangles on nonmatching cross-index edges at $a_i$, the two-$h$
triangles at $c_j$, and $a_i c_j h_{sij}$ for $j<2$. Each splits
and none has a fourth common neighbour. Matched edges and guard
spokes are bare.

**The repeated triangles.** Add a bare matching $u_i v_i$ for
$1\le i\le t$. Use two banks of 16 fresh points each, one for
all $u_i$ and the other for all $v_i$. In each bank, for every
link $d$ and sign $s$, take fresh $x,y$. Write $a$ for the missing
partner of $d$ on sign $s$ and $a'$ for its shore mate.

| Edges | Sign |
|---|---|
| $dx,ax$ | $s$ |
| $dy,a'y,xy$ | $1-s$ |
| $wx,wy$ for every matching endpoint $w$ belonging to this bank | $s$ |

Join $q_0$ by a bare edge to the first bank's $x$ for $d=2,s=0$.
The new triangles are $adx,a'dy,dxy,wxy$. They split. There is
no fourth common neighbour since $d$ misses $w$, the mates $a,a'$
miss one another and distinct bank pairs have no connecting edges.
Matched endpoints have no common neighbour.

**Four pools.** Give each link $i$ a separate pool $F_i$ of 120
bare neighbours. Reserve seven positions numbered 0 through 6
in each. At each shore assign distinct nonreserved pool points
to the 80 core points of the other shore and all 32 bank points.
Give each assignee a bare edge to its assigned point. Choose from
a pool whose link the assignee does not see. Each assignee sees at
most one link per shore and even a single pool has 113 available
positions.

Join the pool unions completely across the shores except for
edges between reserved points and the edge between the two points
assigned to any one bank label. All these new edges are bare. There
are no edges inside a pool union. A pool point has at most one
assignee, the two assignments at a bank label are nonadjacent and
the pool link cannot complete a triangle at an assignment. Every
signed edge was marked already. This proves the K₄ and signing
claims. The pool graph is connected, as each pair of points on
one shore has a common neighbour across. All cores, banks and
$q$ points reach it by bare edges. Each matching endpoint sees
a bank pair on each sign, proving exterior connectivity.

## 2. Full ambient cap

Put $b=305+t$. Take the exterior part $I$ of any safe set. If
both shores' pool unions occur, there are either only reserved
points there or one omitted assignment pair. Each nonreserved point
has at most one nonneighbour across, itself nonreserved if present.
Thus at most 28 pool points occur. The same bound holds with neither
shore present. Even allowing 128 core points, 32 bank points, one
$q$, $t$ matching endpoints and five boundary vertices gives at most
$194+t$.

Otherwise count in the single present shore. Each selected point
of an opposite core or a bank costs a different missing point from
the 240 available. The two own cores give at most 64, so
$$
 |I|\le240+64+1+t=b.
$$
Every missed reserved point is a further unit of loss. Each own
link costs a distinct reserved point. Either opposite link costs
a unit in each own core, enough for both opposite links. At most
one of the root and 1 occurs. This proves the full bound $b+1$.

For each sign and shore take both independent own core selections,
all 240 own pool points, either $q$ and an arbitrary endpoint of
**each** matching edge. This top gains the root, proving equality.
Its projection off the shore consists precisely of the chosen $q$
and matching endpoints. All tops take a $q$ by the upper bound,
so that edge gives an outside bipartite transversal. Every
independent outside choice misses one endpoint of each of the
$t+1$ edges, giving a displayed top it misses.

Every bank or opposite core label can also enter a top of this
shore. Omit just its assigned point and use $q_1$ and matching
endpoints in the other bank if necessary. This proves participation
of every exterior label on each sign.

## 3. The triangle test

Fix $d,s$. In the bank of an endpoint $w$ take the corresponding
$x,y$. They lie in $X,\bar X$ of [§3](README.md#3-an-absolute-bound-using-both-signs),
and $wxy$ gives the required triangle. The endpoint is in $Z$
and has no current neighbour in $R=D-A$. Indeed every bank
neighbour on this sign is shared now or on the opposite sign.
A current neighbour also in $D$ must be shared with $a$. It can
come from the pair indexed by $d$ or by $a$ on this sign. In the
former case its mate is in $\bar X$, in the latter its mate
misses $d$. All its other exterior neighbours miss $d$, including
its assigned points. Hence no such neighbour sees $\bar R$ in
the other exterior. This puts $w$ outside $N[V_0]$ on all eight
orders.

Even $x,y$ together can be used in a current top. Replace their
two distinct assigned points in the anchor shore selection and
use $q_1$ and matching endpoints from the other bank. This does
not imply that the top needs this particular witness.

## 4. Positive controls

For an order $a,a'$ with missing partner $d$ of $a$, take $K_0$
to be positions 0, 1, 2 in all four pools. Use these rows with
both anchors fixed.

| Graph | $Y$ | $U=W$ | $V$ | $T$ |
|---|---|---|---|---|
| Delete $xv$ | empty | $K_0$ | positions 3, 4 in $F_a,F_d$ | empty |
| Direct | $\{q_0\}$ | $K_0$ | $\{q_1\}$ | positions 3, 4 in all pools |

All reserved points are jointly independent. The rows are disjoint
where required. By §2 a rank $b-i$ trace for $i=0,1,2$ misses at
most $i$ reserved points of the single present shore. Thus $K_0$
pays all three ranks and the indicated positions 3, 4 pay both
upper ranks. In the first row this covers $yv,vt,xvt$. In the
second $yv$ is paid by the compulsory $q$ edge. Remaining tests
use the anchors or $K_0$.

Finally add a vertex with neighbourhood $K_0$ to either unchanged
side. The boundary admits a perfect matching consisting of the
root edge to 1 and the two retained link edges. An independent
set of size $b+1$ therefore has at least $b-2$ exterior labels
and meets $K_0$. This proves the two extensions without using
any safety implication for the edited graphs.
