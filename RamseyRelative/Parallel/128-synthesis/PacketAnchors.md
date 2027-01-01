# Sharing Ramsey anchors across recalled labels

The extra vertices of a transversal cannot be reduced to one.
For an independent packet $P$ at the singleton price with $q\ge2$,
**after deleting any one vertex outside the packet there is an
intrinsic maximum avoiding the entire packet**. Thus a transversal
of original maxima containing $P$ needs at least two other vertices.
This uses the bare-edge tie-break as well as mark descent.

There is a general conversion beyond that first drop. One can
simultaneously earn the full-copy price for every label and the
Ramsey recovery price **once more** on shared anchors. All edges
of the auxiliary construction are bare except for retained or
copied old contacts. The gain can be strict when the exact direct
deletion price fails and all packet multiplicities only tie on the
same cuts. A separate control defeats full copies of the prescribed
packet over *every* exterior deletion but admits the new gain.

## 1. Installation

Use one four-clique-free graph $G$ of order $n$ and safe rank $C$.
Safety excludes bare edges and triangles in the indicated host.
Fix an independent set $P$ of $m>0$ labels. Delete $R$ outside
$P$ and put $H=G-R$. Suppose that in $H$

* every safe set avoiding $P$ has size at most $C-d$,
* every safe set meeting $P$ in $l\ge2$ labels has size at most
  $C-f(l)$.

The first test keeps tips in $P$ even when the selection misses
them. Testing intrinsic rank after also deleting $P$ might
incorrectly grant a drop, as in [RecalledPackets §2](RecalledPackets.md).
One may use original safety instead in both hypotheses.

Choose integers $0\le t<d\le C$, $a=d-t$, and require
$$
                 f(l)\ge t+(a-1)l\qquad(2\le l\le m).             \tag{1}
$$
For example the singleton price $f(l)=q(l-1)$ works if
$2(a-1)+t\le q$. More generally $ql-p$ works whenever
$(q-a+1)l\ge p+t$ in the displayed range. This is applicable to
the all-subsets price from [PacketOwners §6](PacketOwners.md).

Use a triangle-free graph $Q$ of order $M(a)$ and independence
number $a$, with independent anchors $u_1,\ldots,u_a$. Here
$M(j)$ denotes maximum triangle-free order at independence cap
$j$. Replace the packet by $a$ representatives of each label,
one at each anchor, all representatives mutually independent.
A representative keeps the old exterior contacts of its label
and meets precisely the neighbours of its anchor in the added
graph $Q-\{u_1,\ldots,u_a\}$. There are no other edges from that
graph into the old exterior. Equivalently, each anchor stands
for **all** the labels, but each label keeps its own old contacts.

**Theorem.** This gives order and cap respectively
$$
        n-|R|+m(a-1)+M(a)-a,\qquad \text{at most } C-t .           \tag{2}
$$

Every edge touching the added nonanchors is bare by triangle
freeness of $Q$ and the absence of contacts to the old exterior.
All other triangles project to triangles of $H$. Hence there is
no four-clique and old bare contacts remain bare when copied.
For a safe selection let $U$ be its old exterior part, $l$ its
number of represented labels, $j$ the number of different anchors
used. Its nonanchors together with those $j$ anchors are independent
in $Q$, hence there are at most $a-j$ selected nonanchors.

For $l\le1$ there are at most $j$ representatives, and $|U|\le C-d$.
For $l\ge2$ restoring the labels gives $|U|+l\le C-f(l)$.
At most $jl$ representatives occur. The total is at most
$$
       C-f(l)-l+jl+a-j\le C-f(l)+(a-1)l\le C-t .
$$
This is the shared-colour construction of
[CoupledTraces](CoupledTraces.md) with a new supply of every
colour at every label. The deficit pays for collisions only when
several distinct labels actually occur.

One may also omit a prescribed subset of the old contacts at each
representative. In the multi-label estimate choose one selected
representative per label and clear from $U$ the union of their
omitted contacts. This works when the cost is at most the slack
in (1), with no cost at all needed for the single-label estimate.
The choice may depend on the selection. Removing contacts cannot
create any triangle.

## 2. Two consequences in a first failure

Use [maximum order, minimum marks, then minimum bare edges](DistanceRecovery.md)
at a least failing cap. Write $\Delta_t=M(C)-M(C-t)$.
For each admissible test it is necessary that
$$
               |R|\ge m(a-1)+M(a)-a+\Delta_t .                   \tag{3}
$$
A strict violation gives either more order at $C$ or a concrete
net deletion strictly below $\Delta_t$ at cap $C-t$. The latter
actually forbids equality too by the original order excess.
This is one common bill, even when $P\cup R$ consists of several
successive cuts.

**The one-vertex tie.** Suppose $f(l)\ge l$ for $l\ge2$. For
any $y\notin P$, if $H=G-y$ has no safe $C$-set missing $P$,
use $d=a=1$, $t=0$, $R=\{y\}$. The nonanchor of the single
edge $Q$ replaces $y$ by a point meeting exactly $P$. At every
label erase one contact in $H$. These erasures are legal by the
slack rule, even for $l=2$. Every vertex has degree at least two.
Indeed deleting a closed neighbourhood allows its centre to
return and hence costs at least $n-M(C-1)\ge3$ by disjoint union
with an edge. Thus each label has a contact left after deleting
$y$, and independence makes the $m$ erasures distinct.

The cap holds and order ties. No mark is added. The edge count
falls by $\deg_G(y)+m-m>0$. Thus either marks decrease or the
bare-edge tie-break improves. This proves the assertion in the
introduction. It also excludes $P$ itself as a transversal, since
an intrinsic maximum in $H$ was safe in $G$. This extends the
whole-cut exclusion of [MinimumRecall §1](MinimumRecall.md) for
independent packets at the stated price. It does not cover a
general dependent cut or a price of only one on pairs.

**After a partial transversal.** If $P\cup R_0$ hits all maxima
and $q\ge2$, any further deletion $Z$ outside $P\cup R_0$ that
removes all safe $(C-1)$-sets avoiding $P$ in $G-(R_0\cup Z)$
must satisfy
$$
                  |R_0|+|Z|\ge m+3 .
$$
Indeed use $d=a=2$ and $M(2)=5$. Thus when the extra part is
small, many further losses must be tolerated by the residual
family of optima **missing the entire packet**. This concerns
sets safe with the remaining label tips. The same application
of (3) works at every allowed depth.

## 3. A gain when even the mixed bill for ordinary copies fails

Use the path packets of [RecalledPackets §§4–5](RecalledPackets.md)
with $b$ packets all of the **same** size $m$. For clarity each
label owns $q+1$ paths of four vertices, seeing their first ends.
All the other labels in that packet see the last ends. The paths
alone have rank $p_0=2m(q+1)$ in one packet. Selecting one label
keeps this path rank and selecting $l\ge2$ loses $(q+1)l$ path
points, so the whole packet has rank $p_0+1$. Use disjoint packets
and a triangle-free Ramsey component for the remaining cap.
One can join one path point per packet to the same vertex outside
a fixed core maximum, preserving all the simultaneous lower bounds.

As in that paper take $N$ large, $b=\lfloor(\log N)^{1/4}\rfloor$,
$q=2b$ and choose $C\in[N,2N]$ with
$\Delta_j(C)\le A j N/\log N$ for $1\le j\le N/2$.
This follows by walking backwards from $2N$ by any violating
interval until none exists. Crossing below $N$ would charge
more than $M(2N)$ for large fixed $A$ by Ramsey growth.
Set $m=\lceil 2A N/\log N\rceil$. The packet cap $b(p_0+1)$
is $o(N)$, so the core exists and the order ratio tends to one
by the same interval bound.

At prefix $j$, remove the labels of the first $j$ packets at
cost $jm$ and drop $j$. Any full copies on **any** packet labels,
including erased ones, contribute at most $m(j-t)$ sites at
target $C-t$, counting just new sites. Indeed a maximum using
one label per intact packet can simultaneously take the largest
new multiplicity in each packet, also in each recalled packet
where that multiplicity is positive. Each path still supplies two
points. Thus net loss is at least $mt$, strictly above $\Delta_t$
for $t>0$, and at least zero for $t=0$.

Instead take $P$ to be the first packet's labels, $R$ the next
$j-1$ packets' labels. Apply (2) with $a=d=j$. This is the same
opening, counting the first packet as removed and rebuilt. Its
net gain at cap $C$ is exactly
$$
                            M(j)-j .
$$
This grows without bound. The displayed cuts are inclusion-minimal
and have cheap alternatives. No assertion about all deletions of
this example is needed.

## 4. An obstruction to full copying at every exterior deletion

Here the packet has two labels $x,y$ but the depth $h$ is unbounded.
This control separates operations at unchanged cap. Direct smaller-cap
deletion can already pay here, unlike Section 3.

Take a triangle-free Ramsey extremizer $Q$ of rank $h\ge2$ and
an edge $ab$. Remove $a,b$ and give $x,y$ their respective
remaining neighbourhoods, **without** joining $x$ to $y$.
Join $x$ to $y$ by $2h$ internally disjoint paths of length three
with fresh interiors. There are no other edges. These instructions
give a triangle-free graph.

Put $c_0=2h$, the number of path interiors counted as pairs.
The cap is $C=c_0+h$. Either singleton label admits a maximum.
In $Q$ use a maximum through the corresponding endpoint, necessarily
missing the other endpoint. Such a maximum exists by cloning at
Ramsey order. In each path take the interior point opposite the
selected label. With no label at most $c_0+h$ points fit.
Both labels together exclude every interior point. Even counting
$h$ points in $Q-\{a,b\}$, the deficit is at least $2h-2$.
Deleting all of $Q-\{a,b\}$ as $R$ gives the test in (1) with
$a=d=h$. Rebuild using $h$ independent anchors in the same
Ramsey graph $Q$. The order gain by (2) is exactly $h$.

**Why full copies cannot gain.** Permit arbitrary deletions among
the path interiors and in $Q-\{a,b\}$, and arbitrary label
multiplicities $p_x,p_y$, including zero. Let $k$ count deletions
in $Q-\{a,b\}$. For $i=x,y$ let $e_i$ count deleted interior
points opposite $i$. Their two lists partition the interiors.
The $c_0-e_i$ surviving points on the corresponding list can
accompany the entire fibre of $i$ when the other fibre is omitted.

In the surviving part of $Q-\{a,b\}$ restore
$\max(0,p_i-e_i)$ copies of each endpoint, this time joining
the two fibres completely as in the original $Q$. The resulting
triangle-free graph has rank at most $h$. Any selection using
one fibre can append the compatible selection of size $c_0-e_i$
in the actual installation using all $p_i$ copies there. If the
auxiliary selection has $v$ points off the fibre, this gives
$v+p_i\le h+e_i$. A selection using no fibre already lies in $Q$.
Ramsey order now gives
$$
            p_x+p_y-e_x-e_y\le k+2,
$$
so the full-copy gain is nonpositive. This compares all exterior
deletions on this one host. It does not assume that maxima through
the two endpoints coincide.

The general step still missing is to force an affordable exterior
deletion for a packet from one actual first failure. The examples
do not have first-failure order, and neither provides that
existence claim. [Checks](packet_anchors.py) test the constructions
and the accounting. No numerical endpoint is involved.
