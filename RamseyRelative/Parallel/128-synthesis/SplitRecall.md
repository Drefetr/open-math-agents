# Recalling labels without restoring lost triangle supports

An **intrinsic** rank drop after opening a packet can pay for
[distributed anchors](DistributedAnchors.md), even when putting
back a single full copy would undo the entire drop. The output
uses only bare new contacts. At order equality it strictly reduces
marks whenever the opening touched a mark.

The mechanism is to use two different independent rows for copies
of the same label. A selection using only one type has already
forgone enough copies to pay for a local correction. This works
even when every surviving link has many vertex-disjoint odd cycles.

## 1. One common opening

Let $G$ be four-clique-free of safe rank $C$. Safety excludes bare
edges and triangles. Delete $D$ once, put $E=G-D$, and **recompute**
safety there. Take disjoint nonempty groups $P_i\subseteq D$
with independent union, and integers $r_i\ge1$, $a=\sum r_i$,
$t\ge0$, $a+t\le C$. Require
$$
            |U|+\sum_i r_i(|L_i|-1)_+\le C-t-a                    \tag{1}
$$
for $U$ intrinsically safe in $E$ and $L_i\subseteq P_i$ with
$U\cup\bigcup L_i$ safe in $G$. Thus the empty trace only tests
intrinsic rank. In particular it can ignore all selections using
a pair which lost its last tip.

At a label $x\in P_i$ use its link on $N_G(x)\cap V(E)$.
Keep all edges of this link in testing independence. For returning
$x$, however, only edges **still supported in $E$** can obstruct
an intrinsically safe selection. Let $W_x$ be the endpoints of
these edges. Suppose the induced graph on $W_x$ becomes bipartite
on removing a set $Z_x$ of size $h_x$ with
$$
                         4h_x\le r_i .                             \tag{2}
$$
Require also that no edge inside $Z_x$ is still supported in $E$.
This holds for an independent $Z_x$, for instance one point on
each of disjoint odd cycles. Call this the row qualification.
No disjointness of the links, deletion sets $Z_x$, or supports
between labels is required. The $Z_x$ are not permanent deletions.

**Theorem.** There is a four-clique-free output of cap at most
$C-t$ and net loss
$$
            k=|D|-\sum_i r_i|P_i|-M(a)+a,                           \tag{3}
$$
where $M(a)$ is maximum triangle-free order at independence cap
$a$. Its marks are exactly those of $E$.

Take the shared template of [DistributedAnchors §1](DistributedAnchors.md).
Its $a$ independent anchors in a triangle-free extremizer each
stand for all the labels of one group, with $r_i$ anchors per
group. Keep the template contacts at each representative.
Give each copy of $x$ contacts to all its originally bare
neighbours in $E$. These are isolated in the link. Also give it
one shore of the bipartition on $W_x-Z_x$. Use each shore on
at least $\lfloor r_i/2\rfloor$ copies when $h_x>0$. When
$h_x=0$ use just one shore throughout. No other exterior contacts
are used. The rows are independent. Nonanchors have no exterior
contacts, and the representatives are independent. Consequently
no triangle is added, giving the assertion about marks and
preserving intrinsic safety on the exterior.

Consider a safe selection with exterior part $U$. In group $i$
let $L_i$ be the represented labels, $l=|L_i|$, $c_x$ the number
of selected copies at $x$, and $b_i$ the number of used anchors.
The nonanchors number at most $a-\sum b_i$. Groups with $l\le1$
have $\sum c_x-b_i=0$ and can be ignored in (1).

In a remaining group, using both types at $x$ excludes all of
$W_x-Z_x$. The row qualification excludes any supported conflict
within $Z_x$. For one type alone, removing $U\cap Z_x$
suffices since the opposite shore is independent. If $h_x=0$
no removal is needed. Thus the temporary cost at $x$ is at most
$(r_i-c_x)/2$, including for odd $r_i$ by (2). With both types
the cost is zero by the qualification.

The union of these corrections lets $U$ take every label of
the remaining groups in $G$. Bare obstructions were excluded,
any selected link edge needed a tip in $E$, and no conflict
can involve two labels. Within each such group the union costs
at most
$$
 \tfrac12\sum_{x\in L_i}(r_i-c_x)
 \le \sum_{x\in L_i}(r_i-c_x)-(r_i-b_i)
 = r_i(l-1)-\left(\sum_{x\in L_i}c_x-b_i\right).
$$
Indeed $c_x\le b_i$ and $l\ge2$. This is exactly the slack
needed in (1). Summing and adding the nonanchors proves the
cap. Formula (3) counts the common deletion just once.

If $Z_x$ has internal supported edges one can instead reserve
slack for their cover in (1). Explicitly, subtract from its right
side the sum over labels in groups with $|L_i|\ge2$ that are
in $L_i$, of the cover numbers of these supported edges in $Z_x$.
Then the same proof works, using the cover when both types occur.
This variant does not change the empty-trace test.

The two rows can matter even for certifying the local correction.
On a pentagon with a surviving external centre, any one independent
row repeated on all copies misses the ends of some cycle edge.
That pair is intrinsically safe, and selecting every copy leaves
zero missing-copy allowance at this label. The pair and all copies
are compatible but the pair blocks the original label. The split
above handles the same link for every $r_i\ge4$. This distinguishes
the local guarantees without assuming the pair extends to a tight
global selection.

## 2. A price on an actual intrinsic chain

In a [maximum-order first failure](DistanceRecovery.md) take one
independent packet $P$ of $m$ labels at original deficit at least
$q(l-1)$ for selections containing $l\ge2$ packet points.
Delete $P$, then any common further set $R$ to bring the
**intrinsic** rank to at most $C-d$. For example continue with
minimum transversals recomputing witnesses after every step.
Use the actual final drop, which can exceed the number of steps.

Take $a=d-t>0$. For $q\ge2(a-1)+t$, (1) holds. Indeed for
$l\ge2$ one has $|U|+l\le C-q(l-1)$, and singleton or empty
traces use the intrinsic drop. When the link hypotheses above
hold, the concrete net loss is
$$
                |R|-m(a-1)-M(a)+a .
$$
At positive $t$ a value strictly below $M(C)-M(C-t)$ funds the
smaller-cap reduction. At $t=0$ if $P\cup R$ touches a mark,
even equality to zero gives strict mark descent. In particular
every such qualifying cut in a first failure must satisfy
$$
                |R|\ge m(d-1)+M(d)-d+1
$$
at $t=0$. If $q\ge2(a+h-1)+t$ one may simply use the same
shore everywhere for links bipartized by at most $h$ points,
with neither (2) nor the row qualification. The additional
$2h(l-1)\ge hl$ pays to omit all selected exceptional points.

The original [full-copy test](PacketAnchors.md) retains tips of
$P$ on the empty trace. Using the intrinsic drop there without
changing contacts would be unsound.

## 3. A separation over every multiplicity on the same opening

Take large $N$, $k=\lfloor(\log N)^{1/5}\rfloor$, $j=k^2$ and
choose $C\in[N,2N]$, $m=\lceil2AN/\log N\rceil$ as in
[DistributedAnchors §2](DistributedAnchors.md), so
$\Delta_t=M(C)-M(C-t)\le AtN/\log N$ for $1\le t\le j$.
Use $j$ disjoint packets of $m$ independent labels each,
with **no edges between labels**. In each packet give every
label $k$ four-vertex paths. The owner sees the first end,
all other labels in that packet see the last. Alone the paths
give rank $2mk$ per packet. A singleton label can keep that
rank, while $l\ge2$ labels cost exactly $kl$ path points, as
both ends are excluded precisely on their own paths.

Add $j$ disjoint edges and join every label to all their ends.
Also take $h=\lfloor k/4\rfloor$ disjoint pentagons, each
with a central vertex seeing the cycle. Join every label to
every cycle point, avoiding the centres. Attach one private
leaf to each cycle point and each centre. No leaf sees a label.
These modules have rank six each by the bare leaf edges and
the all-leaves choice. All cycle edges retain tips at the
centres. Every link at a label is triangle-free, and no
four-clique occurs.

For the rest use a triangle-free Ramsey extremizer of rank
$C-B$, where $B=2mkj+2j+6h=o(N)$. Join one path point by a
bridge to a core point outside a fixed core maximum. The result
is connected by [gluing](AdjacentClasses.md) and the common
label contacts. The order ratio tends to one from below, since
the noncore costs $O(B)<M(B)$ and $\Delta_B=O(BN/\log N)$
by the same interval choice through $N/2$.

The original rank is $C$. Without labels take both ends of
every added edge. With any label at most one end per edge is
available, and each packet contributes at most one beyond its
path rank. After deleting all $jm$ labels the $j$ edges are bare,
so the intrinsic rank is exactly $C-j$. Direct deletion exceeds
every available $\Delta_t$.

Now recall only the first $k$ packets with $r_i=k$ each, $a=j$.
Their path losses give (1) at $t=0$. The sets $W_x$ consist
exactly of the pentagons. Take one exceptional point per cycle.
These choices satisfy both link requirements. Formula (3) gives
**order gain $M(j)-j$**. All original label marks disappear.
Even a template of $j$ disjoint edges gives gain $j$.

For comparison, restore any nonnegative multiplicities with full
old contacts and add arbitrary auxiliary sites with no exterior
contacts and arbitrary attachments to copies. If even one copy
occurs, all added edges regain tips. An exterior selection of size
$C$ is then available, ruling out auxiliary vertices and positive
target drops since auxiliary vertices have no exterior contacts. In packet $i$ take the largest fibre of size $p_i$,
all simultaneously, one end per added edge and all leaves.
The path choices coexist. Hence $\sum p_i\le j$, bounding total
copies by $jm$. If no copies occur, the
auxiliary graph has independence number at most $j$ by taking
an exterior optimum. A four-clique-free graph of independence
number at most $j$ has order $O(j^3)$, by greedily removing
closed neighbourhoods at most $j$ times, each of size at most
$1+M(j)$. Thus even at a mixed target the loss exceeds
$\Delta_t$ for $1\le t\le j$.

This example isolates the benefit of withdrawing tips. It does
not prove both shore types necessary on these modules, nor claim
that other openings fail. Removing the noncore already costs
strictly less than $\Delta_B$. The universal question is whether
one actual first failure supplies a qualifying affordable cut.

[Checks](split_recall.py) exercise the corrections and recovery.
The bounds are paper proofs.
