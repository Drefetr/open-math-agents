# Returning a packet at greater depth or packing disjoint blockers

The expensive-overlap alternative of [RequestDensity](RequestDensity.md)
can be tested without finding any compatible pairs. Try to buy a
**larger cap drop** using labels whose obligations can be covered
together. Failure leaves disjoint physical obligations at nearly
every label. Their endpoint choices need not be fixed in advance.

On the family in §4 the deeper bill pays. At the very same opening
every triangle-free request template with a common deletion of
$o(C^{4/3}\log C)$ loses at the original depth, even with arbitrary
site count, pooling all tickets in the
aggregate bound (8), and no restriction to a prescribed template.
The example approaches Ramsey order from below.

## 1. The joint bill

Let $H$ be four-clique-free of order $n-k$ with independent labels
$I$ of size $l$. Assume, as in [PacketBlocks](PacketBlocks.md),
$$
 |S|+q|S\cap I|\le C-d\quad(S\text{ safe in }H),                 \tag{1}
$$
where $q\ge0$, $d\ge1$ are integers. Put $p=q+1$. In particular
$d+pl\le C$. Write $M(t)$ for maximum triangle-free order at
independence at most $t$, and $\Delta_t(C)=M(C)-M(C-t)$.

Fix for each label $i$ its list of **blockers** in the exterior
$V=V(H)-I$. These are the singleton bare neighbours and the pairs
forming triangles with $i$, with bareness taken in $H$. For
$B\subseteq I$ write $\tau(B)$ for minimum size of a set hitting
the combined lists. If $s=|B|$, one can attain cap $C-d-ps$ at loss
$$
                 k+s+\tau(B)-q(l-s).                            \tag{2}
$$
Indeed remove $B$ and a common hitting set, then replace each
remaining label by $p$ independent twins. A safe selection projects
to a safe set in $H$ to which **all** of $B$ can be added. Triangles
lift on every choice of copies and original bare edges stay bare.
No forbidden clique uses two labels. Apply (1), counting at most
$q$ extra copies per selected surviving label. The same projection
excludes four-cliques.

For a target $1\le b\le l$, put
$$
             P_b=\Delta_{d+pb}(C)-k+ql-pb.                     \tag{3}
$$
Thus $\tau(B)<P_b$ for any $|B|\ge b$ suffices (restrict to $b$
members). One can replace $\Delta_{d+pb}$ by $n-M(C-d-pb)$ to
test a particular order against smaller-cap comparison. This
method also works if $H$ was reached by paying a common deletion
or changing marks before applying (1).

## 2. Simultaneous physical alternative

Take any common preliminary deletion $Z\subseteq V$. Discard
blockers meeting it. Give labels positive integer quotas $a_i$.
Suppose
$$
                  |Z|+2\sum_{i\in I}a_i\le P_b.                 \tag{4}
$$
Then either (2) pays strictly, or **all but at most $b-1$ labels**
simultaneously own $a_i$ blockers each, pairwise vertex-disjoint
across this entire collection, disjoint from $Z$.

Process labels in any order. For each take disjoint surviving
blockers avoiding every point previously taken. Stop at quota or
on exhaustion and keep every choice. If $b$ labels fail, all their
lists are covered by $Z$ and the points taken, including those
taken for successful labels. This costs strictly less than $P_b$
since at least one quota was missed. Otherwise retain the successful
owners. Singleton choices cost only one in the actual test.

There is a useful stronger option for **adaptive** tests. For a
nonnegative threshold $a$ find disjoint batches $B_j$ of names,
each admitting a cover of its residual lists at cost
$\le a|B_j|$. Stop once their union reaches $b$ or no such batch
remains. If
$$
                         |Z|+al<P_b,                            \tag{5}
$$
reaching $b$ pays, by taking the union of all covers. Otherwise
one obtains $J$ of size above $l-b$ on which **every** nonempty
$T\subseteq J$ has residual cover cost greater than $a|T|$.
One need not compute minimum covers. Any batches and actual
covers work for the positive test. Exhaustion for the negative
conclusion is mathematical and may be expensive to decide.

In particular a site asked to certify $T$ by hitting every surviving
blocker with a safe row in $H$ needs $a|T|<C-d$ on this remainder.
More generally the site may use another deletion $D$ and adapt its
row afterwards. The union of $D$ and the row is a cover, so
$$
                   a|T|< |D|+C-d.                               \tag{6}
$$
For many sites one can take $T$ to be the union of their requests,
use their **one** common $D$ and replace $C-d$ by the size of the
union of their rows. This applies to the sufficient clique tests
in [HeavyContacts](HeavyContacts.md) and [RequestDensity](RequestDensity.md).
It does not assume that every possible decoder must hit each blocker.

## 3. Where an internal price must appear

For example, take $pl=\Omega(C)$, $k=O(C)$, $l\to\infty$ and
$b=\lceil\epsilon l\rceil$ for fixed $0<\epsilon<1$. Then
$P_b=\Omega_\epsilon(C^2/\log C)$ by disjoint union and
[Ramsey growth](RankLoss.md), with dependence also on the packet
scale constant. Thus even after $|Z|\le P_b/2$ one may take
equal integer quotas $a=\lfloor P_b/(4l)\rfloor$ in (4).
At the [PacketOwners](PacketOwners.md) scale
$l=\Theta(C\log\log C/\log C)$ this is $\Omega(C/\log\log C)$
disjoint blockers per successful owner. By (5) and (6) there is
also a remainder on which a single safe row after any further
$O(C)$ deletion can certify only $O(\log\log C)$ names.
The two remainders may be intersected at the cost of adding
their exceptions.

The disjoint assignment gives an obstruction **within** requests,
independent of overlaps **between** requests. Choose one point
from each assigned blocker in any fashion. On any $t$ successful
owners the chosen $at$ distinct points contain at least
$(at-C+d)/3$ disjoint original forbidden cliques. Indeed a maximal
packing leaves a safe set. None is within one owner's points,
since these lie in a single neighbourhood. Thus they use two
or three owners. This holds simultaneously for every subset for
each fixed choice of representatives.

Here is a distributional consequence with no choice of endpoints
needed by the test. For $j=2,3$ let $m_j$ be the mean, on uniform
$j$-subsets of successful owners, of the minimum deletion hitting
all original bare edges and triangles in their combined full
neighbourhoods outside $Z$. For $3\le t$ up to the number of owners,
$$
          \binom t2 m_2+\binom t3 m_3\ \ge\ at-C+d.              \tag{7}
$$
Take a uniform $t$-subset. The union of the local covers clears
all conflicts there, since each uses at most three names and
none uses one. Its neighbourhood contains at least $at$ points
and at most $C-d$ may survive. Take expectations. In fact the
triple term alone suffices if it includes the pair conflicts,
as defined here. The split version can instead charge $m_3$
only for triangles not already contained in two of the three
neighbourhoods. All tests use frozen conflicts of $H$.

With $t=\lceil 2C/a\rceil+2$ at the indicated packet scale, the
full triple mean is $\Omega(C/(\log\log C)^3)$. The same lower
bound holds on every subpopulation of at least $t$ successful
owners. This cannot be credited as a lower bound on the median.
It explains why a test based on small **average** internal price
can stall before pair overlaps matter. In contrast (5) applies
even when choices of a cover on different batches disagree.

## 4. A deeper return beats all small common deletions

Use $q=1$, $p=2$, $d=1$. At a large scale $B$ put
$u=\lfloor B^{1/3}\rfloor$, $g=\lfloor B/(u\log B)\rfloor$,
$l=gu$. Divide $I$ into $g$ classes of $u$ labels. Take two more
labels $x,y$ and a triangle-free extremizer $F$ of order $M(c)$
and independence $c$, with $c=\Theta(B)$ specified below.
Choose a maximum independent set $A_0$ and then disjoint independent
sets $A_1,\ldots,A_g$, each maximum in the remainder after
all earlier sets. Each has size at least $\lfloor c/2\rfloor$.
Indeed $O(gc)=o(M(c))$ points are used, and
$M(\lfloor c/2\rfloor)\le M(c)/2$ by disjoint union.

Join $x$ to $A_0$, each class $i$ completely to $A_i$, and
$y$ to no point of $F$. On the independent labels $I\cup\{x,y\}$
use the [private edges](PacketBlocks.md) again. For each label
add two separate edges $zw$ with $w$ seeing that label and $z$
all other labels. There are no further edges. The graph is
triangle-free and has safe cap exactly
$$
                        C=c+2(l+2)+1.
$$
The singleton $y$ attains the bound with $A_0$ and one vertex
per private edge. With $s\ge2$ selected labels the $2s$ private
edges of those labels lose both endpoints, giving order at most
$C-1-s$. With at most one label the bound is immediate.

Open $x$, deleting $x,y,A_0$, all private $z$ points and both
private $w$ points of $x$. Thus $k=c+2+2(l+2)+2$.
Any surviving independent set can take $x$ in the original graph,
which proves (1). The common cover for the entire packet costs
at most $gc+2l$. Hence (2) costs
$O(C^{5/3}/\log C)$, strictly below
$\Delta_{1+2l}(C)\ge M(1+2l)=\Omega(C^2/\log^3 C)$.

**Why changing only the site template can be expensive.**
Delete $z'$ exterior points, remove $I$, and use any triangle-free
graph of sites requesting subsets of $I$, with
$$
 |U|\le 2\left|\bigcup_{s\in U} T_s\right|
                   \quad(U\text{ independent among sites}).     \tag{8}
$$
Allow arbitrary rows provided they include surviving bare
neighbours of their requests and adjacent rows are disjoint.
This includes both copies of a template considered together.
A class is live if it loses fewer than $c/5$ points of $A_i$. All sites requesting
even one member of that class form an independent set. To bound
their number by (8) one must account for requests to **other**
classes as well.

For $1\le i<j$ there is a matching of $A_j$ into $A_i$.
Every subset of $A_j$ could replace its neighbours in $A_i$
in the graph where $A_i$ was maximum, proving Hall. For two live
classes at least one matching edge survives. Require, as in the
site rule, that rows give no surviving original bare edge a tip.
Thus **one site can request at most one live class**. If $h$
classes are not live, all sites using a given live class together
request at most $(1+h)u$ names. The others use only $hu$ names,
so by (8) and triangle-freeness the total number of sites is at most
$$
                   2l(1+h)+M(2hu),\qquad h\le 5z'/c.             \tag{9}
$$
For $z'=o(C^{4/3}\log C)$ the first term is $o(C+z')$.
For $h>0$, the second is $O(h^2 C^{2/3}/\log C)=o(z')$ by
$h=o(C^{1/3}\log C)$ and $z'\ge hc/5$. Hence loss
$k+l+z'$ minus site count exceeds $\Delta_1(C)$ if that jump
is $o(C)$. This includes retaining labels via singleton sites
and dropping unused labels. It does not exclude decoders that
allow old bare edges to gain tips or certify requests indirectly.

**The scale in (9) is sharp for this rule.** Take
$h=\lceil K C^{1/3}\log C\rceil$ classes for a sufficiently large
fixed $K$. This is below $g$ for large $C$. Delete all their
$A_i$ and their $2hu$ private remaining neighbours. For these
$hu$ names use a disjoint triangle-free extremizer at $2hu$,
every site requesting all those names with empty row. No bare
contact obligation remains. Keep each other label as a singleton
site with its original remaining row and no site edges incident
to it. Condition (8) holds, since the two parts use disjoint names.
Equivalently apply (2) on the $hu$ labels, copying the others,
then spend $2hu$ of the drop on the extremizer. Either version
attains cap at most $C-1$. The extremizer supplies at least
$\Omega(K^2 C^{4/3}\log C)$ sites with an absolute implied constant
for sufficiently large $C$ depending on $K$, whereas the deletion
and opening cost is $O(K C^{4/3}\log C)$. This gives negative loss.
Thus the least common exterior deletion sufficient for the site
test at depth one has order $\Theta(C^{4/3}\log C)$. For the lower
bound, any subsequence with ratio tending to zero would contradict
(9). The deeper construction also allows stopping at this smaller
batch instead of taking the whole packet.

Finally let $f=2(l+2)+1$. Choose $C$ in $[B,2B]$ with
$\Delta_1(C)=O(B/\log B)$ and $\Delta_f(C)=O(fB/\log B)$,
then set $c=C-f$. Both bounds hold together by telescoping the
differences over the interval and taking four times each mean.
Thus $M(c)/M(C)\to1$. The original order is strictly below
$M(C)$ by the successful full return, since here the remainder
is itself triangle-free. The example compares depths at a single
opening. Its $pl=o(C)$ differs from the packet scale in §3.

[Checks](deep_packet.py) exercise simultaneous ownership, covers,
the mixed-class charge and the conditional cap. The outstanding
case is a packet with dispersed disjoint blockers and no cheap
large batch cover. No general existence of a paying packet follows.
