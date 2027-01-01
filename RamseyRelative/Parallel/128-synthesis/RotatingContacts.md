# Rotating contacts at full ticket count

A contact omitted in one copy can be enforced in another.
The point is to assign **different** lost copies to the
corrections needed on a single exterior trace. We give scheduling
conditions for pair and triple conflicts. No bank of representative
traces or lower bound on their separation is needed.

At a fixed opening, rotation can pay at the exact Ramsey difference
when **every fixed row per label** fails, allowing arbitrary subrows,
a common physical deletion and even different request templates
in the different copies. The comparison is within the repeated
template rule in §4. It does not exclude arbitrary site-dependent
rows or other openings.

## 1. Returning the labels

Use [MaskSlack §1](MaskSlack.md) with $H$ four-clique-free of order
$n-k$, exterior $V$, independent labels $I$ of order $L$, and
$$
      |U-I|+b(U\cap I)\le c=C-d\qquad(U\text{ safe in }H),
      \qquad d\ge1 .
$$
Here safety excludes triangles and edges having no tip. Tickets
$b_i$ are positive integers and $b$ denotes their sum on a set.
Partition $I$ into blocks indexed by $1,\ldots,t$, each carrying
at least $p$ tickets. Pay for an optional physical deletion
$D\subseteq V$. Freeze all old witnesses in $H$.

In each of $p$ rounds install a triangle-free graph of sites.
There are no edges between rounds. Each site requests some blocks.
Each independent set in a round must request at least its size
in distinct blocks. Attach sites to safe exterior rows outside
$D$, disjoint on adjacent sites. Keep the surviving exterior
graph and remove $I$. The rows need not be the same at sites
making the same request.

For a block $i$ list singleton bare neighbours of its labels and
pairs completing triangles at those labels, outside $D$. A blocker
is live on $S$ if contained in $S$. At a site a blocker is detected
if it contains an isolate of the row graph or contains a row edge.
The former gives a bare contact because adjacent rows are disjoint.
The latter gives a triangle. Neither permits that site together
with the live blocker.

Divide each block's list into permanent blockers and at most $p$
bundles with the following property.

* For **every** safe exterior trace $S$ the live members of one
  bundle can be hit with at most one point of $S$.
* Assign the bundles of each block to distinct rounds. Every
  site requesting that block detects its permanent blockers and
  the entire bundle assigned to that round, if any.

A common centre suffices for a bundle, including a star of triangle
pairs. One can also use disjoint blockers whose simultaneous
presence would violate safety. No disjointness of points is needed
across bundles or blocks.

**Theorem.** If the total site count is $m$, this produces a
four-clique-free graph of cap at most $C-d$ at loss
$$
                         k+L+|D|-m.                              \tag{1}
$$

Indeed each site edge is bare and the row conditions prevent
four-cliques and new tips on old bare edges. Take one safe output
selection with exterior $S$ and sites $J$. For each requested
block $i$ let $m_i$ count rounds in which a selected site requests
it. No permanent blocker there is live. At most $p-m_i$ bundles
can have live members, since **each such bundle rules out its
assigned round for this block**. Delete a union of at most
$\sum_{i:m_i>0}(p-m_i)$ points of $S$ and return all labels
of all requested blocks simultaneously. Independence of the
labels rules out any further conflict. The ticket bound gives
$|S|+\sum_i m_i\le c$, while the round rule gives
$|J|\le\sum_i m_i$.

One can use just the Hall condition on each trace. Give each
bundle all rounds in which every requesting site detects it.
It suffices that the bundles having live members admit distinct
representatives within each requested block on that trace.
A global assignment is a way of dispensing with this search.

Write $M(a)$ for the triangle-free Ramsey order at independence
at most $a$. Reserving $t$ independent names in an extremizer
and using the remaining vertices as sites requesting their
neighbouring names gives the round rule by adding unseen names,
as in [PacketBlocks](PacketBlocks.md). Adjacent requests are
disjoint. With legal rotations for this template the test becomes
$$
        \boxed{k+L+|D|-p(M(t)-t)<M(C)-M(C-d).}                  \tag{2}
$$
This uses all $p$ repetitions. At $n>M(C)$ it contradicts
smaller-cap comparison at a least failure.

## 2. Finding a schedule

For each site specify a fixed part of the row and the additions
for each of its requested bundles. Use the same template each
round. Make a conflict list on bundles of **different** blocks,
such that avoiding listed simultaneous activations suffices for
all row and detection requirements. Activations of two bundles
from one block in one round are already excluded.

For example, use independent rows with designated contacts hitting
the required blockers. A coincidence across adjacent sites or an
edge in a row uses at most two additions. For general safe rows
a forbidden triangle can use three. When relying on a designated
row isolate also forbid making it nonisolated. The fixed parts
and single additions must already work, including permanent
detections. Record all possible sources when a point has several.

**Shared resources.** If each bundle uses one resource, with
conflicts only between users of the same resource, at most $p$
users per resource suffice. Form the bipartite multigraph of
blocks against resources, one edge per bundle. Its maximum degree
is at most $p$. Pad both sides to equal order, fill deficits with
parallel edges to regularity and repeatedly remove perfect
matchings. Hall holds by counting incident edges. Use one round per
matching in this decomposition.

**General conflicts.** Suppose a bundle belongs to at most
$D_2$ forbidden pairs and $D_3$ forbidden triples. A sufficient
condition is
$$
                  D_2/p+D_3/p^2\le 1/24 .                       \tag{3}
$$
In particular the number of triple conflicts incident to one
bundle may be quadratic in the number of rounds.

Pad the block lists with dummies to length $p$, and use independent
uniform permutations onto rounds. A bad event puts a particular
listed $j$-set in a particular round, of probability $p^{-j}$.
Join events sharing a bundle or specifying the same round in
the same block. Given avoidance of any collection of nonneighbours,
the conditional probability of an event is at most its original
probability whenever defined. Indeed force its prescriptions by
swapping each involved bundle with the current occupant of the
specified round in its block. This gives the uniform law conditional
on the event. Every already true nonneighbour remains true since
it uses neither that bundle nor the displaced round in that block.
Thus the probability of avoiding the nonneighbours cannot increase
upon forcing, proving the assertion by Bayes.

Give an event weight $x=2p^{-j}$. If there are conflicts, (3)
ensures these weights are below one. For each prescription
the total weight sharing its bundle is at most
$2(D_2/p+D_3/p^2)$, and the same bound holds for sharing its
block and round by summing over the $p$ possible bundles.
Thus the sum over neighbours is at most $1/2$. The product of
$1-x$ over them is at least $1/2$. For completeness, induct on
the number of other events avoided to bound conditional event
probability by $x$. Condition on avoided nonneighbours first,
then divide the bound $p^{-j}$ by the probability of avoiding
the remaining neighbours. The chain rule and induction bound
this denominator below by the product just given. Positivity
of each conditioning event follows by the same chain rule from
the shorter bounds. Thus all events can be avoided together.

## 3. Direct deletion screens

There are important limitations in a genuine least failure.

First, the **common** mask of [MaskSlack §2](MaskSlack.md) has
a stronger alternative at linear total ticket count. The union
$R$ of all its block rows is safe, by their disjointness and
anticompleteness, hence $|R|\le c$. Delete $I,D,R$ but keep
the mask vertices outside this deletion. Every intrinsic selection
left can take all labels after losing at most $r$ of its points,
by the frozen mask bound. Consequently
$$
                 k+L+|D|+c\ \ge\ n-M(c-b(I)+r) .                \tag{4}
$$
Otherwise this very deletion pays. For $b(I)=\Omega(C)$,
$t\ge2$, $r<w\le b(I)/t$ and $k+|D|=O(C)$, (4) is impossible
for large $C$, by disjoint union and [Ramsey growth](RankLoss.md).
Thus the common mask cannot even occur there.

Second, when the rotating blocks are single labels, every bundle
has a **global** one-point cover if nonempty. Test its entire
neighbourhood outside $D$, which is safe in $H$. All its blockers
are then live. Deleting at most $pL$ centres removes the flexible
obligations. If the fixed parts alone give legal rows and detect
the permanent blockers, one can then use those fixed parts in
every round. At unbounded multiplier and $k+|D|=O(pL)$ this
already pays. Rotation matters for the exact margin, or when
trace-dependent covers have no such common substitute.

The distinction for mixed blocks is real. Take a complete
bipartite graph with shores $u_1,\ldots,u_h$ and $v_1,\ldots,v_h$,
adding a different label adjacent just to $u_i,v_i$ for every $i$.
The matching pairs are marked. The off-diagonal edges are bare.
The matching forms a single valid bundle for a block of all
labels, since no safe trace contains two pairs. Its global cover
cost is $h$. An independent row of all $u_i$ detects the bundle.
This is a local control only.

**A range where even mixed schedules are superseded.** For each
block suppose just one safe row can detect its permanent blockers.
This is necessary if it is ever requested. No compatibility
between these $t$ rows is required. For each bundle test the safe
trace $N_H(x)-D$ separately for each label $x$ of its block.
One point covers all members belonging to that label because
they are simultaneously live there. Thus $pL$ points suffice
globally even for mixed blocks. Delete these points, the $t$
rows, $D$ and the labels. Every permanent blocker met the
corresponding row. Every intrinsic survivor selection now admits
all labels, so a least failure requires
$$
           k+L+|D|+tc+pL\ \ge\ n-M(c-b(I)).                     \tag{5}
$$
In fact the same bound works without bundles if for each label
the blockers missed by the chosen row have transversal number
at most $p$ on that one neighbourhood trace.

When $b(I)=\Omega(C)$ and $k+|D|=O(C)$, the right side is at
least $M(b(I))=\Omega(C^2/\log C)$. Since $pt\le C$, (5)
rules out the whole range
$$
                    L\log C/C=o(t),\qquad t=o(C/\log C).
$$
At the [PacketOwners](PacketOwners.md) scale the lower condition
is just $\log\log C=o(t)$. In that range one need not solve
the permutation problem at all.

There is also a simultaneous obstruction on the proposed rows.
At the PacketOwners scale with equal tickets and any fixed
$0<\epsilon<1$, delete those rows first. At all but $\epsilon L$
labels one can then assign $a=\lfloor\gamma C^2/(L\log C)\rfloor$
missed blockers per label, disjoint over the entire assignment,
with $\gamma>0$ sufficiently small depending on $\epsilon$ and
the ticket scale. Indeed use the greedy test of
[DeepPacket §2](DeepPacket.md). After the row deletion process
each label to quota or exhaustion, avoiding all points already
used. If $\epsilon L$ labels fail, all their blockers are hit by
$D$, the rows and the at most $2aL$ points taken. Deleting those
points with all labels permits returning just the failed labels
for a linear drop, contradicting comparison since
$tc=o(C^2/\log C)$ and $\gamma$ is small.
Here $a=\Omega(C/\log\log C)$ and $a>p$ in the displayed
range. The lists are simultaneous but their union need not be
safe. A future test
restricted to near-maxima need not obey the neighbourhood test.

## 4. Separation from fixed rows at one opening

Let $L$ tend to infinity, $p=L-1$, $m_0=M(L)$ and
$g=\lfloor m_0/16\rfloor$. Give each ordered pair $i\ne j$
one private path
$$
             x_{ij} - u_{ij} - v_{ij} - y_{ij}.
$$
Join label $i$ to both terminals. Add $x_{ij}x_{ji}$ once per
unordered pair. This is triangle-free. Each path contributes
at most two, or at most one when its owner is selected. The
exterior attains $c_0=2pL$ using $u,y$ throughout, and tickets
$p$ hold with equality on every prescribed set of labels by
taking just $u$ on paths of selected owners.

As in [MaskSlack §4](MaskSlack.md), add a disjoint $K_{k-1,k}$
with a seed on the larger shore and a disjoint triangle-free
extremizer of cap $C-c_0-k$. Use
$$
                  k=\Delta_1(C)+p(m_0-L)-L-g .
$$
Take $C$ sufficiently large with $C\ge c_0+k$. The original
cap is $C$. Removing the seed and its neighbours costs $k$ and
leaves cap $c=C-1$, with the stated tight tickets.

Use singleton blocks. Every $y_{ij}$ is permanent, every
$x_{ij}$ is its own bundle, and the resource is $\{i,j\}$.
There are two users per resource. Assign by §2 and include just
the permanent points and assigned terminals of the requested
names at each site. The rows are independent and adjacent
rows disjoint. Equation (2) pays at loss $\Delta_1(C)-g$.
No physical exterior deletion is made.

### The competing class

Allow any common physical deletion $D$, and **one arbitrary
subrow** $R_i\subseteq N_H(i)-D$ per label fixed throughout.
Use up to $p$ rounds, padding by empty rounds, with any
triangle-free site graphs satisfying the round rule, disjoint
requests at adjacent sites, and independent union rows
$\bigcup_{i\text{ requested}} R_i$. There are no inter-round
edges. We only require the actual cap bound, with no restriction
on the proof used to certify it.

Each round has order $m_a\le m_0-L$. Indeed adjoin the $L$
independent names seeing their requesting sites. The augmented
graph is triangle-free and has independence at most $L$ by the
round rule. To pay strictly would require
$$
                      |D|+\sum_a(m_0-L-m_a)<g .                 \tag{6}
$$
Write $s_a$ for site independence. Since $m_a\le M(s_a)$,
disjoint union gives $M(L-s_a)\le m_0-m_a$. Using Ramsey
growth uniformly down to one and Cauchy-Schwarz,
$$
 \sum_a(L-s_a)
    =O\left(\sqrt{p\log(L+2)(pL+g)}\right)=o(m_0).               \tag{7}
$$

In just the first round join two names if some site requests
both. If there are $e$ such pairs, all sites requesting a given
name form an independent set and request at most its degree
plus one names. Counting incidences yields $m_1\le L+2e$.
Hence $e\ge(m_0-2L-g)/2$. For each such pair at least one of
$x_{ij},x_{ji}$ is absent from its owner's fixed row by row
independence. Choose one absent terminal per pair.

On paths with a chosen terminal take $\{x,v\}$, and on the other
paths take $u$ alone. This is independent, avoids every fixed row
and has order $pL+e$ before $D$. Take maximum padding and
remaining seed-component points too, then subtract $D$.
One may simultaneously use maximum independent site sets in
**all** rounds. The resulting excess over $c$ is at least
$$
                   e-|D|-\sum_a(L-s_a)>0
$$
by (6) and (7). This contradicts the cap bound. In particular
allowing different templates without changing the contacts for
each name does not suffice.

For each $L$ one can choose $C$ so the input order ratio tends
to one. Use the telescoping argument at the end of MaskSlack
with $c_0+p m_0\le N/\log N$, taking $C\in[N,2N]$ with
$\Delta_1(C)=O(N/\log N)$ and $\Delta_f(C)=O(N^2/\log^2 N)$
for a fixed sufficiently large multiple $f$ of $N/\log N$
rounded up. Then $c_0+k\le f$ and the padding alone suffices
for the ratio. The input is strictly below Ramsey order because
the paying output is triangle-free of cap $C-1$.

This is a separation of repeated installations. Deeper deletion
of the private paths is available and there is no claim of
first-failure status. The outstanding problem is to force a
schedule or another funded reduction on the actual instance.
[Checks](rotating_contacts.py) exercise the trace decoding,
resources, permutation coupling and fixed-row witness.
