# An order tie rules out two adaptive tests

The two independent tests in [AdaptiveShores](AdaptiveShores.md)
can already be too much for a **single** record. We use an order
tie before asking for a Ramsey gain. A marked record loses marks.
For a bare record we can arrange the sizes of the original twin
classes so that the tie creates twins.

At the least failing cap, for all sufficiently large $C$, one
extremizer has $\Omega(C^2/\log C)$ records with disjoint exterior
evidence and distinct pivot pairs for which **no two disjoint
independent tests exist**, even allowing the shore to depend on the
exterior. There is a subfamily of $\Omega(C/\log C)$ with the
separation of NominatedConflicts. The tests in this assertion are
against the exterior of each individual record, with no preliminary
deletion. Section 4 specifies when it also works against a common
exterior.

## 1. A four-site replacement

Work at order $L(C)$, the largest possible order of a four-clique-free
graph of safe cap $C$. Safety excludes triangles and edges without a
tip. First minimize the number of marked edges (those in triangles),
then maximize
$$
             \Phi=\sum_D \binom{|D|}{2}
$$
over classes $D$ of identical open neighbourhoods. This is the second
choice in [TwinSplits](TwinSplits.md). No minimum bare-edge assumption
is used.

Open any four points $P$ split into two originally safe pairs $A,B$.
A test is an independent set $T$ outside $P$ such that every originally
safe exterior selection missing $T$ can take back $A$ or $B$ in the
original graph. Empty tests are allowed, even twice. Suppose two
disjoint tests $T_0,T_1$ exist. Install a complete bipartite graph
with two vertices per side instead of $P$. Join each vertex on side
$i$ to exactly $T_i$ in the exterior.

All new edges are bare by independence and disjointness. No old
bare edge is supported. A safe selection using new points takes at
most two, all on one side, so its exterior misses that test and can
take back a pair. Thus order and cap are preserved in the required
direction. If **any** opened point is incident to a mark, the
strict mark decrease is impossible. This part even works with a
test guaranteeing some two opened points, with no prescribed shores.

## 2. Absorbing whole classes

Now suppose the four points come from distinct twin classes.
Let $A^*,B^*$ be the unions of the two classes represented in
each shore. Suppose
$$
                      |A^*|=|B^*|=d .
$$
Two tests are impossible also in this case.

Indeed open all four classes. Choose one representative of every
other class and replace each test by the union of those remaining
classes whose representative it contains. These new tests are
independent and disjoint. To check their guarantee, project a safe
exterior selection missing a new test onto the chosen representatives.
This is an originally safe selection missing the corresponding old
test, even if that old test used additional copies of opened points.
Return the promised pair and lift it to its two entire classes,
restoring all selected exterior copies. This works because twin
classes are independent, edges between classes are complete or
absent, and all triangles and bare edges project and lift exactly
with the original witnesses fixed.

Install $K_{d,d}$ with the expanded tests as exterior neighbourhoods.
As above the cap cannot rise and marks cannot increase. Outside
classes stay intact since the new contacts respect classes. Each
new side is a twin set. If the old shore class sizes were $a,b$
and $c,e$, then the increase in $\Phi$ is at least
$$
       2\binom d2-\binom a2-\binom b2-\binom c2-\binom e2
                           = ab+ce>0 .
$$
This contradicts the last extremal choice if marks tied. The
balance is used because a miss may return either shore.

## 3. Enforcing balance at Ramsey order

Write $M(j)$ for triangle-free Ramsey order at independence at most
$j$, with $M(0)=0$. Assume $C$ is the least failing cap, so
$n=L(C)>M(C)$ and smaller-cap comparison holds. We use only
[Ramsey growth](RankLoss.md), $M(j)=\Theta(j^2/\log(j+2))$,
for the asymptotic input.

**Tail of the class sizes.** For $j\ge2$ let $h_j$ count classes
of size at least $j$. Take one vertex per such class. An intrinsically
safe selection there stays originally safe, hence lifts to at least
$j$ times its size. Thus
$$
                 h_j\le M(\lfloor C/j\rfloor).
$$
For any fixed $K\ge2$ the number of points in classes larger than
$K$ is
$$
 Kh_{K+1}+\sum_{j>K}h_j
       =O(C^2/(K\log C)+C^{3/2})
$$
for sufficiently large $C$. Split at $\sqrt C$ and use the quadratic
bound on the upper tail. No class exceeds $C$.

Discard classes above a sufficiently large **constant** threshold
so at least $M(C)/2$ points remain. They contain a safe set of size
$\Omega(C)$ by comparison at a sufficiently small constant fraction
of $C$. Keeping one class size and one representative per class
leaves an originally safe pivot pool $I$ of size $t\ge\eta C$
for fixed $\eta>0$, with common class size $a$.

Now choose a second fixed threshold $K$ large enough that the
classes above it, together with all other copies of pivots, form
a preliminary exterior exclusion $Y_0$ of size at most
$M(\lfloor t/4\rfloor)/4$. The pivot copies cost only $O(C)$.
Use [NominatedConflicts §§1–4](NominatedConflicts.md) on $I$,
with **one change**. Only pack original exterior forbidden cliques
whose points all have the same original twin class size. This
refers to equal sizes, not identical classes. Keep the assigned
evidence even when its other points have different sizes.

Here are the details ensuring this restriction is affordable.
Retire each pivot after $\lceil C/\log C\rceil$ uses, counting all
assigned owners and all participating pivot tips. Each step removes
at most nine exterior points and uses at most six pivots. Use one
previously unused projected pivot pair per step. If $t/4$ pivots
retire, the required number of records already follows.
Otherwise, at termination with $m$ records, trim degrees greater
than $4m/t$ in the used-pair graph. At least $s=\lfloor t/4\rfloor$
available pivots remain. Choose $s$ of them and colour them greedily
with at most $1+4m/t$ colours.

For clarity, the terminal payment rows charge original bare contacts,
assign each two-available-pivot triangle to one of its pivots, and
nominate either exterior endpoint of each one-pivot triangle whose
opposite edge still has an exterior tip. This last entry reserves
both ends and that tip when packed. A row is safe inside its pivot
neighbourhood. Within a pivot colour the union of the rows restricted
to **one class size** is originally safe. Otherwise assign each
point of a forbidden clique to one such owner. At least two owners
occur and any projection to two different owners gives an unused
pair, contrary to termination. Thus the entire payment union costs
at most $KC(1+4m/t)$.

Deleting that union along with all $I$, $Y_0$ and the reservations
lets every intrinsic survivor take back the $s$ pivots. A selected
opposite edge must still have a tip, so all potential blockers
were charged. Consequently
$$
 M(s)\le n-M(C-s)\le t+|Y_0|+9m+KC(1+4m/t),
$$
where disjoint union gives the first inequality. This proves
$m=\Omega(C^2/\log C)$ since $K,\eta$ are fixed.

Each projected pair $u,v$ gives a path $u,x,y,v$ with $x,y$
different clique points assigned to $u,v$. The four classes are
distinct since the middle points are adjacent and other copies
of pivots were excluded. Their sizes in path order are $a,b,b,a$.
The shores $\{u,y\},\{x,v\}$ are safe, since either diagonal
if present has a tip. Both expanded shores have size $a+b$.
Section 2 therefore applies to every record in this packing.

The separation argument of NominatedConflicts still applies.
The total number of record pairs sharing a pivot, having adjacent
exterior supports or having a pivot see another support is $O(mC)$
by the load bound, disjoint supports and maximum degree $C$.
Greedy independent selection by random priorities gives
$\Omega(C/\log C)$ records avoiding all three interactions.
Only pivot-pivot edges can remain between paths.

## 4. What an unmarked obstruction looks like

Suppose all four points are unmarked. In the exterior let $X,Y$
be the neighbours of $A,B$ respectively. A safe selection blocks
both shores exactly when it meets both sets. If $X\cap Y$ is
nonempty, a singleton already defeats disjoint tests. Otherwise
form the bipartite graph of originally safe pairs across $X,Y$,
including nonedges and marked edges. Write $X',Y'$ for its
nonisolated points.

Two disjoint independent tests exist **exactly when** $X',Y'$
are both independent in the original graph. Indeed each safe
cross pair must put one point in each test. Two active points
on opposite sides cannot be in the same test. A safe pair must
be split, and an unsafe pair is adjacent. Thus when there is any
safe pair the active shores are forced up to interchange. Conversely
$X',Y'$ themselves work, including when empty. This also rules out
two disjoint arbitrary safe rows using the pass rule of
[AdaptiveShores](AdaptiveShores.md) when the test fails. On a
two-point safe blocker each disjoint row must catch exactly one
point, necessarily as a row isolate. Those isolates form independent
tests.

It follows that every entirely unmarked record above has either
a common blocker or two adjacent blockers on the same side, each
with a safe opposite partner. At most four exterior points suffice
to certify failure. In particular there is a five-cycle. A common
blocker must see $u,v$ since the other cross pairs are path edges
and unmarked. Adjacent blockers on one side must see different
shore vertices since neither shore vertex lies in a triangle.
Use the two-edge subpath between these vertices to close the cycle.

**A consequence without balance.** In this extremizer every
two-edge path with unmarked ends from different twin classes lies
on a five-cycle. The ends are nonadjacent. If their combined open
neighbourhood is independent, replace both entire end classes by
one independent class of their total size seeing this union.
No marks are created, exterior twins remain intact, and whenever
any replacement is selected the whole old pair of classes can
return. This increases $\Phi$ by at least the product of the class
sizes, impossible. Hence there is an edge across the two
neighbourhoods, incident to no common neighbour since each
neighbourhood is independent. It gives a three-edge path avoiding
the prescribed middle point, as required. The same proof forces
a three-edge path between any two nonadjacent unmarked nontwins.

For mutually anticomplete records, tests on the common exterior
would be tests on each individual exterior by ignoring the other
records, so the obstruction persists there. The unmarked records
in the separated family are mutually anticomplete since any
remaining pivot-pivot edge would have to be marked by safety of
$I$. For interacting marked records we only claim the individual
test obstruction. Disjointness of packed evidence does not imply
disjointness of the four-point certificates.

This rules out seeking a universal zero-deletion pair of independent
tests on the balanced records. A positive common deletion, a row
using internal edges in the marked case, or a decoder pooling the
returns could still succeed. No universal order gain is proved.

[Checks](balanced_records.py) test the local characterizations,
class lifting and the replacement on actual graphs.
