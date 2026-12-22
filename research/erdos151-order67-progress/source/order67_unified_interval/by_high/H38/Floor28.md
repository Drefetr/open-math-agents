# An individual order-28 witness has at least 124 edges

Under the H=38 reduced host hypotheses let Q be an edge-minimal
noncolourable marked subgraph with 28 nonisolated vertices. Keep
inherited markings. All links, degrees and triangles below are in Q
unless specified. Suppose M=e(Q) ≤ 123, so Σw ≤ 22 for w=d−8.
Write T for the triangle count.

Use the Round 13 (`critical_transfer/round13/README.md` at Round 17) critical
inputs. Degrees are at least eight and every link is triangle-free with
at least two uncut edges under any cut. Each edge has at least two
common neighbours and at each endpoint of degree d at most d−4 by
[the codegree bound](../../critical_transfer/round4/Path20.md).
Call degree eight light, higher degrees heavy. At a centre x put
L=N(x), d=|L|, s=Σ over L of w and t=e(L). Summing codegrees at the
neighbours gives 2t ≤ 4d+s. For R outside the closed star we have

    e(R) = M − 8d − s + t ≤ M − 6d − s/2.

## Forced loss

For v in L put X=N(v) outside L and x. Assume |X| ≤ 9. Prescribing
blue inside X fails in Q−v by the Round 13 closed-star argument.
A successful colouring would let us restore v with blue spokes to common
neighbours of v and x, which are independent, and red spokes to x and X,
since x misses X. Choose an induced failure minimal outside X. Its
unprescribed surviving vertices have degree at least eight and satisfy
the link cut condition by restoration. All positions in L are unprescribed.
When the surviving x has eight neighbours and a neighbour is forced to
degree eight, that position has link degree ≤3 and at most one neighbour
among the forced eights in the link by the
[two-star and diamond restorations](../../critical_transfer/round3/Path19.md)
used in Round 17 (`critical_transfer/round17/README.md` at Round 17).
These tests involve only unprescribed vertices. In particular a surviving
eight-link cannot have seven or eight such lights. Removing the possible
exception would leave a matching, so triangle-freeness forbids any odd cycle.

Whenever x cannot survive, start Z with v and repeatedly include i in L
having at least w(i) neighbours already in Z. Such i also loses x. The
remaining induced graph contains the failure, retains X, and is freely
colourable by criticality. By Round 11 (`critical_transfer/round11/Proof.md` at Round 17)
it has at least 65 edges since X is triangle-free with at most nine
positions. Thus

    d + Σ over i in Z of (7+w(i)) − e(Z) ≤ 58.

For d ≥ 10 this forbids Z=L by the bound on e(R).

## Large centres

In the host a 13-link is safe. The 39 vertices exterior to Q must meet
it, with any single contact bare. Two such private vertices at one
anchor are nonadjacent and extend the other twelve safely. Thus at least
2·39−13=65 contacts are required, so 65 ≤ 5·13−s forces all positions
light. This is the [ordinary exterior bound](../../critical_transfer/round5/Exterior.md)
at thirteen.

In fact no d ≥ 10 can have all positions light. Start at v in a largest
connected component of the link. Since the link is nonbipartite, this
component has size at least five. The whole component disappears by loss
of v. Either fewer than eight neighbours remain, or d=13 and eight
forced lights remain. Thus x disappears, forcing Z=L. Here v was light
so |X| ≤ 5. This contradiction excludes thirteen, hence |X| ≤ 9 for
every subsequent choice.

At d=10,11,12 a single heavy v also fails. Start there. Its two or more
neighbours are light and pairwise nonadjacent. Each needs another
neighbour so at least three light positions disappear by propagation.
If x survives it has at most eight neighbours, all forced lights. Hence x
disappears, again forcing Z=L.

At d=10,11 with precisely two heavies, start at either one. It has a
light neighbour and forces the loss of at least two lights. Otherwise
this single light and the start would each require the other heavy
as a neighbour, making a triangle. The centre has at most eight positions
left with at most one heavy, so it disappears. In the closure the other
heavy must survive since Z=L is impossible. It loses x and at least two
link neighbours, hence has degree at least eleven. Both heavies therefore
have degree at least eleven.

## Small centres

At d=8 every v forces x out. The case Z=L for every v cannot occur.
The eight-seed check gives t−s ≤ 7 even charging heavy positions only
one and positions forced large a second unit. Hence e(R) ≤ 66 on
19 vertices. Apply the Round 14 common-remainder argument (`critical_transfer/round14/README.md` at Round 17)
with eight starts. Here are details for the changed order.

Every vertex in R has positive degree there, since otherwise we could
restore it by copying the spokes of x. A vertex of R-degree two through
seven missing some start could be removed for that prescription by
unprescribed restoration, leaving fewer than 65 edges. A vertex seeing
all starts has R-degree at most four. At degree at most three it can
be removed even when prescribed, since its triangle-free link admits
a bipartition with all prescribed neighbours on the same side. At four,
failure of this test requires the link to be a four-vertex path with
both ends prescribed. This follows by considering odd distance between
independent prescribed positions. Two adjacent starts cannot both see
the vertex and a fixed endpoint by K₄-freeness. Thus removal works for
some start. After a prescribed removal use the smaller prescription,
still of size at most nine. Consequently all R-degrees are one or at
least eight. At least two are one by the degree sum. These two cannot
be adjacent since they share at least six positions of L and their
Q-degrees are at most nine, violating the codegree bound. Removing
both for the same prescription loses two edges, also impossible.

At d=9 we require loss of x only when its remaining eight positions
fail the cut condition, another position has lost too many neighbours
already, or a forced light violates the two local tests above.
No common-remainder restriction is used at nine.

## Integer certificate

[Floor28.py](Floor28.py) uses the hashed [8/9 seeds](../../critical_transfer/round3/Seeds.py)
as in Round 13 before any order-specific screening. Choose exact
neighbour degrees 9–12 at each heavy position, at least ten where forced.
For d ≥ 10 use all degree multisets obeying the large-centre conditions.

Start each score at A−B(d−8)−3Cd with A=818448, B=1000000, C=10813.
On unequal degrees add the signed pair price in the program at the smaller
endpoint and subtract it at the larger. At an 8–9 edge use the codegree
and number of common light neighbours as the shared key. Missing prices
are zero. For each incidence at degree eight or nine add C times its
codegree, twice that if the opposite degree is at least ten. At larger
roots add only for neighbours also of degree at least ten, using
C·(min(d,j)−4) for a neighbour of degree j. This pays both orientations
of each small-to-large edge at its small end and upper bounds each
large-to-large contribution at each end. Thus the total score is at least

    28A − 22B + 6C(T−M) ≥ 916544,

using [triangle rank](../../critical_transfer/round5/Rank26.md).
But every possible score is strictly negative. At degrees 10, 11 and 12
the maxima on 989, 1353 and 1815 multisets are −103, −109 and −120.
At eight and nine the verifier skips negative branches by summing the
largest remaining individual contributions. Of 1,909,609 and 74,166,557
assignments, respectively 34,894 and 228,707 require the closure test,
which rejects them all. A separate exhaustive C++ scoring pass without
prefix pruning gave the same counts. The executable certificate uses
only Python integer arithmetic.

Run `python3 -B Floor28.py` here or pass the regenerated seeds file as
the sole argument. This is a computer-assisted result outside Lean.
