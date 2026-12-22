# Individual witness floors at orders 28 and 29

Assume the reduced H=36 host in [the projection](README.md). Let Q be
one edge-minimal noncolourable marked subgraph, with isolated vertices
discarded. If its order is 28, then **M = e(Q) ≥ 125**. At order 29 the corresponding bound is **M ≥ 128**. The proof uses
the exterior of Q itself and also applies when Q omits other active
vertices. This is a computer-assisted result outside Lean.

## The exterior and strict triangle rank

Suppose M ≤ 124. In Q use degrees d, weights w = d−8, and triangle
count T. The minimum degree is eight by [restoration](../../critical_transfer/Sender.md).
An edge has at least two common neighbours by trying both colours on
restoration. Each link is triangle-free and strong, meaning it has at
least eight positions and every bipartition leaves at least two edges
uncut. A weaker cut would permit restoration with opposite colours on
the parts, oriented to avoid a monochromatic triangle on the possible
single uncut edge. The [link bound](../../critical_transfer/round4/Path20.md)
gives codegree at most d−4.

All 28 vertices are lows, so the 39 exterior vertices contain just
three lows. Their inherited marked graph admits a good colouring by
the minimum degree of a critical subgraph. Apply the
[exterior bounds](../../critical_transfer/round5/Exterior.md)
with q = 39−z. A link H at x is safe in the host. Its outward contacts
with multiplicity are at most 5d−s for s = Σ over H of w. The private
group ceilings and the degree-twelve improvement apply unchanged,
since the root at twelve has at most one neighbour outside Q. [Caps.py](Caps.py)
checks all multisets, initially allowing degree thirteen.

| d | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|
| Maximum s | 17 | 17 | 17 | 16 | 8 | 0 |

At eleven without thirteens require s + n11 + 2n12 ≤ 16, counting
neighbours by degree. We exclude thirteens below.

The [rank argument](../../critical_transfer/round5/Rank26.md)
gives T ≥ M. After excluding thirteens it also gives strictness here.
For clarity, at equality take the minimum two-cycle assignment as in
Round 15 (critical_transfer/round15/README.md at the comparison revision).
With r two-cycle stars, m one-cycle stars above eight and G the sum
of d−9 on these m stars, we have m+G ≤ 24−2r and G ≤ 3m. In the local
charge argument the double count is 140−M+5r+L+Z, with L extra cycle
length and Z edges on neither cycle. There is no degree-thirteen
exception. Thus 3(140−M)+5r ≤ m+2G ≤ 7(m+G)/4, impossible since
48 > 42. Hence T ≥ M+1.

## A common omission in closed-star tests

Fix x and a position v of its link H. Following
Round 17 (critical_transfer/round17/README.md at the comparison revision), prescribe blue
on the edges induced by X = N(v) outside H and x. A successful colouring
of Q−v would restore v with blue spokes into H and red elsewhere. Its
blue endpoints are independent, and x has no edge into X. Thus a failure
exists. Take an induced failure minimal subject to retaining X. Every
surviving unprescribed vertex has a strong link by restoration. In
particular every vertex in H and x itself is unprescribed.

Call v a start if x is forced out. Detect starts by deleting v and
then degree-eight positions reached through other deleted positions.
If the remaining link is not strong, x must go. At degree nine we also
test the only possible surviving eight positions. A position whose
degree drops to eight must have at most three neighbours in this link
and at most one among the other forced eights, by the two-star and
diamond restorations in [Path19](../../critical_transfer/round3/Path19.md).
These only recolour stars of unprescribed vertices. At degree eight
every v is a start.

Degree thirteen forces all its neighbours to have degree eight. Take
v in a largest component of H. All positions in this component go.
The remaining link has at most six positions if there were at most
two components. Each component has order at least four, so in the
only other case the remaining two components are four-cycles and
the link is bipartite. Thus x and then the whole link go. The
prescription has size at most five. The remaining graph has at most
124−104+26 = 46 edges since all link positions have codegree at most
four. This contradicts the 65-edge lemma (critical_transfer/round11/Proof.md at the comparison revision)
for a colourable graph with a failed prescription on at most nine
triangle-free positions.

Now degrees are at most twelve, so |X| ≤ 9. If x and Z within H are
forced out for a start v, v in Z, the remaining induced graph contains
the failure and admits a good colouring without the prescription by
criticality of Q. Necessarily

    124 − d − Σ over Z of (7+w) + e(Z) ≥ 65,
    27 − |Z| − (7+w(v)−|N(v) ∩ Z|) ≥ 11.

For the second inequality enlarge X to include all remaining neighbours
of v. These form a triangle-free set of size at most eleven. The
[ten-position extension](../../critical_transfer/round3/Local.md)
would succeed with at most ten outside vertices. Starting Z at v,
include y whenever |N(y) ∩ Z| ≥ w(y), since y also loses x.

**Common omission lemma.** Suppose at least eight positions of H have
degree eight in Q. Write L for these lights. For a start v outside L,
use Z = L ∪ {v} in the second inequality. This gives

    w(v) ≤ 8 − |L| + |N(v) ∩ L| ≤ |N(v) ∩ L|.

Consequently v must go for *every* start, since all lights and x
disappear in each of those tests. This inference uses the same fixed
light set and does not identify two minimal failures.

At degrees 10, 11, 12 test respectively at least 8, 8, 9 light
positions. Use the link catalogue of Round 13 (critical_transfer/round13/README.md at the comparison revision)
before any order-specific screens. Try every light subset of the required
size or larger using positions of codegree at most four. The checker
finds at least one start in every case. With Z equal to L together with
all detected starts, even charging just one unit of weight per nonlight
in Z violates the first inequality. The resulting light caps are 7,7,8.

## A common remainder at small roots

At eight and nine let C be the set of starts for which closure deletes
all of H. For each such start the same graph R outside x and H fails
the corresponding prescription. Its edge count is M−8d−s+e(H).
No vertex y is isolated there, since otherwise its neighbours are
contained in H and a colouring after its deletion extends by copying
the spokes of x.

If |C| ≥ d−1, it spans an edge by strength. We use the following
Round 14 (critical_transfer/round14/README.md at the comparison revision) observation.
A vertex of R of degree below eight can be deleted preserving failure
for any start missing it, by unprescribed restoration. At degree at most
three this works for every start. Indeed the link is bipartite with
all prescribed neighbours on one side, since those neighbours are
independent. Delete the vertex also from the prescription, then restore
its prescribed spokes blue and orient the two parts oppositely. At
degree four this works for at least one start. The sole obstruction to
the same orientation is a four-vertex path with both endpoints
prescribed. Adjacent starts cannot both see the vertex and a fixed
path endpoint by K₄-freeness.

At 65 edges this forbids all degrees below eight except possibly a
degree five seeing all seven starts when d=8. In that exception each
such vertex has Q-degree twelve and the degree deficit 8·19−130=22
needs at least eight of them. Every start would see at least 32
neighbour weight, above the caps. At d=9 even 8·18 exceeds 130.

When d=8 and C=H, even 68 edges are impossible. A degree four through
seven vertex can be deleted for some start by the preceding argument
and the Q-degree cap twelve. This would leave fewer than 65 edges.
The deficit 8·19−2·68=16 now requires at least three vertices of
degrees one to three. All can be deleted successively for every start,
costing at most three edges together. If two were adjacent their R
degrees would sum to at most four. For smaller Q-degree p they would
have at least 2p−12 common neighbours in H, exceeding p−4 unless both
have degree eight. Two eights have codegree at most three. So exactly
three independent vertices of R-degree one are deleted. They each
see at least seven of H. On the remaining 16 vertices each prescription
requires at least four positions by colour interchange and the
[path lemma](../../critical_transfer/round3/Local.md). Thus
56+s−2e(H) = Σ over H of |X| ≥ 8·4+21 = 53, whereas
68 ≤ 124−64−s+e(H), a contradiction.

## Integer certificate

[Star.cpp](Star.cpp) scores each root. Use a=d−8, p the codegree at a
position, b the weight of its vertex. Begin at

    850502483 − 10^9 a + 31292758 (2e(H)−3d).

For a<b add the entry of the upper triangular array edge at a,b and
for a>b subtract the entry at b,a. At an 8–9 edge add at eight and
subtract at nine

    −12420214 [p=3] + 968891 [p=4] − 15253092 i − 2137464 j,

where i,j count common neighbours of degrees eight and nine. On
edges from degree at most nine to degree k ≥ 10 add at the smaller
endpoint and subtract at the larger p times the entry for k in
(21796581,41202189,31292758). These terms cancel edgewise.

At eight and nine use the [historical seeds](../../critical_transfer/round3/Seeds.py)
with all assignments of the allowed neighbour degrees. The link,
heavy set and required large positions use the order-independent
tests of [Round 5](../../critical_transfer/round5/README.md).
No path bound from a different order is used. Negative scores need
no further test. For the others check the starts, closure and common
remainder above.

At degrees ten to twelve try every neighbour histogram under the caps
and all sorted link-degree sequences. Matching sorted codegrees to
sorted neighbours is necessary by p ≤ 4+b. Assigning the smallest
codegrees to the eight and nine positions gives an upper bound on
the score since their common charge is subtracted. These are relaxed
tests after the separate light cap proof.

| Root degree | Scored rows | Maximum score |
|---:|---:|---:|
|8|972358|−18|
|9|25260042|−23|
|10|32208|−1|
|11|45141|−17|
|12|9482|−19|

Yet the total must be at least
28·850502483 − 24·10⁹ + 6·31292758 = **1826072** by strict triangle
rank and 2M−224 ≤ 24. The 64-bit arithmetic has ample range, since
a single score has at most twelve position terms each bounded in
absolute value by 10⁹, plus the initial term of absolute value below
10¹⁰. This contradiction proves the bound.

Run `bash star.sh` here with Python 3.11+, GNU C++17, sha256sum
and assertions enabled. An absolute directory of existing seeds and
catalogue may be passed as the sole argument. The script checks both
digests in either mode. All historical graph and prescription arguments
are imports. Numerical optimisation was only used to discover prices.

## Order 29 needs at least 128 edges

Suppose now Q has order 29 and M ≤ 127, so F = 2M−232 ≤ 22.
The same exterior argument uses 38 exterior vertices containing two
lows. In degrees eight through thirteen the neighbour excess bounds
are 19,19,18,18,10,2. No extra degree-eleven restriction is used here.

At thirteen at least eleven neighbours are light. Every component of
the link is nonbipartite. Otherwise alternating signs on its spokes
give a kernel vector of the triangle-edge matrix. A start forces all
the lights out and hence loses at least 13+7·11−22 = 68 edges, even
just counting eleven lights and x, contrary to the 65-edge prescription
bound. Indeed each light has codegree at most four and other positions
at the root have degree at most ten by the excess cap, so the
prescription size is at most seven.

There must be a start. Otherwise each of at most two heavy positions
reaches at most four lights by paths with only lights after the initial
position, since deleting five lights and the heavy defeats the order
test for strength. There is a component consisting entirely of lights.
It has at least five positions by nonbipartiteness and at most five
by the same deletion test. Thus it is a five-cycle. There is just
one other component since all components have size at least five.
Each heavy now reaches at most two lights. If it reached three, deleting
it and those lights would leave the five-cycle and at most four other
positions, permitting a cut with just one uncut edge. All lights of
the other component are reached from some heavy, but there are at
least six there. This proves the contradiction. Thus Q has maximum
degree twelve, and strict triangle rank follows as before with
3(145−M) ≥ 54 and m+G ≤ 22.

### Path omissions before using closed stars

Use the [path inequality](Small.md) with 29 vertices
and F ≤ 22. The folded-column argument, gain bounds and small
omitted sets there apply unchanged. An edge-minimal failure of the
listed path prescription omits r ≤ 10 vertices including the root,
by the order-18 path extension. In the notation there,

    760(29−r−3)+312 ≤ 1524(22−Δ+24−Σ Kᵢ) + Σ gain(Kᵢ,i).

For r=3 test (lower Δ, upper 24−Σ Kᵢ) equal to (18,3), (20,6)
and (22,9) by [Path20](../../critical_transfer/round4/Path20.md).
For r=4 through 10 take the [drop bounds](../../active_contacts/Deletion.md)
24,26,28,28,28,28,26 and upper bound 3r. These use the original
critical graph on its own vertex set. The checker enumerates all
triples K with endpoint minimum five, middle minimum four, each
between 8−r and twelve. The minimum gap is 1740. Therefore r ≤ 2.

For each listed path of an eight- or nine-seed, every light neighbour
of the root off the path must go with the root, by unprescribed
restoration. Thus at most one such neighbour u can occur. If there
is one, every other neighbour outside the path that sees u must
have degree at least ten, since it survives losing the root and u.
Impose these requirements jointly on the original degree labels,
allowing a separate failure for every path.

### Star and price checks

In the star inequalities above substitute 127 for 124 and 28 for 27
in the bounds on edges and remaining vertices respectively. No light
cap screen is applied at large roots. Both small-root common remainder
tests still apply. At eight with all starts and at most 68 edges
the new deficit is at least 24, forcing at least four vertices of
degrees one to three. They are pairwise nonadjacent by the same
codegree argument, exceeding the budget of three. At 65 edges in a
complete start use also 4(28−d)−2|X| ≤ 65. Indeed R has no isolates,
so the 65-edge floor rules out removal of any vertex. Unprescribed
vertices have degree at least eight, prescribed ones at least four.

Use the same integer score formula with the order-29 constants of
Star.cpp. The four entries of extra multiply the indicators p=3,p=4
and the counts of common eights and nines in that order. The triangle
coefficient is 8353222.

| Root degree | Scored rows | Maximum score |
|---:|---:|---:|
|8|603091|−5|
|9|11338642|−4|
|10|38187|−3|
|11|115838|−13|
|12|39017|−1|

The total must be at least 29·818615747 − 22·10⁹ + 6·8353222 =
**1789975995**, impossible. The same replay runs both orders.
