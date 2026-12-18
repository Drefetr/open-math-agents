# Pure outsiders and the critical incidence budget

Use the reduced obstruction, with the critical union R on A of order a, and write
e(v)=k(v)−8 on A. Let P consist of all vertices with b≥10. These are pure since
positive marked degree is at least five. For each vertex y write p(y) for the
number of bare neighbours in A. At x in P use

    b = b(x),    p = p(x),    t = sum of e(v) over v in A ∩ N(x).

The following cut uses only the contact, rank and link inputs of the active-root
bound and 22≤a≤34. In particular, no coloured comparison or order-24 transfer is needed.

## Statement

Use the integer function δ(a,b,p) defined below. Put

    F(x) = max(0, 8p+t−δ(a,b,p), [b=12 and p=3]),
    G(x) = 2(b−9)p−2F(x).

Write L for the established doubled floor. For v in A let

    S(v) = 6−11e(v)−[16b+(2b+h−4)k+18(h−k)−L(d,b)].

Here and below quantities on the right are evaluated at the indicated vertex.
Then

    11E + sum_A S + sum_{y outside A, b(y)≤8} 2(9−b(y))p(y)
       ≤ 6a + sum_P G.

One can keep additional marked losses and clipping at outsiders outside P.
The internal active bare losses have already been used in this version.
The local check gives S(v)≥e(v)(e(v)−1). To recover the factor 18 for a
noncritical marked first step, at a middle vertex of marked degree five its
link is a five-cycle, so the continuation loses two to closures. At larger
marked degree even a single closure suffices.

## Two directions of one pair

For x in P, put T=N(x), an independent set. For v in A outside T let B(v)
and M(v) count its bare and marked edges into T. With root v and outsider x
the path count before clipping is exactly 2(B(v)+M(v)), since all edges at x
are bare. There are no triangle closures on these paths. With root x and
outsider v the clipped count is 2 min(2,B(v)), since T is independent.
Let c(x) be half the clipping loss in the first direction. Then

    c(x) ≥ sum_v M(v) − U,    U = sum_v min(M(v), (2−B(v))_+).

Every critical edge from a member of A∩T ends outside T by independence, so
the sum of M is at least 8p+t. In the reverse direction the contact floor
L(b,b)=24b−126 gives U≤2(66−b)−L(b,b)/2=195−14b. This accounts for the whole
outsider population, since the omitted deficits are nonnegative.

Let Z be the active outsiders with B=0 and z its size. An independent
(14−b)-set there would extend T to a safe fourteen-set. Thus z≤17,8,3,0 at
b=10,11,12,13. For completeness, a triangle-free graph on nine vertices
either has a degree at least four, has a degree at most two with six
nonneighbours containing an independent triple, or would be cubic on an
odd number of vertices. This proves the required order-nine Ramsey bound
and its complement, using the elementary six-vertex triangle or independent
triple result. Splitting the other seventeen vertices at a vertex gives
the order-eighteen bound.

For y in T let S_y consist of the active outsiders with B=1, unique bare
witness y and M≥1. Its members are pairwise nonadjacent because their edges
to y are bare. Together with T minus y they form a safe set. Hence
|S_y|≤14−b. For y in A use instead |S_y|≤p(y), charging

    J(x) = sum_{y in T ∩ A} p(y).

Write Y=b−p and s for the total size of S_y over y outside A. Then
s≤min((14−b)Y,a−p−z). The contribution to U from the zeros is at most 2z.

For b=11 one can charge more precisely. Each zero has at least (z−4)_+
neighbours in Z, because its nonneighbours there form a clique. Each
three-member S_y must meet every zero by an edge, since adding a zero
with no such edge to (T minus y) and S_y would be safe. Two nonadjacent
zeros cannot have the same unique neighbour in S_y, since removing that
neighbour and adding both would be safe. Thus the zeros with any one
specified unique neighbour form a clique of size at most two by K₄-freeness.
The triple requires at least 2z−6 edges to Z. A pair requires at least z−3
since the zeros avoiding both form a clique. Summing over outside-A positions
gives at least (z−3)_+(s−Y)_+ edges. These edges and internal Z incidences
are disjoint from the marked contacts into T.

Therefore set δ equal to the smaller of 195−14b and the maximum of s+u over
the described ranges of z,s. Use u=2z except at b=11, where

    u = min(2z,13z−2 ceil(z(z−4)_+/2)−(z−3)_+(s−Y)_+).

Ignore negative u. We have proved U≤δ+J and hence c(x)+J(x)≥(8p+t−δ)_+.
The charge for all J in doubled units is at most

    2 sum_{y in A} p(y) |N(y) ∩ P| ≤ 8 sum_{y in A} p(y).

Indeed a positive p(y) leaves at most four other bare neighbours. This is
covered by the internal loss 2(9−b(y))p(y) at each active y.

## The extra unit at degree twelve

If b=12 and p=3 then δ≤24. It remains to allow one unit of F even if
t=0 and c(x)=J(x)=0. Call these particular roots exceptional. For each,
all inequalities on M are tight. There are three zeros forming a triangle,
nine outside-A singleton pairs, exactly two marked contacts per zero and one
per singleton. All these marked contacts go to A∩T by equality with the
critical count.

For each pair S_y, each zero must conflict with at least one member of
the pair by a bare edge or a triangle with a position of T minus y. Otherwise
it extends (T minus y) and S_y to a safe fourteen-set. This uses at least
nine distinct active neighbours at each zero in addition to two other zeros
and two positions of T. Thus its entire degree is thirteen inside A.
A member of S_y can conflict by triangles with at most one zero, because
its unique marked contact in T together with the member and two such
adjacent zeros would give a K₄. Each pair therefore needs at least one
bare conflict, so the sum of p over the three zeros is at least nine.

Each vertex serving as a zero this way has no neighbours in P and pays
nothing into J. Also it occurs for at most 32 exceptional roots. For each
occurrence it uses two edges from its thirteen active neighbours to the
root, and these neighbours each have at most five bare edges. Consequently
the unused internal loss at these zeros is at least 8·9/32 doubled units
per exceptional root in aggregate. This pays the two units required by F.
The proof establishes the summed inequality. The extra loss at degree
twelve may be paid at other vertices.

## Integer coefficients

The replay in PureClipping.py uses the following vectors. For each row the
conclusion is R₀ E ≤ K a + C |P|.

| Scale q | Incidence prices w(0),…,w(5) | C | K | R₀ |
|---:|---|---:|---:|---:|
|5|26,20,20,20,20,0|20|160|95|
|5|18,12,12,12,12,0|36|120|87|
|17|27,14,0,0,0,0|204|237|266|

In each row qG(x)≤C+sum w(e) over the p active neighbours, since each has
e≤4 and every multiset of these excesses is checked. An active vertex pays
at most (5−e)w(e) across all pure roots. Add the local bound

    q(6−11e−e(e−1))+(5−e)w(e) ≤ K−R₀e.

Summing proves the result. Replacing a by 67−H and |P| by H and using parity
gives E≤54 for H=33 through 39, E≤52 for H=40,41, E≤50 for H=42 and E≤48 for
H=43. Individual donor caps in the summed bound are 10,16,16,8 in increasing
order of degree. The actual a and |P| can improve these estimates. These are
necessary conditions, with no claim of feasibility or optimality.
