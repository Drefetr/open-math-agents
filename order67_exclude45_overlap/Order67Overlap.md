# Order 67 with 45 highs — a degree cap by overlapping residuals

## Claim

Let Q be a K₄-free, edge-minimal graph without a red/blue edge colouring avoiding monochromatic triangles, on 22 active vertices. Then **every triangle-free set S not containing v and containing all Q-neighbours of v has size at most ten**. In particular Δ(Q) ≤ 10.

By the companion 46-high proof, in the order-67 noncolourable branch with no safe fourteen-set and 45 highs, Q uses all 22 lows. Apply the claim to the low neighbours of each low in the ambient graph. These induce a triangle-free graph because the ambient graph is K₄-free. Thus **the ambient internal low degrees are all 8, 9 or 10**. If a core vertex has degree ten, every nonneighbour in the core shares an adjacent pair of neighbours with it, since otherwise adding that nonneighbour to the link preserves triangle-freeness. This does not exclude 45 highs.

## Inputs and overlap test

Use Sections 1–3 of ../order67_exclude46/Order67Exclude46.md, specifically the critical link conditions, the colouring construction, the order-ten census and the link lemma in Section 3.1. The census and the checks below are computer-assisted. We never use the degree-nine row bound on a 22-vertex graph.

For a graph H write R(x) for the induced graph on vertices other than x nonadjacent to x. In any K₄-free noncolourable graph H, if R(x) has at most ten vertices, padding by isolates to ten gives J or a graph containing K₃,₃,₃. Thus R(x) has at least nine vertices and if there are nine they induce K₃,₃,₃. If there are ten, at most one has residual degree at most five.

Here is the additional finite lemma. If R(x) has eleven vertices, take any v in R(x) and let T be the nonneighbours of v there, excluding v. When |T| is two or three, neither of the following can occur. Degrees in these two tests are in R(x).

1. Two nonadjacent members of T both have degree at most four.
2. A member isolated in T has degree at most three and an endpoint of an edge in T has degree at most five.

Indeed each matching graph admits a conflict-free choice of heads in the colouring construction. The replay enumerates all unlabelled K₄-free graphs of order eleven, examines every v and checks each successful choice directly. A failed search is retained and would fail the replay.

## First exclude large core degrees

Initially H = Q. The ten-position result gives Δ(Q) ≤ 12. Suppose a degree-twelve pivot v exists. Its nine nonneighbours form K₃,₃,₃. A vertex x in this copy of degree twelve has both its same-part peers in R(x), each sharing at least six neighbours with x. Since R(x) is also K₃,₃,₃, each peer has degree twelve and shares exactly six neighbours with x. Apply the same argument at each peer. The three sets of six neighbours outside the copy would be pairwise disjoint subsets of the twelve neighbours of v. Hence no member has degree twelve.

Now consider either this degree-twelve pivot or, in the absence of degree twelve, a degree-eleven pivot v. Write S for its neighbourhood. If R(v) contains K₃,₃,₃, every member has degree at most eleven. A degree-eleven member x would have two peers of residual degree at most five in R(x), impossible by the ten-position result. Hence all members have degree at most ten. For a degree-ten member x the two peers have residual degree at most four and are nonadjacent. They belong to T, which is precisely R(v) minus x and its neighbours therein, so has size two or three. Test 1 excludes x.

This leaves all members of degree at most nine. By Section 3.1 each has degree nine and its three external neighbours collectively see all of exactly one other part and none of the third. Sharing an external neighbour is symmetric. One choice from part A to B forces every B vertex to choose A and then every A vertex to choose B, leaving the third part no choice. This eliminates the copy, and in particular excludes degree twelve.

## The remaining degree-eleven pivot

R(v) must be J, the join of an independent triple A with the graph D obtained by subdividing one edge of K₃,₃ once. Call the two old ends of the subdivided edge endpoints. On each side of the original K₃,₃ the two other vertices are twins. Each of the six originals has six neighbours in J.

A member of A of degree eleven or ten would have two peers sharing seven neighbours. The ten-position result or Test 1 (|T| = 2) excludes it, respectively.

For a twin x, T consists of the other twin y isolated, plus the edge from the same-side endpoint e to the subdivision vertex. If x has degree eleven, R(x) must itself be J by the preceding exclusion applied at x. Inside this J the vertex v has three nonneighbours inducing one edge. Only a twin in J has this property. Indeed an endpoint has a path on its three nonneighbours, and the other two vertex types have different degrees. Thus the isolated y must have residual degree six. But x and y share six neighbours, giving residual degree at most 11−6 = 5. This rules out degree eleven for every twin. A degree-eleven endpoint is now impossible too, since both same-side twins share five neighbours with it and so have residual degrees at most five.

Suppose a twin x has degree ten. In R(x), y has degree at most four and e has degree at most five. They are nonadjacent. Test 1 forces e to have residual degree five. Test 2 forces y to have residual degree four. Equality implies both y and e have degree ten, and neither shares any neighbour in S with x. Repeating at y proves mutual disjointness of the three sets of neighbours in S. Each has size four, impossible in eleven positions. Hence twins have degree at most nine. A degree-ten endpoint now has two nonadjacent same-side twins of residual degree at most four in its three-element T, violating Test 1.

All six originals therefore have degree nine by the link lemma. Each chooses either A or its three D-neighbours for the collective external attachments. Along every edge between originals the choices agree in type, by symmetry of sharing an external neighbour. The originals induce a connected graph. Choosing A everywhere gives 24 incidences between originals and A through external neighbours, counting four per original. Each of the three A vertices has at most two external neighbours, each seeing at most three originals by K₄-freeness and the perfect matching among the originals. This gives at most 18 incidences. Choosing D everywhere leaves the external neighbours of any a in A unable to see any original. In the link of a, deleting an edge from the subdivision vertex to an endpoint makes D bipartite. The at most two external vertices together with the subdivision vertex induce a triangle-free graph on at most three vertices, also bipartite. Align the two bipartitions at the subdivision vertex. This contradicts the critical link condition. Thus Δ(Q) ≤ 10.

## Extending the result to the ambient low graph

If S as in the claim has at least eleven members, shrink it to eleven retaining all neighbours of v. Form H by adding just the missing edges from v to S. This preserves K₄-freeness and noncolourability. Every vertex of R(v) has exactly its old neighbourhood, with unchanged induced link because v is absent from the link. All those vertices have degree at most ten. Repeat the degree-eleven pivot proof for v, skipping the arguments about other degree-eleven vertices. The only critical links used are at vertices of R(v). The overlap tests apply to H since their colouring extension requires no minimality. This proves the claim.

## Replay and scope

From this directory run `bash replay.sh` with nauty 2.8.9 geng on PATH or set GENG to its absolute path. The sibling order67_exclude46 supplies core_check.cpp (Git blob da9572b6c4f05aee897e103521bd9a91696db9f2). With six workers the combined output was

    138892304 31566004 0

These are the total graphs, graphs matching either test, and unresolved graphs. Run `lean Order67Overlap.lean` with Lean 4.33.1 for the local arithmetic. The graph arguments, census and completeness of geng are outside Lean. The remaining cases have maximum core degree nine or ten, using the fork's lower bound of nine. No exclusion of those cases is claimed.
