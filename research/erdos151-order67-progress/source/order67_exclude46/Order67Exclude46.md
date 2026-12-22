# Excluding 46 highs in the noncolourable branch at order 67

Research proof and replay notes · 17 December 2026

## Claim and verification boundary

Assume G is K₄-free on 67 vertices, has no safe set of size 14, and its marked graph admits no red/blue edge colouring avoiding monochromatic triangles. Then **G has at most 45 highs**. Here a bare edge is in no triangle, a marked edge lies in a triangle, a safe set contains neither a bare edge nor a triangle, and a high has bare degree at least six.

The new argument excludes a 21-vertex critical core. It bypasses all low–high incidence exclusions, including the arguments for 93 and 94. The proof is computer-assisted. Its two principal external dependencies are the prior critical-core results and complete isomorphism generation by nauty's geng. The accompanying Lean file proves the colouring extension and arithmetic lemmas. It does not certify the enumeration, the full core theorem or the upstream result.

## 1. Reduction to the core

Every neighbourhood in G is safe, so ambient degrees are at most 13. Take an edge-minimal noncolourable subgraph Q of the marked graph and discard isolates. Use the existing results that it has at least 21 active vertices and that some active vertex has degree at least nine. These are the inputs Critical.twenty_one and Critical.large in the fork. The latter also follows on 21 vertices from the established lower bound of 88 core edges.

Every edge of Q belongs to at least two Q-triangles. Otherwise a good colouring after deleting it extends by choosing a colour that avoids the at most one obstructing triangle. In particular each vertex link (the graph on its neighbours) has minimum degree at least two. Links are triangle-free by K₄-freeness.

A link cannot be bipartite after removal of at most one edge. Delete the centre and take a good colouring of the remainder by minimality. Give the two link classes opposite spoke colours. If there is one internal edge, choose the spoke colour in its class opposite to its colour. This extends the colouring, a contradiction. The 107 triangle-free graphs on seven vertices all admit such a split, as checked in finish.py. Padding smaller links with isolates is allowed. Thus every active vertex has degree at least eight, also an existing core input.

A high has at most seven marked incident edges, hence cannot be active. If there are at least 46 highs, Q has exactly 21 active vertices. All remaining arguments use only Q. In particular the degree of a vertex below is its degree in Q, not necessarily in the graph on the lows.

## 2. A colouring test for the nonneighbours of a pivot

Fix a vertex v of Q, its neighbour set S and the remaining set R of size 20−deg(v). The graph on S is triangle-free. For each x in R choose at most one adjacent head p(x) in R. Colour the chosen edges red, ignoring direction, and every other edge in R blue. Require both colours to be triangle-free on R.

Colour the spokes from v red and the edges inside S blue. For x in R and u in S, colour xu blue if x has a head adjacent to u, and red otherwise.

A triangle meeting v has two red spokes and a blue edge. A triangle with two vertices in S cannot be all blue, since x and its head with those two vertices would give a K₄. A triangle with x,y in R cannot be all red, because a red xy is chosen by at least one endpoint, forcing that endpoint's cross edge blue.

The only possible obstruction is a blue edge xy in R with both heads defined and some u in S adjacent to all of

    {x, y, p(x), p(y)}.

This set must be triangle-free. It has four distinct vertices, since equality of the heads gives a triangle and pointing at the other endpoint makes xy red. Call such a potential four-set a conflict. If a choice has no conflicts, it gives a good colouring. If every conflict for a choice equals a fixed four-set F, some u in S must contain F in its R-neighbourhood. This last implication is used repeatedly for different choices on the same graph.

This extends the fork's ten-position orientation test. The theorem Order67Core21.extend proves the extension with the no-realised-conflict premise. The C++ search branches on a triangle with no red edge, tries a direction on one of its edges, and checks every successful choice independently by rebuilding the red graph. Search timeouts only leave cases for further tests. No failed search is used as evidence of impossibility.

## 3. Ten positions and the two dense obstructions

When deg(v) ≥ 10, pad R with isolates to order ten. A successful choice restricts to the original R because an isolate cannot select or receive an edge. The complete order-ten run gives the following trichotomy.

| Disposition | Graphs |
|---|---:|
| A verified choice without conflicts | 2,894,621 |
| Contains a complete tripartite K₃,₃,₃ | 10 |
| One remaining graph J | 1 |
| Total | 2,894,632 |

The graph J is the join of an independent triple A and a graph D obtained from K₃,₃ by subdividing one edge once. A join adds all edges between the parts. The checker identifies the graph explicitly. Its degree sequence is one 5, six 6s and three 7s. A ten-vertex graph containing K₃,₃,₃ has at least nine vertices of degree at least six. There can be no further edges inside the three parts of the K₃,₃,₃ by K₄-freeness.

It follows that Δ(Q) ≤ 11, since two padding isolates fit neither exceptional case. For degree eleven the nine actual nonneighbours must induce K₃,₃,₃. For degree ten there can be at most one nonneighbour of residual degree at most four.

### 3.1. A link containing K₃,₃

Suppose a link of size at most nine contains a K₃,₃ with sides B and C. Each additional vertex can see at most one side by triangle-freeness. Assign it to the opposite side, freely if unattached. With two or fewer additional vertices at most one internal edge remains. Thus there must be three additional vertices.

They must form a path of length two and must all be forced onto the same side. Otherwise one can arrange that at most one of their edges is internal. The middle of the path must have at least two neighbours on the side it sees, since otherwise flipping it leaves at most one internal edge. The endpoints must both attach there and avoid all middle attachments. Thus the middle sees exactly two vertices and the endpoints each see the remaining one. In particular the three extra vertices collectively see **all three** vertices of exactly one of B,C, with four edges in total.

### 3.2. Excluding K₃,₃,₃ anywhere in Q

Within such a copy, a vertex has two nonadjacent peers sharing six neighbours with it. Choose a vertex of largest Q-degree in the copy. If that degree is eleven, both peers have residual degree at most five in its nine-vertex residual graph, contradicting Section 3. If it is ten, both have residual degree at most four in its ten-vertex residual graph, again impossible.

Thus all nine vertices have degree at most nine and each link contains the other two parts as K₃,₃. By Section 3.1 every vertex has degree nine and chooses one of the other two parts. It shares an outside neighbour with every vertex of the chosen part and none of the third part. Sharing is symmetric. If a vertex of part A chooses B, every vertex of B chooses A and then every vertex of A chooses B. No vertex of the third part can make a choice. This excludes K₃,₃,₃ and therefore degree eleven.

### 3.3. Excluding J

Any degree-ten vertex must now have residual graph J, of minimum degree five. Hence a degree-ten vertex cannot have a nonadjacent peer of degree at most ten sharing six neighbours, or a peer of degree at most nine sharing five.

In a copy of J the three members of A share seven neighbours, so each has degree at most nine. Among the six original vertices of D, each of the four away from the subdivided edge has a twin sharing six neighbours, so these four have degree at most nine. Each of the two old endpoints of the subdivided edge is nonadjacent to a twin-side vertex among those four and shares five neighbours with it. Thus all six have degree at most nine.

For each original vertex x of D, its six neighbours in J induce K₃,₃ with sides A and the three D-neighbours of x. Section 3.1 forces degree nine and three neighbours outside J. These collectively attach to exactly one side. Along an edge between original vertices of D, choosing the D side at one end forces the same choice at the other by sharing an outside neighbour. The graph on the six original vertices is connected, so all six make the same type of choice.

If all choose A, count triples (x,u,a) where x is original, u is outside J, a belongs to A and u sees both x and a. Section 3.1 gives 24. Each a has at most two neighbours outside J. For each such pair (a,u), the original vertices seen by u are independent, or there is a K₄. The six originals span K₃,₃ minus one edge, with independence number three by a perfect matching. This gives at most 18 triples.

If all choose D, an outside neighbour of a member a of A sees none of the six original vertices. In the link of a, the at most two outside vertices can attach to D only through the subdivision vertex. The graph on them together with that vertex is triangle-free on at most three vertices, hence bipartite. Deleting one edge incident to the subdivision vertex inside D makes D bipartite. The two bipartitions can be aligned at their sole shared vertex. This contradicts Section 1.

We have proved that every core degree is eight or nine.

## 4. Eleven positions

Write b for the number of degree-nine vertices of Q. It is positive by the prior core input, even by the degree sum and at most 20. There are 84+b/2 edges. Fix any degree-nine pivot v. Write s for the number of its degree-nine neighbours, t for the number of edges inside S, and e for the number inside R. Summing degrees on S counts every edge outside R once except the t edges counted twice. Therefore

    e = 12 + b/2 + t − s.                                       (4.1)

Among the 1,897 triangle-free graphs on nine vertices, 61 pass the minimum-degree-two and link partition tests of Section 1. Their largest edge count is 16 and maximum vertex degree is at most five. Every edge of Q has at most five common neighbours. For degree-nine endpoints this follows from the table. For a degree-eight endpoint, a link vertex of degree at least five has an independent neighbourhood of size at least five. The remaining at most three vertices either span at most one edge or a path of length two. In the latter case the middle has no neighbour in the independent class, since such a neighbour could see neither endpoint and would have link degree at most one. Move the middle to the independent class. Both cases contradict Section 1.

For each u in S the row N(u) ∩ R is triangle-free and has at most six vertices, since u has v and at least two neighbours in S. A vertex x in R lies in at most 9−deg_R(x) rows, and an edge xy in R lies in at most five minus its number of common neighbours inside R.

The checker records forced four-sets using Section 2. For a fixed vertex or edge, let c be its row bound and w the maximum number of forced four-sets containing it that a single admissible row can cover. More than cw such sets is impossible. In the remaining 29-edge case finish.py also computes the exact minimum number of rows covering the required four-sets through one vertex, branching on the first uncovered set. Vertex 4 requires five rows and can occur in only four.

| Order-eleven disposition | Graphs |
|---|---:|
| Verified choice without conflicts | 138,891,280 |
| Contains K₃,₃,₃ | 360 |
| Forced four-set count exceeds row capacity | 359 |
| Retained for the final checks | 305 |
| Total | 138,892,304 |

Of the retained graphs, one has 29 edges and fails the exact cover test above. Exactly one has 30 edges, denoted D₃₀. All others have at least 31. This proves that **every** degree-nine pivot has e ≥ 30, with its equality graph determined up to isomorphism. This universal bound is used before choosing an extremal pivot.

## 5. The final two pivots

Choose v maximising s among degree-nine vertices. Let H be the degree-nine vertices in R. Then

    |H| = b−1−s,     b(9−s) ≤ 8(21−b),     e ≤ 28+b/2−s.

The middle inequality counts edges between the two degree classes. Each member of H has at most s neighbours in H. It cannot be isolated in R. Otherwise its nine neighbours coincide with those of v, and after deleting it one may copy the spoke colours of v to restore it. Every vertex of R outside H has residual degree at most eight.

The finite loop possible in finish.py tries all even b from 2 through 20, s from 0 through 9, and all subsets H of the required size. The conditions just listed eliminate all 303 retained graphs with at least 31 edges at a maximising pivot.

For D₃₀ add a bound valid for every x in H. Its nine-vertex link contains as an induced subgraph the link of x inside R. Let M(x) be the largest edge count of any of the 61 possible links having an induced subgraph with the same signature as that smaller link. The signature records the sorted list of degrees paired with sorted neighbour degrees, all taken within the subgraph. Isomorphic subgraphs always have the same signature. Collisions only enlarge the upper bound. Applying (4.1) at x gives

    30 ≤ eₓ ≤ 12+b/2+M(x)−|N_R(x) ∩ H|.

Only one assignment survives in the supplied labelling of D₃₀ (code 8624533838211272).

    b = 10,   s = 3,   H = {0,1,2,5,7,8}.

Take y = 1. It has two neighbours in H and M(y) = 15. Hence

    30 ≤ eᵧ ≤ 17+15−sᵧ ≤ 30.

Thus eᵧ = 30, sᵧ = 2. Its residual graph must again be D₃₀. Repeat the same subset test for b = 10 and s = 2, **dropping both conditions that required the pivot to maximise s**. There is no assignment. This is the contradiction.

## 6. Consequences and upstream work

There is no 21-active-vertex critical core with the stated inputs. Together with the fork's existing size bound, every such core has at least 22 active vertices. Consequently at most 45 of the 67 vertices can be high in the noncolourable, no-safe-fourteen branch. Equivalently, a K₄-free graph of order 67 with at least 46 highs either admits a good marked colouring or contains a safe fourteen-set.

For the project's transversal statement the good-colouring branch and the threshold assumption H(67) ≤ 14 should be handled as in the existing reduction. This argument does not remove the threshold hypothesis and does not exclude 45 highs.

The next formalisation target is a core-size theorem. Certify the link tables, graph generation or a covering decision tree, colouring witnesses, forced-set counts, exceptional-graph arguments and subset computations, then connect the resulting lower bound 22 to the fork. The accompanying Lean file checks only the extension rule and numerical implications. The computation should receive independent review before any claim of a new general Ramsey bound.

### Inputs and attribution

- [Core definitions and Critical.large](https://github.com/Drefetr/open-math-agents/blob/e7251c3a68dfce6eb84428fdfaf42b75650022d2/Order67G11CoreFacts.lean)
- [Critical.twenty_one](https://github.com/Drefetr/open-math-agents/blob/e7251c3a68dfce6eb84428fdfaf42b75650022d2/Order67G11CoreSizeTwentyOne.lean)
- [The fork's earlier ten-position colouring construction](https://github.com/Drefetr/open-math-agents/blob/e7251c3a68dfce6eb84428fdfaf42b75650022d2/Order67G11CoreSizeTenBridge.lean)
- [nauty and Traces](https://pallini.di.uniroma1.it/), Brendan McKay and Adolfo Piperno. The enumeration used geng from nauty 2.8.9.
