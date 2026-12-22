# Order 67 with 45 highs

## Statement and scope

Let G be K₄-free on 67 vertices with no safe fourteen-set. If the marked graph has no red/blue edge colouring avoiding monochromatic triangles, then **there are at most 44 highs**. We use the definitions and results in the research branch at 70990cc791, together with the overlap and exchange reductions accompanying this note. This is a computer-assisted argument. The Lean files verify selected implications. The graph generation, finite searches and their translation into those implications remain outside Lean.

A safe set contains neither an ambient bare edge nor a triangle. An edge is bare if it belongs to no triangle and marked otherwise. A high has at least six bare neighbours. Every neighbourhood is safe, so ambient degrees are at most 13. Take an edge-minimal noncolourable subgraph Q of the marked graph and discard isolates. By the prior 46-high argument, Q has at least 22 active vertices and minimum degree at least eight. Thus highs are inactive. With exactly 45 highs the 22 lows are precisely the active vertices. The earlier result already excludes more highs.

We use the following inputs from the fork.

* Sections 1–3 of [the 46-high proof](../order67_exclude46/Order67Exclude46.md) give the link conditions and orientation argument. Its full result supplies the exclusion of order 21. The fork's Critical.excess_eight gives total degree excess over eight at least eight. Critical.no_all_light_diamond rules out an 8–8 edge with two common degree-eight neighbours.
* [The overlap argument](../order67_exclude45_overlap/Order67Overlap.md) bounds any triangle-free enlargement of a neighbourhood, avoiding its centre, by ten vertices. Both Q and the ambient graph on lows have maximum degree at most ten.
* [The exchange argument](README.md) gives the degree-ten incidence bounds from the private-group tables, and excludes residual minimum degree below three for every degree-nine pivot when Δ(Q) = 9. Its earlier order-12 extremal scan is unnecessary.

Write S = N(v), R = V(Q) ∖ (S ∪ {v}) and tᵥ = e(S). All degrees below refer to Q unless otherwise specified. A link is triangle-free, has minimum degree two, and every bipartition leaves at least two internal edges. These follow by minimality as in the 46-high proof. Every edge has at least two common neighbours.

## 1. Degree ten

Use the exchange incidence argument with the tables in the 93-edge proof and predecessors at the same order of W. The ambient counts a,b,f of internal degrees 8,9,10 satisfy

    59a + 71b + 80f ≤ 40a + 36b + 30f + 7(5a + 4b + 3f) + 180.

Consequently the core excess B = Σ(deg − 8) is even and at most 22. At any core ten, the neighbouring excess sum s is at most nine. The local bound uses the equality of core and ambient low neighbourhoods there. This dependence on ambient incidence matters. The argument does not establish a general order-22 Ramsey bound.

Take any degree-ten pivot. The exchange replay leaves 32 possible graphs on R, with lower bounds on the full degrees. Strengthen these by an exact covering calculation. A verified orientation with only conflict F forces a vertex of S to see all four vertices of F. Each S vertex sees a triangle-free subset of R of size at most seven, since it sees v and at least two members of S. For i in R collect all forced sets containing i. The minimum number of rows covering them is zero on the empty collection. Otherwise choose its first member, try every allowed row containing that member, delete all sets covered by that row, and add one to the smallest recursive answer. Add this lower bound to the degree of i in R. Ignoring other demands on the rows is safe.

Apply the weight enumeration in reduce.py to these strengthened bounds. For clarity, write f now for the number of tens in Q, H for those in R, and k = f−1−|H|. Enumerate weights 0,1,2 in R. Their sum is B−2−s, and tᵥ = e(R)−8−B/2+s lies between 10 and 20. Respect the numbers of eights, nines and tens in S. A ten with residual degree d misses exactly d vertices of S, hence sees weight at least max(0,s−d−min(k,d)) there. Together with the weight it sees within R this cannot exceed nine.

Only four residual codes occur, namely 7308118644888768, 8624533838211272, 8880626411482248 and 8989606832213184. At a pivot maximising s, every ten in R sees weight at most s within R. This leaves only 8624533838211272 and forces 6 ≤ f ≤ 11.

For each f, retain the sorted degree sequences of Q[H] from **all** pivots with that f. In the graph on the f tens, every vertex has degree f−1−|H| for some retained sequence, and its nonneighbours excluding itself induce a graph with a retained sequence. Generate all K₄-free graphs on f vertices between the minimum and maximum possible degrees. The simultaneous test in ten.py gives

| f | Generated | Passing at every vertex |
|---:|---:|---:|
| 6 | 1 | 0 |
| 7 | 4 | 0 |
| 8 | 46 | 0 |
| 9 | 1,142 | 0 |
| 10 | 88,634 | 0 |
| 11 | 33,827 | 0 |

This excludes maximum degree ten.

## 2. Degree nine and the choice of pivot

The link conditions leave seven order-eight and 61 order-nine links. In caps.py the following extension test proves that every edge has at most four common neighbours, and an 8–8 edge has at most three.

For an edge xy with r common neighbours delete x and y and take a good colouring of the rest. In the link of x, remove y. For every possible colouring of its remaining edges compute the family of spoke colourings avoiding monochromatic triangles at x, projected onto the r common positions. In detail, start with all bit strings. For each edge with colour i, forbid assignments having i at both ends. Branch over both choices of i. Project by taking unions over the deleted coordinates. Keeping just inclusion-minimal families for each rooted link suffices. Do the same at y, even allowing inconsistent fixed colours between the two links. For every pair of families and every identification of the common positions there must be two strings with no shared zero or no shared one. Colour xy by the missing shared colour. This contradicts criticality. The test passes for r = 5 on the whole catalogue and r = 4 on the order-eight catalogue, with 172 and 34 distinct minimal families respectively. Larger r are absent in each corresponding catalogue.

Write a,b for numbers of eights and nines, c for crossing edges, m for the number of edges, T₈,T₉ for link edge sums by degree. Then T₈ + T₉ ≥ 3m. Indeed, if there were fewer triangles than edges, the triangle versus edge incidence matrix would have a nonzero real null vector. Every triangle meeting its support has both signs. Colour the support by sign and the remaining proper subgraph by minimality.

In an eight-link, each neighbour of degree eight has link degree at most three and at most one degree-eight neighbour there by the diamond lemma. Checking every marking gives tᵥ ≤ 8 + number of nines in the link, so T₈ ≤ 8a+c. For each nine write sᵥ for its number of neighbours of degree nine. Subtract the edges incident with S from m = 88+b/2 to get

    eᵥ = e(R) = 16 + b/2 + tᵥ − sᵥ.

Since Σ sᵥ = 9b−c over nines, substitution yields

    2 Σ eᵥ = 14b + b² + 2T₉ + 2c ≥ 33b + b² + 176.

Choose a nine maximising eᵥ. For even b from 8 through 22 this forces eᵥ ≥ 30. At equality b is 12,14 or 16. Then R has b−1−sᵥ = 13+b/2−tᵥ ≤ 11 nines since tᵥ ≥ 10. These arithmetic steps are checked in Order67Rank22.lean.

## 3. No triangle-free enlargement of a nine-link

Here v can be **any** nine. Suppose S ∪ {x} is triangle-free for x in R. Put A = S ∪ {x}, B = R ∖ {x}. The complement of A consists of B and the isolated v. Every y in B sees an edge in A, since otherwise a triangle-free eleven-set enlarges S, contrary to overlap. Thus Δ(B) ≤ 7.

We describe the finite tests used here and later. For a triangle-free side A, apply the head rule of the exchange proof to its complement. An isolated or pendant v can be omitted with no head, making any pendant edge blue. Every forced four-set must be covered by an A vertex's neighbourhood in the remaining graph. Each such row is triangle-free. For a vertex or an edge in the remaining graph the available numbers of rows are bounded by nine minus its internal degree or four minus its internal codegree, respectively. One can count all forced sets through it and divide by the largest number a row could cover, or exhibit more pairwise incompatible forced sets than available rows. Two sets are incompatible if their union exceeds the width bound or contains a triangle. No negative answer from a bounded orientation search is used to discard a graph.

Only the 1,001 eleven-vertex exceptions from the exchange replay can be B. Applying the degree bound, the K₃,₃,₃ exclusion of the 46-high proof and the row tests with width nine leaves 90. Each internal neighbourhood must occur as an induced subgraph of a link. Testing the necessary signature consisting of the sorted list of sorted neighbour degrees inside that subgraph leaves 65.

For each y of B-degree at least six, C = N(y) ∩ A has size two or three and contains an edge. Call a member meeting all its edges a centre. If a centre u belongs to S, replace u by y in A. This preserves triangle-freeness. The complement now has v pendant on u. Try every possible mask M of neighbours of u in B ∖ {y}. It has size at most five since u sees v, two S neighbours and y. The row M ∪ {y} is triangle-free. At most three members of M see y because uy has a common neighbour in A. For B-degree seven, C is an edge. Then at least one member of M sees y, each edge from y within B already has at least one common neighbour in B by K₄-freeness, and no such neighbour of y with codegree four can be in M. Test the exchanged graph with width nine.

If no mask survives, the only centre is x. Thus C is a two-edge path centred at x, the B-degree is six and y also extends S to a triangle-free ten-set. Any two distinct extenders must be adjacent by overlap, and all extenders form a clique of size at most three. Counting x leaves at most two forced y, adjacent if there are two. No B passes these checks (finish9.cpp and cases.py).

Therefore for every x in R the set Cₓ = S ∩ N(x) contains an edge. In particular Δ(R) ≤ 7. If dᵣ(x) = 7, x has degree nine and its seven residual neighbours induce a nine-link with an adjacent pair removed. Enumerating all labellings of these seven positions from links of maximum degree four gives 91,395 allowed bit patterns.

## 4. The residual census and exchanges

Return to the nine maximising eᵥ. We have 12 vertices, minimum degree at least three by the small-degree extension replay, maximum degree D between five and seven, and at least 30 edges. For each D generate all K₄-free graphs with the indicated degree limits and 30 through 6D edges, keep exact maximum D and apply the seven-position test wherever relevant. The initial row width is six since each member of S sees v and at least two members of S.

| D | Generated | Eligible | After direct search | After forced rows | After exchanges |
|---:|---:|---:|---:|---:|---:|
| 5 | 4,619 | 4,619 | 22 | 9 | see §5 |
| 6 | 232,782,407 | 232,777,788 | 275,138 | 1,584 | 5 |
| 7 | 1,539,358,779 | 897,760,806 | 2,505,278 | 34,203 | 0 |

The first column of counts includes graphs of smaller maximum degree. The eligible classes are disjoint and contain 1,130,543,213 graphs in total. rapid.cpp verifies successful head choices by reconstructing red edges, checking both colours on internal triangles and checking every potential conflict. It uses the incompatible-set test above. The search budgets affect how many graphs go forward.

For x of residual degree d = 6 or 7, Cₓ has a centre u. Replace u by x in S. The possible masks M = N(u) ∩ (R ∖ {x}) obey the same size, triangle and common-neighbour restrictions as in §3. Again v becomes pendant. Rows in the exchanged triangle-free side have width at most max(7,d+1), since the remaining S members see v and still have a neighbour in S ∖ {u}, while x sees d vertices of R and u. Use this width in the exchange test.

At d = 7 both members u,w of Cₓ are centres. Each has to pass the test. Their masks must intersect in an independent set disjoint from Nᵣ(x), since uw is an edge and both see x. Each mask meets Nᵣ(x) in one to three vertices. Each xy in R with only one common neighbour there requires y in at least one mask, and zero common neighbours there is impossible. The pair test in swapfast.cpp checks these conditions. The zero-common-neighbour restriction is **only** used when Cₓ is an edge. A third vertex in Cₓ could otherwise supply a second nonadjacent common neighbour.

## 5. Finishing degrees five and six

At D = 5 the residual is 5-regular with 30 edges. Section 2 requires an eight x in R. Then Cₓ has size three and a centre. Run the exchange at each possible x with width seven. Eight graphs have no possible mask. In the ninth, code 7175261922907788480, each surviving M ∪ {x} induces a five-vertex path with x in the middle. In the link of the centre u this path remains on removing v and its link neighbours. In every such catalogue entry the middle has degree at most three in that link. Thus Cₓ cannot be a two-edge path, since x would have two neighbours on the path and two in Cₓ in the link of u.

So Cₓ has just one edge. Both its ends must have surviving masks with independent intersection. Try every such pair and all 32 ways the third vertex can see the five neighbours of x in R. The resulting link of x always fails triangle-freeness, minimum degree two or the order-eight signature test. This is the regular check in cases.py.

At D = 6 the following five residuals remain. The second column counts possible pivot links tested, including those rejected immediately by an empty domain.

| Residual code | Link cases |
|---:|---:|
| 17913885356806577288 | 32 |
| 7463492299059500224 | 53 |
| 15248805672859969736 | 16 |
| 5732498433249252544 | 49 |
| 17661402371416824008 | 32 |

All residual degrees are five or six. Try every nine-link of maximum degree four with tᵥ ≥ eᵥ−22. Indeed b ≤ 13+sᵥ in §2 gives eᵥ−tᵥ ≤ 22.5. For each pair complete.py uses a Boolean 12 by 9 cross-edge matrix. The following are necessary conditions.

1. At x in R select a subset Cₓ of size 8−d or 9−d containing an edge. The two parts of the link of x must have signatures of complementary induced subgraphs in a single catalogue link. If Cₓ has a centre, some exchange mask must survive. This holds also for size four whenever a centre exists. If Cₓ has size two, every internal edge from x needs an internal common neighbour.
2. At u in S select a triangle-free row of size 7−degₛ(u) or 8−degₛ(u). Its signature must occur after deleting a vertex of degree degₛ(u) and its neighbours from a link. For |Cₓ| ≤ 3 each centre u must select a row whose deletion of x is among its surviving exchange masks.
3. Enforce the edge codegree limits two through four and upper bound three for internal 8–8 edges. For S edges count v as well. Exclude a complete cross rectangle between two internal edges. For an internal R edge with no common R neighbour the two selected subsets must have at least two common members forming an independent set.
4. For each automorphism of R compare the first moved matrix row with its image and require lexicographic order. A lexicographically least labelling satisfies all comparisons. Any actual completion passes the necessary tests under every relabelling, regardless of orientation search order.
5. For any returned model inspect the completed links. If a signature is absent from the full catalogue, block just the assignment of the cells determining that neighbourhood and its induced edges. Such a clause cannot remove a true solution. A model limit raises an error.

No completion survives. Signature equality is used only as a necessary condition throughout. The five cases together with §4 exhaust the possibilities, proving the stated bound.

## Replay

Use a Linux x86-64 machine with BMI2, GCC with C++17, Bash and GNU tools, Python 3.10+ with python-sat (tested with 1.9.dev27), Lean 4.33.1 and nauty 2.8.9. Run from this directory with a clean output directory.

    GENG=/absolute/path/to/geng bash verify45.sh

The sibling order67_exclude46 supplies core_check.cpp. JOBS controls census concurrency and WORKERS controls exchange concurrency. OUT selects the census directory, default run9. Only resume unchanged sources and outputs with bash verify45.sh --resume. For a second completion run after the first, use SAT=glucose42 python3 -B complete.py. The default is cadical195. Python and C++ assertions must be enabled. The recorded run returned no model under both CaDiCaL 1.9.5 and Glucose 4.2 using the same encoding. The replay checks manifest.txt for per-shard counts and SHA-256 digests, and completion.txt for the 182 outcomes. False means no completion. The replay compares fresh link catalogues and the order-eleven exception list before using them. It does not regenerate the prior 46-high proof or private-group results.

The result is conditional on the stated earlier mathematics, catalogue completeness and correct execution of the finite checks including the SAT implementation. No end-to-end Lean theorem, removal of the project's threshold hypothesis or exclusion of 44 highs is claimed.
