# Crossing choices for the three exterior selections

Use the notation of Order67Lower32. Assume there are at most seven marked crossings, each active vertex has at least eight internal marked neighbours, and each exterior chord in a mixed triangle belongs to at least one of the three exterior selections. This coverage holds for both insertion rules of Order67Lower33. Every exterior chord of a mixed triangle has both endpoints incident with marked crossings. Any high with such a crossing has exterior marked degree at most six, and every newly inserted edge at such a high is covered. Edges within the starting set are also covered.

For each selection form two comparisons with complementary active bits and the same exterior bits, after deleting a vertex of $R$. The six comparisons can use at most $3m$ copies of crossing edges. Moreover, for each pair, on restriction to any set of surviving vertices and a fresh choice of complementary active bits, the number of crossing copies needed is at most the number of old copies on the surviving crossings. This property concerns restriction of the exterior bits. It also permits reinstating the deleted vertex of $R$ since it has no marked crossings.

Consequently the $174\delta$ term of (5) in Order67Lower32 may be dropped. When applying the exterior-root argument in ExteriorSlack.md, the extra crossing cost in each restricted pair is at most zero. Thus both the duplicate penalty and the allowance for unused crossings may be set to zero in that argument. Sum over the three pairs before using the bound $3m$ on total crossing copies.

## Conflict graph

The vertices are the marked crossings. Two conflict when they occur in a common triangle. A triangle in this graph would consist of three pairwise incident edges of the bipartite cut, sharing a common endpoint. Their opposite endpoints would be mutually adjacent, forming a forbidden four-clique with the common endpoint. Thus the conflict graph is triangle-free. A conflict has type O if its third edge, the chord, is exterior, and type A if its chord is active. A type O conflict forces its two crossings to share an active endpoint, and a type A conflict forces them to share an exterior endpoint. Each active endpoint supports at most $13-8=5$ crossings.

### Bipartite type O subgraph

CrossCoverage.cpp checks the following finite assertion. For any assignment of first-comparison bits to the type A chords, the crossing vertices can be given bits so that

* the two bits on each type O conflict are opposite, and
* on each type A conflict the two bits and the specified chord bit sum to one or two.

Complementing the crossing bits gives the second comparison with complementary active bits. Every crossing then occurs exactly once in the pair. The type O graph remains bipartite under restriction, so the same assertion gives fresh assignments costing exactly one copy per surviving crossing.

The checker grows triangle-free graphs through order seven by adjoining a vertex on every independent subset. It groups candidates by a neighbour-degree invariant and discards a candidate only after finding a complete adjacency-preserving bijection to a representative. Isolated vertices can be assigned arbitrarily and complemented, so the final test omits graphs with isolates. For each graph it tries every choice of type A conflicts. To obtain necessary conditions, it merges the active endpoints of type O pairs and the exterior endpoints of type A pairs separately. A forced active class has size at most five. Distinct crossings cannot agree in both endpoint classes. Every conflict forces an adjacency between its two opposite endpoint classes. Consequently two crossings already sharing an endpoint must conflict if adjacency between their opposite classes is forced. The test enforces these conditions only. Further identifications or coinciding chord bits are unnecessary.

For a surviving assignment of types, enumerate all crossing bit vectors proper on the type O subgraph. An empty list is exactly the nonbipartite case below. Otherwise enumerate all type A chord bits up to exchanging the two comparisons, and assert that at least one listed vector is valid.

| Crossings | Graphs without isolates | Bipartite O types passing the tests | Chord assignments checked |
|---:|---:|---:|---:|
| 2 | 1 | 2 | 2 |
| 3 | 1 | 4 | 5 |
| 4 | 4 | 24 | 46 |
| 5 | 7 | 67 | 224 |
| 6 | 24 | 338 | 2,349 |
| 7 | 69 | 1,307 | 22,232 |

Replay using `g++ -std=c++17 -O3 CrossCoverage.cpp -o coverage && ./coverage`.

### Nonbipartite type O subgraph

An odd cycle consists of crossings with one common active endpoint $v$. Since there are at most five such crossings and the cycle is triangle-free, it is a chordless five-cycle. No other crossing meets $v$. Write its spokes as $vy_i$ for $i$ modulo five. The only adjacencies among the $y_i$ are the cycle edges.

For one exterior selection with no chosen cycle chord, select three spokes forming a vertex cover of the cycle. With at least one chosen chord, give both its end spokes bit zero and alternate along the other four chords, using two spokes. If all chords are chosen, use zero spokes. Use the same choices in both comparisons of the pair. At least one selection has a chosen chord by coverage. If only one does, it covers all five, so the three selections use at most six spokes before doubling. Otherwise they use at most $3+2+2=7$. This costs at most fourteen copies in the six comparisons.

There are at most two extra crossings. Any conflict of such a crossing with a cycle spoke is type A and involves only one cycle spoke. Assign that extra crossing the complement of the active chord bit, independently of the cycle spoke. If both extra crossings have such a conflict, they cannot conflict with one another. Indeed, sharing the same exterior endpoint would give a triangle of conflicts, while sharing the same active endpoint $u$ would force a four-clique on $u,v$ and the two adjacent exterior endpoints. If just one has a conflict with a cycle spoke, give the other the opposite bit when needed. If neither does, opposite bits always suffice. In all cases the extra crossings can be made complementary within each comparison pair.

On restriction, keep the old cycle-spoke choices. For every surviving extra crossing that originally conflicted with a cycle spoke, impose its complement-of-chord rule if that conflict survives. The same argument still gives complementary assignments for the surviving extras. Thus the restricted pair costs exactly the old number of copies on the surviving edges, regardless of the new active bits. The six original comparisons cost at most $14+3(m-5)<3m$.
