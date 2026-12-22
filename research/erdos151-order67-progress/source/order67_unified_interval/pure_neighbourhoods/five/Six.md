# Six mutually independent large pure roots

**Theorem.** Let a triangle-free graph on P have maximum degree at most 13 and assign each vertex a weight in {10,11,12,13}. Put n = |P| and X = Σ(weight − 9). If

    18 ≤ n ≤ 43,     X ≥ max(67, n + 29),

then some independent six have weight at least 66 in total. The weights need not equal the internal degrees. The threshold 66 is sharp for these hypotheses alone, as shown by an empty graph on 34 vertices of weight 11.

**Application.** In the reduced obstruction take P to be the vertices of bare degree at least ten and their weights to be their ambient bare degrees. Purity makes G[P] triangle-free. The stated inputs follow from the [integrated lower bounds](../../active_contacts/Intersection.md) n ≥ 18 and X ≥ max(67,H+29), since n ≤ H ≤ 43. No information on the number of elevens, critical incidence, or contact losses is required. These are six roots in the reduced graph. Every nonempty subfamily T has ambient-safe cap 13−|T| in its common nonneighbours outside T. This gives 63 simultaneous residuals, including one of cap seven. The heaviest five of the six have combined degree at least 55.

## Elementary Ramsey inputs

In triangle-free graphs the orders 1,3,6,9,14,18 suffice for independent sets of sizes 1 through 6. The first two are immediate. For six vertices, a vertex has three neighbours or at least three nonneighbours. For nine vertices, a degree at least four or at most two suffices by the preceding bounds, and regular degree three is impossible by parity. For fourteen, take five neighbours or at least nine nonneighbours.

Here is a self-contained check of the last bound. Assume 18 vertices and no independent six. Each degree is four or five. For a degree-four vertex x its 13 nonneighbours induce a graph with independence number at most four, hence regular degree four by the nine-vertex bound. At most 13 edges join this graph to the four neighbours of x. As these neighbours are independent, they send at least 12 edges, plus one per degree-five neighbour. Thus at least three neighbours of x have degree four. Two such neighbours are nonadjacent and share x. This is impossible since in the graph on the 13 nonneighbours of either of them the other must still have degree four.

Hence the graph is 5-regular. Each vertex has 12 nonneighbours inducing a graph of independence number at most four, with degrees three or four. Consequently nonadjacent pairs have one or two common neighbours. Fix a root 0 and number its neighbours 1 through 5. The other 12 vertices have one or two neighbours among these five anchors, with 20 incidences in total. Eight vertices therefore have double labels and four single labels. Double labels are distinct since an anchor pair already shares 0. Up to permutation, the two omitted pairs are disjoint or meet in one point. Each omitted pair contributes one singleton of each of its two types by degree five at the anchors.

In [Six.py](Six.py), `regular_case` enumerates the possible full neighbourhoods of each of these 12 vertices. Additional neighbours have disjoint labels. For every nonadjacent anchor the number of common neighbours must be one or two. The search chooses a full neighbourhood and filters every other domain by symmetry of adjacency and by common-neighbour counts, zero for adjacent pairs and one or two otherwise. Neither case even admits a full assignment.

## Packing the heaviest vertices

Assume there is no qualifying six. Let F be the weight-13 vertices, f = |F|, N(x) the neighbourhood inside P and dₓ = |N(x)|. For nonadjacent x,y in F,

    |N(x) ∪ N(y)| ≥ n − 10.                                        (1)

Indeed nine common nonneighbours outside the pair supply an independent four and the two thirteens supply the required bonus of six above weight ten. Also any vertex with at least two neighbours in F has degree at most five, since its neighbourhood is independent. Finally F has independence number at most five.

* If n ≥ 37 then f ≤ 2 by (1) and triangle-freeness.
* If n ≥ 21 then all degree-at-most-five vertices of F form a clique by (1). Thus at most two vertices have degree at least two within F, and any two such vertices are adjacent. In particular F is a forest, hence bipartite and f ≤ 10.
* If n ≥ 24 then f = 10 is also impossible. Both colour classes of F would have size five. There is a perfect matching by Hall's theorem, since any deficient subset of one side and the opposite vertices outside its neighbourhood would be independent of size at least six. At most one edge lies outside the matching, since both endpoints of each such edge have degree at least two within F. For five disjoint edges, any vertex outside F extends to an independent six by taking one nonneighbour on each edge. With one extra edge, F consists of a four-vertex path and three disjoint edges. Choose a vertex outside F missing a specified leaf of the path, possible since n−10 ≥ 14. This vertex also misses at least one of the two path vertices furthest from that leaf, as they are adjacent. Choose the leaf, that nonneighbour and one nonneighbour on each of the other three edges.
* For n ≥ 29 any vertex of F with two neighbours in F must see all other vertices of F by (1), since 5+13 < n−10. For n ≥ 34 an independent triple in F is impossible. Its neighbourhood union has size at least 3(n−10)−39 by adding (1) for all pairs, subtracting the three degrees and retaining a nonnegative triple intersection. This exceeds n−3. If f ≥ 4, a vertex seeing all of F except itself would give an independent triple, so F has maximum degree at most one. It must then contain an edge xy and a third vertex z missing both endpoints. Since N(x) and N(y) are disjoint, the union of the three neighbourhoods has size at least 2(n−10)−13 > n, again impossible.
* For the remaining n ≥ 29, f ≥ 7 the graph F has maximum degree at most one. A vertex seeing all other members of F would have degree at least six. Write e for the number of F edges, d = Σ_{x∈F} dₓ, and rᵥ = |N(v) ∩ F|. Then

      Σ_{v∈P∖F} binom(rᵥ,2)
          ≤ (36−n)(binom(f,2)−e) − (f−2)(13f−d).                 (2)

  Count common neighbours of unordered pairs in F. Adjacent pairs contribute zero. Each nonadjacent pair contributes at most (36−n)−(13−dₓ)−(13−dᵧ) by (1), and each vertex occurs in at least f−2 such pairs. The left side is bounded below by distributing d−2e incidences as evenly as possible over n−f vertices by discrete convexity. The checker tries all e from zero to ⌊f/2⌋ and d from 2e through 13f.

## Weighted recurrence and replay

Assign bonus weight minus ten. A histogram p records counts of bonuses 0 through 3. The predicate `force(p,k,t)` certifies an independent k-set of bonus at least t in **every** triangle-free graph with these counts and maximum degree at most 13. False means only that the test did not certify it. The property is preserved by adding vertices or increasing bonuses, since the degree cap is uniform.

First take the R heaviest vertices, where R is the Ramsey upper bound for k. Test whether even the lightest k of those R have enough bonus. Otherwise choose a vertex of bonus w, remove it and condition on its neighbours. If there are fewer than k neighbours, deleting the k−1 heaviest remaining vertices gives a lower bound on the sorted residual bonuses. Otherwise enumerate the k heaviest neighbours. Their sum must be below t because the neighbourhood is independent. After removing these k, at most 13−k other neighbours can be removed, each at most as heavy as the lightest of the k. Again remove the heaviest eligible ones. In either case the real nonneighbours contain a subset with sorted bonuses at least those tested. If all tested residuals force k−1 vertices of bonus at least t−w, adjoin the chosen vertex. This proves the recurrence by induction.

Run `python3 Six.py` in this directory. The two Ramsey checks visit 7 and 8 partial assignments. Of 135,161 histograms meeting the numerical hypotheses, 31,403 pass the packing tests. The recurrence certifies all 31,403 at k = t = 6. This verifies the selection theorem conditional only on its stated hypotheses. It does not certify the earlier population inputs or exclude a host.
