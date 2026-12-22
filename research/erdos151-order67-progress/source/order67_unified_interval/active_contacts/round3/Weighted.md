# Exterior contact weights on 25 active vertices

Let A be the support of the critical union in the order-67 host, with |A| = 25. Write e for twice the number of **ambient marked** edges inside A minus 200, B for the number of ambient bare edges inside A, and u for the sum of the total degree shortfalls from thirteen on A. For each exterior position y let k(y) count all its neighbours in A, of either label. Put

    K = Σ k(y) = 125 − e − 2B − u,
    C = Σ min(k(y),4),     R = K − C = Σ (k(y)−4)₊.

Under the imported hypotheses below, **e ≤ 22**. More precisely the weighted test gives

| B | Minimum C in the test | Consequence |
|---:|---:|---|
| 0 | 104 | e + u + R ≤ 21 |
| 1 | 102 | e + u + R ≤ 21 |
| 2 | 98 | e + u + R ≤ 23 |

The separate restoration inequality handles all larger B. The bound applies to E as well, since the critical union uses a subset of the ambient marked edges inside A. In particular it applies at H = 42, where the [minimum witness order](../../critical_transfer/RoundTwo.md) forces all 25 lows to be active. The result concerns the noncolourable branch.

## Comparison and imported floors

Assume the ambient graph is K₄-free with no safe fourteen, where safety excludes ambient bare edges and triangles. Every neighbourhood is safe, giving maximum degree thirteen. We use the established minimum internal marked degree eight on A. The exterior admits a good two-colouring of its inherited marked edges since otherwise it would contain an edge-minimal noncolourable witness disjoint from the union support. More generally the same calculation applies to a 25-set with internal marked minimum degree eight and such a colouring whenever the restoration and local bounds cited below apply.

Take as comparison graph F on the exterior all inherited bare edges and the marked edges of one colour. A triangle of F would be an ambient triangle, hence all three edges would be marked and of the chosen colour. This contradicts goodness. Every independent set of F is safe, because any triangle on it would have an edge of that colour, and all ambient bare edges are present in F. Also the F-degree of y is at most 13−k(y). None of these arguments requires pure exterior vertices or independent sets in F to be independent in the ambient graph.

Use [Prices, equation (2)](../../inactive_recurrence/closure43/Prices.md) with the 42-position exterior and the historical [private-group inputs](../../inactive_recurrence/Coverage.md). Its row at t = 607 gives

    607(e+2B) + 397u ≤ 17807 + 200B.

The ambient coverage bound Z=e+2B≤30 is imported from [Interface](../../inactive_recurrence/Interface.md). For e≥24 equation (2) already excludes B≥4. At B=3 recheck the t=665 row of [Prices](../../inactive_recurrence/closure43/Prices.md) with g=λ=0. Its remaining local terms are unchanged. The j=1 case also follows from j=0 since isolated contacts allow exactly the same exchanges, and the marked singleton cost is nonnegative. The checker calls the original integer verifier on the modified vector. As the support has minimum internal **marked** degree eight, each end of a bare edge has at most four exterior contacts. This is essential for the 8B allowance. By [EightThree](../../inactive_recurrence/closure43/EightThree.md) at least 15 exterior vertices have k≥3. This yields

    665(e+2B) + 455u + 58·15 ≤ 25·715 + 42·55 + 200B.

At B=3, e≥24 this would give 20820≤20785. Thus only B=0,1,2 remain to check. Use the following weight floors on **every** safe exterior set, in particular on every independent set in F.

| Size | B=0 | B=1 | B=2 | Source |
|---:|---:|---:|---:|---|
| 5 | 7 | 6 | 6 | [Caps](../../pure_neighbourhoods/five/Caps.md) and [Nineteen](../../pure_neighbourhoods/five/Nineteen.md) |
| 6 | 12 | 11 | 11 | [SixRestore](SixRestore.md), Caps and [TwoBare](TwoBare.md) |
| 7 | 15 | 15 | 14 | [RestoreSeven](RestoreSeven.md) |
| 8 | 18 | 18 | 17 | [RestoreOne](../../inactive_recurrence/closure43/RestoreOne.md) and [Eight](Eight.md) |

For five, the missed positions have safe cap eight. With no bare pairs there are at most 18. With at most two there are at most 19, since from 20 positions one could delete two and leave a bare-free 18-set, forbidden by the two-extra-vertices theorem in Caps. For six the missed positions have safe cap seven and at most 14 vertices by the stated extensions. For eight at weight 18 and B=0, RestoreOne gives eighteen distinct positions reached, all through bare contacts.

## Ruling out equality in larger independent sets

Restrict to positions with k ≤ 3. For an independent set of size t ≥ 8 the total weight is at least 3t−6. Indeed, if more than eight members have positive deficit 3−k, any eight of them violate the weight floor. Otherwise choose eight containing every positive deficit and sum their deficits to obtain at most six.

Suppose B = 0, t ≥ 10 and the weight equals 3t−6. There are at most six positive deficits. Any two specified members can therefore be included in an eight-set containing every positive deficit. Each such eight has weight 18. The equality case above implies that all the contacts of the t members are bare and their sets of positions in A are pairwise disjoint.

Choose two members of weight three, available since at least t−6 have that weight. Remove those two labels and adjoin their six active contacts. Each group of three is independent by bareness of its spokes, so the two groups together induce a bipartite graph. There are no internal bare edges in A. The six positions have no adjacency to any retained label by disjointness. The resulting set is safe and has size t+4 ≥ 14, a contradiction. This is the additional equality test in `permits`. It imposes no strict inequality at t = 9 or when B = 1.

## Exact recursion

[Weighted.cpp](Weighted.cpp) uses an induced subgraph of F on a population p of weights zero through three. Its vertices all avoid a fixed independent set of size s and weight w, meaning that they are outside the set and have no F-edge to it. The fixed set also uses only weights zero through three. The initial population contains all positions of weight at most three with s = w = 0. Positions of larger weight enter the outer calculation at cost four.

1. Test the weight floor on the fixed set. For each j with s+j ≤ 8 use the Ramsey upper bounds 1, 3, 6, 9, 14, 18, 23, 28 for R(3,j), in order, as in the [independent-family tests](../../pure_neighbourhoods/five/Weight.md). If there are enough vertices, the cheapest R(3,j) contain an independent j-set. The j most expensive in this prefix give an upper bound on its weight. Added to w this must reach the floor at s+j. Also test the induced subpopulation obtained by removing all threes.
2. At each occupied weight i enumerate the four neighbour counts h of a root of weight i in the population. These neighbours are independent by triangle-freeness. They extend the fixed set, so their number is at most 13−s. It is also at most 13−i by the degree bound. Test the fixed set with each cheapest prefix of the neighbours up to size eight, and apply the strict test above to the full extension. These are joint costs on the same neighbours.
3. Subtract the root and its neighbours from p. All counts must remain nonnegative. The residual population avoids the fixed set enlarged by the root, so apply the recursion at s+1,w+i. At s = 8 only the floor is required. Removing threes at fixed s strictly decreases the population whenever used.
4. If a row for i has a neighbour of weight j, some surviving j-row must see weight i and its counts added to the i-row must fit componentwise in p. Adjacent vertices in a triangle-free graph have disjoint open neighbourhoods. Remove unsupported rows repeatedly. Every actual row has its actual partners throughout.
5. In every subset of the weight classes having total size m, sum the least available internal degrees times their class sizes. This is at most twice the internal edge count, at most floor(m²/2) by Mantel.
6. Every occupied weight needs a surviving neighbour row. For each proper nonempty subset of the four classes, sum on its side the least crossing degree available per root, multiplied by the class populations. This is at most the corresponding sum of the largest crossing degrees on the complementary side. Both bound the same number of F-edges. The 14 masks give both directions for every split.

All rejection steps hold for any realisation by induction on the remaining recursion depth and, at fixed depth, population size. The different row extrema may come from incompatible assignments. A passing profile gives only a necessary condition.

## Replay and minimum profiles

Run with C++17 and assertions enabled. Use separate processes for the three values of B.

```bash
g++ -O3 -std=c++17 Weighted.cpp -o /tmp/order67-weighted
/tmp/order67-weighted 0 104
/tmp/order67-weighted 1 102
/tmp/order67-weighted 2 98
```

At most thirteen positions have weight at most one, since fourteen force an independent five of weight at most five. At most 27 have weight at most two, since 28 force an independent eight of weight at most sixteen. At B≤1 the seven floor limits that population to 22 by R(3,7) ≤ 23. The checker applies this stronger restriction inside the recursion. The lines beginning with `H` list the clipped cost and five class sizes. The numeric lines below each header give the root weight and four neighbour counts passing the recursive nonneighbour check, before the top-level partner and cut filters. This deliberate superset is used in pricing. At the minima the weighted test retains the following histograms.

| B | C | 0 | 1 | 2 | 3 | ≥4 |
|---:|---:|---:|---:|---:|---:|
| 0 | 104 | 0 | 0 | 22 | 20 | 0 |
| 0 | 104 | 0 | 6 | 10 | 26 | 0 |
| 1 | 102 | 0 | 2 | 20 | 20 | 0 |
| 1 | 102 | 0 | 4 | 16 | 22 | 0 |
| 1 | 102 | 0 | 5 | 14 | 23 | 0 |
| 1 | 102 | 0 | 6 | 12 | 24 | 0 |
| 1 | 102 | 0 | 7 | 10 | 25 | 0 |
| 1 | 102 | 0 | 8 | 8 | 26 | 0 |
| 1 | 102 | 0 | 9 | 6 | 27 | 0 |
| 1 | 102 | 0 | 10 | 4 | 28 | 0 |
| 1 | 102 | 0 | 11 | 2 | 29 | 0 |
| 2 | 98 | 0 | 6 | 16 | 20 | 0 |
| 2 | 98 | 0 | 7 | 14 | 21 | 0 |
| 2 | 98 | 0 | 8 | 12 | 22 | 0 |
| 2 | 98 | 0 | 9 | 10 | 23 | 0 |
| 2 | 98 | 0 | 10 | 8 | 24 | 0 |
| 2 | 98 | 0 | 11 | 6 | 25 | 0 |

The degree sum gives K by subtracting the internal degree sum 200+e+2B from 325−u. Substituting C = K−R proves the bounds in the opening table. The recursion and its arithmetic establish these projected minima conditional on the graph inputs. They do not establish a graph attaining either minimum.
