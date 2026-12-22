# Order 67 · Weight nine at a core ten

Under the [44-high hypotheses](Order67Exclude44.md), a core ten v with neighbouring weight s = 9 has **at most one neighbouring ten, at most 16 link edges and at most 31 residual edges**. This applies to any ten of weight nine.

## Private groups at 41 incidences

Use the notation and results from [the forty-walk proof](Order67TenWalk.md). We first show that a safe set of ten lows with w = 41 incidences to highs has **at least nine quads**. We strengthen two cases of the private-group check.

* At q = 36, W has eight vertices and a quad cannot coexist with a private triple.
* At q = 39, W has five vertices and at most six quads are possible.

The checks are described below. Since w ≥ 2q−P−r and P ≤ 3(10−r)+k when there are at most k quads, q = 36 would force r = 0 and P = 31 by the earlier one-quad bound. This would require one quad and nine triples. At q = 37 or 38 the earlier walk minimum is 42. At q = 39 the improved six-quad bound gives w ≥ 42+2r. At q = 41 all incidences would be bare singles, exceeding the maximum total of 40. Hence q = 40. Now P ≥ 39−r and P ≤ 4(10−r) give r = 0, P ≥ 39 and at least nine quads.

## How many contacts can be small?

Take S = N_Q(v), the full ambient inner neighbourhood, and R the twelve remaining vertices. We have 40 ≤ w ≤ 50−s = 41. In either case there are at least nine quads. Any quad anchor has core degree at most nine because it has four high neighbours, so at most one ten lies in S.

For u in R let Cᵤ = N_Q(u) ∩ S. It contains an edge by enlargement. As in the [weight-ten proof](Order67Centres.md), if a quad anchor x in Cᵤ meets all its edges, replacing x by u in S and adding the quad produces a safe fourteen-set whenever the low exchange is safe. The quad misses u because ux is an edge and the anchor edges are bare.

If w = 40, every anchor has a quad. The sum of the unused ambient degree capacities at S after accounting for core edges and high neighbours is 50−s−w = 1. In particular no extra ambient edge lies within S, since it would consume two units. At most one u in R can have an ambient edge to S missing from the core. For all other u the exchange at a centre is safe because it introduces no triangle and its incident core edges are marked. These Cᵤ have at least four members, since every triangle-free graph of order at most three with an edge has a centre. Even allowing just two contacts at the exceptional position, the sum is at least 46.

If w = 41, each anchor is saturated, so all ambient low edges touching S are core edges. A contact set of size two would have two centres and is impossible. A contact set of size three must induce a two-edge path with centre at the unique nonquad anchor z. Its leaves belong to the neighbours of z in S. Two such paths at distinct u and u′ cannot share a leaf x. Otherwise u and u′ are nonadjacent in the ambient graph by K₄-freeness at edge xz. Replace x and z by u and u′ in S. They each retain only a single neighbour in the remaining set, by saturation. The exchanged set is safe, and the quad of x misses all its members, giving a safe fourteen-set. Thus the leaf pairs are disjoint. The link degree of z is at most five by the prior codegree bound. There are at most two three-contact positions, again giving a sum of at least 46.

Consequently

    79−2t = Σ |Cᵤ| ≥ 46.

This gives t ≤ 16 and e = 12+B/2+t−9 ≤ 31, using B ≤ 24.

## Finite checks

Use the earlier enumeration of F[W] and quad masks. For eight vertices, generate a triple in the same way as a quad using just three masks. Impose the single-group independence bound four, the two-group bound five with all allowed cross edges, and at each y in W the degree constraint

    d_W(y) + max(0,d_quad(y)−1) + max(0,d_triple(y)−1) ≤ 3.

The three graphs on W yield 0, 2 and 0 individual quad patterns. No pair with a triple survives. The four columns at order eight give order, graph index, quad count and possible pairs.

At order five, try K = 7 quads with the earlier W capacities. For each compatible pair try all allowed cross-edge subsets meeting the same independent-set requirements as in the earlier proof. For each passing choice record the vector of eight charges, one per vertex of the two quads, equal to its number of neighbours in the opposite quad minus one, truncated below at zero. Keep coordinatewise minimal vectors only. Each vertex has capacity three minus its degree into W. Discarding a dominated vector is safe because replacing it by a dominating choice of lower or equal cost can only free capacity. No consistency of edge choices across different pairs is imposed.

First apply the sum of the minimum total costs as before. Then check at each vertex the sum of the separate coordinate minima against its capacity. Finally select an unprocessed pair with fewest remaining fitting vectors, try each fitting vector, subtract its entries and recurse. An actual configuration would allow all pairs to be processed. None does. The eight columns at order five give order, graph index, quad count, compatible pair count, lists meeting W capacities, lists meeting the total bound, lists meeting individual minima and lists allowing a simultaneous choice. The last four columns sum to 11,300, 1,221, 382 and zero respectively.

    g++ -O3 -std=c++17 fortyOne.cpp -o /tmp/fortyOne
    /tmp/fortyOne | cmp fortyOne.txt -

The argument is computer-assisted and has no new Lean formalisation.
