# A joint marked boundary for inactive lows and mixed highs

## Scope and transfer

Assume a reduced K₄-free graph of maximum degree 13 with **no nonempty partial signing** giving both signs in every triangle that it touches. See [the signing reduction](../../integration/MiddleAudit.md). In a subset S of n positive marked-degree vertices with at most r ≤ 8 vertices of marked degree above seven, write c for the marked cut and P for the sum of their marked degrees in the host. For n ≤ 42, [Peeling.py](Peeling.py) gives

    c + P ≥ floor(n,r,c),                 2c + 2⌊n²/3⌋ ≥ floor(n,r,c).

Here `floor` denotes the Python function. The second inequality uses P = c + twice the number of internal marked edges, then the K₄-free Turán bound. The first holds also with an **upper** bound on c as third argument while retaining the actual c on the left.

At reduced H = 34 use S equal to all inactive lows and mixed highs, with n = r + m and r = 33 − a. Diameter two gives total degree at least six, hence all these lows have positive marked degree. Every mixed high has marked degree at most seven. With t the sum of inactive deficits from five bare neighbours and sI their total degree slack, use

    c = D − e − u,     P = 8r + t − sI + 5m5 + 6m6 + 7m7.

These are marked costs. In particular the deficit and the mixed profile have to be the **same** as in the other tests. Each true combination has to pass, and a coarse record can be discarded only after all combinations fail. No restriction is imposed on the shape of the active witnesses. The same implication holds at H = 35 with r = 32 − a.

Even allowing r = 8 irrespective of n gives the following necessary costs. The second row uses only this computation and may be weaker than a separate cut theorem at large n.

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| c at least | 5 | 9 | 12 | 15 | 17 | 18 | 19 | 19 | 17 | 16 | 14 | 11 | 8 |

For example at a = 25 and H = 34, c ≤ 15 forces m ≥ 3. At c ≤ 13 it forces m ≥ 4. No claim about graph existence follows when a cost passes.

## Minimal families

Use the [peeling argument](../closure43/Peeling.md) with high-degree positions allowed. Sign all marked edges incident with S. The constraints requiring both signs in each triangle meeting S are inconsistent. Choose an inclusion-minimal inconsistent family and let T be the positions of S in this family. For x in T work in its **family link** Lₓ, using just those triangles of the family through x. Let h be its order, j the number of positions outside S and d = h − j the internal degree. These variables are local to this proof. The graph on T formed by the internal family edges is connected because disjoint components have disjoint variables. If k = |T| > 1 every d is positive.

Each family variable occurs at least twice, since otherwise the lone constraint could be satisfied by a choice opposite to another signed edge. Thus each link has minimum degree two. It is triangle-free and nonbipartite. Indeed after solving the constraints away from x by minimality, a bipartition would supply opposite spoke signs on each link edge. If exactly one edge remains uncut, it must be entirely outside S. Otherwise choose the polarity making the two spokes opposite its already assigned sign, assigning an unused edge arbitrarily if necessary. In particular h ≥ 5. The independence number in a link is at most h − 3, since with only two complementary positions their induced graph is edgeless or an edge, both allowing a bipartition. When j ≤ 1 this improves to h − 4. On three complementary positions, zero or one edge would leave at most one uncut. A two-edge path makes the link bipartite since each independent position sees only one side of the path.

Call positions of order 5–7 light, the others heavy. These names concern the family links alone. An internal position z at x has a shared exterior triangle if it has a link neighbour outside S. The function `verify_small` checks the following exhaustive facts.

* A light position has h+j ≥ 10, except at h = 7, j = 2. In this **exception** y the exterior positions p,p′ are adjacent. There is a unique internal position x with no shared exterior triangle. It sees all four other internal positions Z. Each z in Z sees just x and one of p,p′ in the link of y. Say y points to x.
* At any other light position a lack of shared exterior triangle occurs only at h = 7, j = 4, and then at a unique internal position.

The enumeration uses [mixed_rank.py](../closure43/mixed_rank.py). Start from an induced shortest odd cycle, then add the other vertices in any order by arbitrary independent earlier neighbourhoods. This covers all links. Enumerate every subset outside S containing all endpoints of all possible sole uncut edges. There are 1, 20, 1,281 such placements after the minimum degree test, counting repetitions.

## The exceptional seven needs a link of order at least nine

Delete the constraints through y and solve the rest. Write s for the proposed sign of xy. Give yp and yp′ opposite signs. For z in the quartet Z let p(z) be its designated exterior neighbour at y. The two constraints for yz can be met unless

    xz = s,       yp(z) = zp(z) = −s

in sign notation. Each z can thus forbid at most one of the four choices of s and the polarity at p. To block all choices, **every** xz must be opposite zp(z), and exactly two xz signs must be positive. This holds for every solution after deleting y.

In the link at x besides y and Z there are hₓ − 5 positions U. The quartet is independent and y sees just Z. If U has no edge the link is bipartite. Suppose |U| ≤ 3. With two edges in U it is a path. A bipartition on U permits assigning each xz the opposite sign to the side it sees, with free choice if it sees neither. Both polarities work, contradicting the prescribed xz signs. With a single edge it must be outside S, since separating Z from all other positions leaves it as sole uncut. Thus the U spokes at its ends have opposite signs.

In the latter case each z sees at most two positions in U. In our solution after deleting y, at least one such position v must force xz by having xv and vz of the same sign. Otherwise xz could change freely. Reverse all U spokes. Their single edge is still satisfied, and at most one neighbour per z now forces xz. Solve independently at the four positions. Whenever no neighbour now forces xz, choose its sign changed. If none can change, every z has two U neighbours, one forcing before and the other after, with identical required sign for xz. This requires the original signs to the two U neighbours of each z to be opposite. But those two neighbours are necessarily an isolated position of U and one end of the sole edge. Both ends occur by minimum link degree two. They have opposite spoke signs and cannot both be opposite the isolated position. This proves hₓ ≥ 9.

## Restoring several exceptions with the same centre

For a fixed x take **all** exceptions Y pointing to x. In the internal family graph, an edge yy′ between them belongs to exactly two triangles, one with x and the other with a shared exterior position p. This follows by reading the two links at the peripheral positions y′ and y. There are no other family constraints involving both.

Take a connected component of this graph on Y, delete all constraints through it and solve the remainder. At each y of degree b in the component, retain as options the sign of xy together with the polarity at its exterior pair. The 4 − b other positions of its quartet exclude at most 4 − b options in total, so at least b remain. An internal edge yy′ excludes just the combinations

    xy = xy′ = −yp = −y′p.

Indeed only in this case does neither sign for yy′ work. Each neighbour thus excludes at most one option after its own choice is made. Moreover only two options at each end can ever conflict on this edge.

If any position has a remaining option free on one incident edge, choose it first. Root a spanning tree containing that edge at the other end. Choose all other vertices in decreasing depth order, skipping the already assigned position. Each nonroot still has its parent unassigned, and the root has the free edge. Every choice therefore exists, and the remaining spokes and edges extend independently. This contradiction proves maximum degree two, and at degree two both edges must use the same exterior position since otherwise their possible conflict domains are disjoint. An even cycle component also extends by alternating the signs of xy, choosing either of the two surviving options as required.

Write u for |Y| and d for the internal degree at x. If u is positive then **u ≤ d − 4**. An isolated exception has four other neighbours inside the internal part of the link at x. For adjacent exceptions each needs at least two neighbours outside Y in that part, and these two sets are disjoint by triangle-freeness. At equality each such edge has both ends of degree two in Y, with complementary two-subsets of the same four remaining positions as their other neighbours. Each nontrivial component would be an even cycle, already excluded.

Hence at equality all exceptions are independent in this link and have exactly the same quartet. This is impossible for jₓ ≤ 2. Indeed the quartet is independent and the link at x is bipartite unless there are two exterior positions with an edge between them. Remove the constraints through all Y and solve the rest. Reassign the two exterior spokes of x oppositely. Each quartet member sees at most one such exterior position in the link, so the four corresponding x spokes can be assigned independently. At a chosen quartet member at least one polarity leaves the spoke free. We can therefore arrange that the four signs are not balanced. This is the same quartet at every exception and excludes the four-option blockage at them all. They restore simultaneously, a contradiction.

## Exact counting for a block

Let q count heavy positions and l = k − q light ones. The local variable u above counts exceptions pointing at each heavy x. If j = 0 then all d internal neighbours lack a shared exterior triangle. If j = 1 at most h − 3 have one, improved to four at h = 8 by the link independence bound. At most q − 1 neighbours are heavy. Every other unshared position is an exception pointing to x or a light position with h = 7, j = 4 charged uniquely at x. The function `heavy` computes the necessary number z of these charges. Write U,Z for the sums of u,z. In particular U + Z ≤ l.

The dynamic programme in `prices` adds q heavy rows. At fixed total internal degree D there, U,Z and minimum j truncated at two, denoted M, it keeps the least heavy sum of h+j. The light contribution is at least 10l − U + Z. A lower bound at least 10k is covered by a default option. This also covers q = 0 and k ≤ 5 by the link results and d ≤ k − 1. For M < 2 some heavy x has j = M and at least 8 − M − l heavy neighbours. Each has internal degree at most k − 4 + M. Indeed the two neighbour sets intersect in at least the sum of their degrees minus k. These common neighbours are independent in the ambient graph by K₄-freeness and belong to the link positions of x. Apply its independence bound.

For L the internal degree sum on light positions use

    5U + 3Z + (l − U − Z) ≤ L ≤ 4l + U − Z,
    D + L ≤ 2⌊k²/3⌋,      D + L even.

One more bound couples both sides. If there are exceptions let a be the maximum number of heavy positions among their four peripheral positions. These a form an independent set in the heavy graph. For n′ = q − a choose a member of this independent set with maximum degree t. The heavy edges are at most

    a t + ⌊t²/4⌋ + t(n′ − t) + ⌊(n′ − t)²/3⌋.

Here its t neighbours are triangle-free. Intersect with the usual Turán bound, using just that bound if a = 0. Each exception has at least 4 − a light neighbours, hence twice the number of light-light edges is at least U(4 − a). Since D − L is twice the difference of the two internal edge counts, `bound` maximises the resulting upper bound over a. It is valid also at U = 0.

Round the resulting lower bound W on the sum of h+j up to even, since h+j = d+2j. The actual sum of j is at least (W − D − L)/2, so the implemented integer lower bound is max(0,⌈(W−D−Lmax)/2⌉). Independently use J ≥ W/2 − ⌊k²/3⌋ as a necessary demand on the actual sum of j. Every actual block is represented by an option with both W and J at most its actual totals. Minimising W at fixed indices is valid since it can only lower the required J and increase the following cut allowance.

## From a block to the whole set

With n positions remaining remove T from S, retaining all ambient edge labels and degree parameters for the inequalities. Denote the marked cut of the remaining set by c′, and let Pₜ be the marked host degree sum on T. Each incidence leaving the old S contributes twice to Pₜ + c − c′ and each internal edge of T contributes twice. Thus

    Pₜ + c − c′ ≥ W,    c ≥ J,    c′ − c ≤ k(n−k) − J.

If i positions in T have marked degree above seven, then q ≤ i ≤ min(k,r) and Pₜ ≤ 7k + 6i. Use either upper bound for the growth in c and recurse on n−k, r−i. The lower bounds W telescope to a lower bound on P+c. The test against twice the new cut allowance plus twice the Turán bound is necessary for every suffix. A cut allowance of 600 exceeds 13·42. The value 1000 is a cap on the lower bound, also used for an empty search. Here P+c ≤ 2(7n+6r) ≤ 684, so a bound of 1000 certifies failure.

## Dense marked graphs inside S

After the block calculation, the checker also tests P ≤ 7n + 6r and a stronger cap on the number of marked edges inside S. Write G for this marked graph, T(n) = ⌊n²/3⌋ and f = T(n) − |E(G)|. Use the classical K₄-free Turán theorem including its equality case. The **whole marked link** at a positive position is nonbipartite by the signing argument on that one star. If its internal link in G is bipartite, at least one external marked neighbour is therefore necessary. If the internal link is complete bipartite, at least two are necessary. Indeed adjoining one position to a complete bipartite graph while preserving triangle-freeness leaves a bipartite graph. An edgeless internal link has the same implication.

For n ≥ 9 and f ≤ 1 the graph is tripartite. For n ≥ 11 and f = 2 it is tripartite with just one possible exception at n = 11. Here is a proof covering the required n ≤ 42. Induct on n, deleting a minimum-degree vertex v with degree d. The smaller deficit is

    T(n−1) − (T(n) − f − d).

Use T(n) − f − T(n−1) ≤ d ≤ ⌊2(T(n) − f)/n⌋. The smaller deficit is zero, or one at order at least nine, or two at order at least twelve. In particular the potential exception at eleven never occurs as an input. The equality case of Turán handles zero. For the other two cases use the induction hypothesis and let A ≤ B ≤ C be the three class sizes. Let b be the number of omitted edges across classes. These are positive class sizes since a bipartite graph would have at most ⌊(n−1)²/4⌋ edges.

If v sees at most two classes, it can be added to a missed class. If it sees all three, every triple in its neighbourhood using the three classes contains an omission. Thus b ≥ 1. For neighbour counts a₁ ≤ a₂ ≤ a₃ in these classes, counting triples gives a₁a₂a₃ ≤ ba₃. Hence d ≤ C + 1 + b because b ≤ 2. The elementary loops in `verify_dense` check the degree ranges, deficits and class sizes. The only possible case has n = 11, d = 6, classes 3,3,4 and one omission. The six neighbours must be the four in the largest class and exactly the two endpoints of the omission. The resulting graph is the join of an independent four and K₃,₃ with an edge subdivided. Each of the seven vertices in the latter has a complete bipartite internal link, so c ≥ 14.

In a tripartite case each internal link is bipartite. It is complete bipartite unless an edge was omitted across the other two parts. With f = 0 this gives c ≥ 2n. With f = 1 there are at least n − ⌈n/3⌉ unaffected positions. With f = 2 at least ⌊n/3⌋ are unaffected, also checked over the sizes in `verify_dense`. Thus c ≥ 2n − ⌈n/3⌉ and c ≥ n + ⌊n/3⌋ respectively. The latter includes the eleven-position exception.

There is a further improvement when n = 8, f = 0 or n = 9, f = 1 with an omitted edge. In both cases G is contained in a balanced complete tripartite graph, with maximum degree at most six and at most three common neighbours per adjacent pair. This applies to every family on every subset of S. Its exceptional seven needs four common positions, impossible. Every heavy position has d ≤ 6 so also h+j ≥ 10. Summing the block inequalities now gives 2(c+|E(G)|) ≥ 10n. At n = 8 this requires c ≥ 19. At n = 9 with one omission it requires c ≥ 19 as well, while a complete tripartite graph at n = 9 requires c ≥ 18. These implications give `dense_cap` and apply also to all recursive suffixes.

## Replay

Run from `order67_unified_interval` with assertions enabled.

```sh
python3 -B inactive_recurrence/round5/Peeling.py
```

The output lists n, the least cut passing the block and dense graph tests with r = 8 and the lower bounds at cuts 12, 13, 14, 15, 20, 22. The local link checks and dynamic programme use exact integers. These graph arguments and computations are outside Lean. They impose necessary conditions without constructing the host.
