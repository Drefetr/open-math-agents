# Mixed stars and the small marked boundary

Use a reduced host. The only hypotheses here are that the graph is K₄-free and admits no nonempty signing of marked edges giving both signs in each touched triangle. Thus the triangle versus marked edge matrix has independent columns, and each component of a marked link is nonbipartite, by signing the support of a kernel vector or alternating on a bipartite component, respectively.

Let S be **any** set of vertices with marked degrees 5,6,7. Write n₅,n₆,n₇ for their counts, n for their sum and c for the number of marked edges leaving S. Then

    17c ≥ 85n₅ + 48n₆ + 20n₇,
    25c ≥ 125n₅ + 93n₆ + 22n₇.

In particular 17c ≥ 20n. There are stronger bounds for small n.

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | ≥12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| c at least | 5 | 9 | 12 | 15 | 16 | 16 | 16 | 16 | 15 | 15 | 14 | ⌈20n/17⌉ |

At 43 highs take S to be the mixed highs. Its cut is exactly the marked active boundary. Hence **eight crossings are impossible**. At five, six or seven there must be a single mixed high, with all its marked neighbours in A. At nine through eleven there must be exactly two mixed highs. At nine they have marked degrees five and six and are adjacent. Indeed the sum of their marked degrees is at least ten, and a single internal edge subtracts two. These are necessary restrictions, with no existence claim.

At 42 highs the same argument applies for active order 25. For active order 24 and one inactive low v of defect δ=6−b(v), use S equal to the mixed highs. For the marked boundary m of A substitute c=m+h(v)−2m_AI in all inequalities. In particular c≤m+7+δ−2m_AI. If h(v)≤7 also apply the tests with v in S and cut exactly m. The crossing correction is an identity, independent of the ranks.

## Two-centre signing

Write Lₓ for the graph on the marked neighbours of x, with all ambient edges there. It is triangle-free. Call a marked neighbour y robust at x if Lₓ−y is nonbipartite.

Take an internal marked edge xy of S. If neither end is robust at the other, sign all spokes except xy at the two centres according to bipartitions of Lₓ−y and Lᵧ−x. If one of the four sign pairs is absent on their common neighbours, flip either bipartition as needed to make the absent pair (++). Then assign xy the positive sign. Every triangle meeting this signing sees both signs, impossible. Thus all four sign pairs must occur for every pair of bipartitions. In particular **at codegree at most three at least one end is robust**.

A link of order h has maximum degree at most h−3 since the neighbours of a position are independent and at degree h−2 or more their complement is independent too. Hence all internal edges have codegree at most four. At codegree four both marked degrees equal seven. In Lₓ the four common positions are independent, and the remaining two positions p,p′ besides y must be adjacent or the link is bipartite. Each common position sees at most one of p,p′. Thus Lₓ−y is bipartite. The same holds at y, with extra positions q,q′. The two pairs of extras are disjoint by definition of common position. No common position may be isolated after deleting y or x, since its sign could be flipped to repeat a sign pair. Therefore each extra sees exactly two of the common positions. The transversal pattern of neighbours at x and y, up to naming, is

    a ↔ (p,q),  b ↔ (p,q′),  d ↔ (p′,q),  f ↔ (p′,q′).

In particular each edge from a common position to either centre has codegree two.

## Three-centre signing

If a also lies in S, then **Lₐ−{x,y} is a five-cycle**. Otherwise it is bipartite, since at most five positions remain. Sign the spokes at a to those positions by a bipartition with ap positive. At x,y sign xp,yq negative and xp′,yq′ positive, then sign their spokes to b,d,f opposite to the respective adjacent extra. None of b,d,f receives (++). Give xy and ya positive signs and xa a negative sign. The triangles through xy are good. The only other triangles through xa and ya are xap and yaq respectively, both good. Triangles with just one of the three centres are good by their bipartitions. This is forbidden. The same argument applies to every common position in S.

Thus in Lₐ the adjacent positions x,y have degree two, and deleting them leaves a five-cycle. The argument requires no assumptions on the degrees of the other leaves.

## Aggregation

At x in S split its marked link L into interior W and exterior E. Write d=|W|, j=|E|, aᵢ=|N_L(i)∩W|, bᵢ=|N_L(i)∩E|. Use the following local expressions, each with nonnegative sum over S.

* Bto (two digits t,o) sums +1 for robust positions and −1 for the others over i in W with link degree t≤3 and aᵢ=o. This selects the same edge at both ends, because o counts common neighbours in S. Use the two-centre signing.
* Q is twice the number of adjacent unordered pairs of positions in W, both of link degree two and leaving a five-cycle on deletion, minus the sum of aᵢ over i in W of link degree four. Each internal edge of codegree four demands one unit at each end for each common neighbour in S. That neighbour supplies two units by the three-centre signing. Distinct demands use distinct pairs at the supplying vertex.
* D equals Σ aᵢ+nd−2d² where the sum is over W. Each i in W has internal degree at most n−d+aᵢ. Sum this bound over all oriented internal edges. Exchanging the two ends gives Σ d² on the left. Likewise Uₜ equals Σ over i in W of ([n−d+aᵢ≥t]−[d≥t]), by counting the ends above a threshold.
* For each integer mask m take Y to consist of the i in W with bit aᵢ set in m, using bit zero as the least significant. Define l as the dimension on j exterior coordinates with opposite values across every edge within E and equal values among the E-neighbours of each i in Y. Put

      Rm = Σ_W aᵢ + 3Σ_W bᵢ − 3d − 6l − 3Σ_Y (bᵢ−1)₊.

  This is the row-difference argument of Rank.md. For the columns incident to S count the triangles with three and two vertices of S with multiplicities 1/3 and 1/2 per incident vertex of S. At every chosen internal edge (same criterion at both ends), retain one reference triangle with an exterior vertex, when available, and subtract it from each other such row. Thus Σ over all vertices of Σ_Y (bᵢ−1)₊/2 rows are replaced by differences. Those differences and the triangles with only one vertex in S have total rank at most Σ(j−l), by projection onto separate crossing blocks. The selected columns have rank Σ(j+d/2). Multiplying the comparison by six proves the assertion.

## Exact local replay

The integer inequalities for the first two bounds, respectively, are

    102j − (510,288,120)ₕ ≥ 41R12 + 24R14 + 7R15 + 48B22 + 24Q,
    600j − (3000,2232,528)ₕ ≥ 256R12 + 212R15 + 420B22 + 180B33 + 111Q.

The subscripts select entries in order h=5,6,7. For fixed n=2,…,11 the entries of SMALL in mixed_rank.py have the form (scale, floor, claim, prices). The local assertion is scale·j ≥ floor plus the priced sum, and claim is ⌈n·floor/scale⌉. Every price is nonnegative. Use d<n. At n=1 the degree lower bound suffices.

Run `python3 -B mixed_rank.py`. It enumerates a chordless shortest odd cycle in each possible order, then extends it one vertex at a time by every independent neighbourhood. All triangle-free nonbipartite links occur under some labelling. Bipartite components are discarded. For robustness after removing a position, a nonbipartite component needs at least five of the remaining at most six positions, so all other components must be isolates. Conversely equality between the number of bipartite components and isolates implies nonbipartiteness since an odd cycle before removal leaves at least one edge. The checker counts 32, 640 and 23,168 placements, including repetitions, before the codegree-four filter, and 32, 640 and 21,088 afterwards. It verifies the two displayed assertions and all the size-dependent rows with integer arithmetic.
