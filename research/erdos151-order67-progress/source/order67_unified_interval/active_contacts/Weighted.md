# Simultaneous deletion costs at pure vertices

Assume every deletion of exactly j active vertices permits a good colouring, as in [Deletion.md](Deletion.md). Here 24 ≤ a ≤ 34 and 1 ≤ j ≤ 11. Write E₀ for any even lower bound on E, for instance 14. The following loss strengthens the exact row at the same deletion size. It requires no agreement among colourings.

For a pure vertex y of degree b with p neighbours in A put n = a−p and use the [pure deficit budget](Coefficients.md) β = budget(a,b,p). For b ≤ 9 take β = 2a. Define

    G = E₀ + 8p + 2 max(0,2n−β),
    M = max(0,4a + E₀/2 − 12p).

When j = 1 and p > 0, **subtract** the following amount from the exact coefficient at y, leaving the required row sum nonnegative.

    2 [(2(T₁₂(66−b)−T₁₂(65−b)) − 18)n + G].

When p = 0 there is no charge. For example a = 25, b = 12, p = 2, E₀ = 14 give β = 25, G = 72 and charge 420. The general formula below also applies to pure degrees six through nine. Mixed vertices and active vertices retain their original coefficients.

## Slack in both comparisons

Give each bare edge weight two and each marked edge weight one. Write w for weighted degree and W for its total before deletion. For each j-subset T of A, choose any good colouring on its complement. In either comparison graph with m edges, degree function d and order 67−j, the slack at a surviving vertex y is

    m − Σ_{z adjacent to y} d(z) − T₁₂(66−j−d(y)) ≥ 0.

This follows from the independent neighbourhood and the independence bound twelve after deleting the closed neighbourhood. Write s(y,T) for the sum of the two slacks. Summing the degree terms counts the sum of the squares of the degrees. Consequently the negative sum of the two f values in [Deletion.md](Deletion.md) over surviving vertices equals twice the sum of s(y,T). Replacing the two f values by their minimum φ at the residual width can only increase this negative sum. Thus the exact row, which sums the negative φ values over T, pays at least twice every simultaneous lower bound on the total of these slacks.

Fix a pure y and its independent neighbourhood N. In both comparisons y has exactly the same neighbours N outside T. Set V = T ∖ N, u = |V|, and let m(V) be the total original edge weight induced on V. Write w(x,N) for the sum of edge weights from x to N. Then

    s(y,T) = W/2 − Σ_{z in N} w(z)
             − Σ_{x in V} (w(x)−w(x,N)) + m(V) − 2T₁₂(66−b−u).     (1)

Indeed the two edge counts total W/2 minus the sum of deleted widths plus the weight induced on T. The sum of both neighbourhood degree terms is the original sum over N minus widths in T ∩ N and minus the weight between T and N ∖ T. Independence of N gives (1) after cancellation. In particular the slack is an integer determined by V alone. Neither the choice of colouring nor which j−u neighbours were deleted enters it.

## Averaging by the number outside N

For x in A, 18−w(x) ≥ k(x)−8. Every critical edge from A ∩ N ends in A ∖ N. Adding these incidences to the width savings outside N counts at least E+8p. The bare edges from A ∖ N to N number at least max(0,2n−β) by the reverse contact deficit. Hence

    Σ_{x in A ∖ N} (18−w(x)+w(x,N)) ≥ G.

Also R has 4a+E/2 edges, and each of the p active neighbours of y has a bare edge and thus k ≤ 12. At least M units of edge weight remain in A ∖ N.

The least possible u is v = max(0,j−p). Every u-subset of A ∖ N for v ≤ u ≤ j can be completed to a j-set T. Let μ(u) be the mean of (1) over these u-subsets. In particular μ(v) ≥ 0. The linear term in (1) samples each vertex with frequency u/n, and the edge term samples each edge with frequency u(u−1)/(n(n−1)). Subtract the mean at v. The common constant cancels, and both frequency differences are nonnegative. Therefore μ(u) ≥ μ(u)−μ(v) ≥ L(u), with

    L(u) = 2[T₁₂(66−b−v)−T₁₂(66−b−u)]
           − 18(u−v) + (u−v)G/n + [u(u−1)−v(v−1)]M/[n(n−1)].

Sum first over distinct V. Their integer slacks total at least the ceiling of C(n,u)L(u) and at least zero. Each is repeated exactly C(p,j−u) times. Thus the full charge to subtract at y is

    2 Σ_{u=v+1}^j C(p,j−u) max(0, ceil(C(n,u)L(u))).

This proves the singleton expression and the general row. The same bare incidence can inform this row and the separate contact inequality because each bounds a different sum. No charge from a different deletion size is added to this one.

## Replay

In [weighted_cost.py](weighted_cost.py), `weighted(a,j,d,b,k,p,q,target,E=14)` replaces the exact coefficient and `weighted_tag(a,j,tag,E=14)` handles the system column tags, including auxiliary columns. The argument E denotes E₀. Run `python3 -B weighted_cost.py` to compare against direct vertex and pair inclusion counts with rational subtraction of the base mean. The replay checks 15,840 charge entries for 1 ≤ j ≤ a−23 and E₀ in {14,20,32,54}, of which 13,728 are positive. The checks concern arithmetic only. The graph argument above is outside Lean.
