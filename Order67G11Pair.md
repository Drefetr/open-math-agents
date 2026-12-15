# Triangle-free comparisons after two vertex deletions

For a triangle-free graph on n vertices with E edges and independence number at most s, write dᵢ for the degree of vertex i. Let T(s,n) be a proved lower bound for E. The [base rows](Order67G11TriangleTwelveCoverage.lean) include T(13,67) = 326. They are lower bounds and need not be attained.

[Pair.weight_bound](Order67G11PairBound.lean) uses two successive deletions of closed neighbourhoods. For a vertex x, put R = V ∖ ({x} ∪ N(x)), q = |R| and D = ∑_{z ∈ N(x)} d_z. Since N(x) is independent, the induced graph on R has E−D edges and independence number at most s−1. Hence

```text
D + T(s−1,q) ≤ E.
```

For y in R let c(x,y) count common neighbours of x and y. The degree of y within R is r_y = d_y − c(x,y). Applying the same inequality within R and summing over y gives

```text
∑_{y ∈ R} (r_y² + T(s−2,q−1−r_y)) ≤ q(E−D).
```

The square arises because vertex y contributes its degree r_y once for each of its r_y neighbours. The [graph proof](Order67G11PairGraph.lean) also counts length-two walks from x. In particular ∑_{y ∈ R} c(x,y) = ∑_{z ∈ N(x)} (d_z−1).

## From the inequalities to certificates

A [certificate](Order67G11PairPrices.lean) has integer coefficients indexed by the root degree. The multipliers of the two inequalities are nonnegative. Four signed multipliers use identities for the sizes of N(x) and R, common neighbours and the degree sum away from x. The [combination](Order67G11PairBalance.lean) bounds a scaled vertex weight plus charges on oriented pairs by an affine function of the degree. Charges may be negative in one direction. Their sum in the two directions is checked to be nonnegative for each possible edge and for each possible nonedge with its common-neighbour count.

On summing, the affine functions contribute n times the intercept plus 2E times the slope. A strict integer budget gives an upper bound on the total weight. Only degrees permitted by the first deletion are needed. [Pair.bound_of_priced](Order67G11PairResults.lean) supplies both predecessor rows from the proved graph bounds.

Two constant-weight tests exclude 29 edges at (s,n) = (7,20) and 71 edges at (8,29). Together with the previous bounds they imply **at least 30 and 72 edges**, respectively.

## Nonlinear degree weights

At s = 13 the [lookup theorem](Order67G11PairLimits.lean) gives simultaneous upper bounds on the sums of three weights. Each is zero below degree 10.

| Weight | 10 | 11 | 12 | 13 | Largest increment |
| --- | ---: | ---: | ---: | ---: | ---: |
| odd | 1 | 3 | 5 | 7 | 2 |
| square | 1 | 4 | 9 | 14 | 5 |
| triangle | 1 | 3 | 6 | 9 | 3 |

For example, at order 67 an odd-weight sum of at least 84 requires at least 328 edges. A square-weight sum of at least 151 requires at least 329. At order 66 an odd-weight sum of at least 62 requires at least 314. These [implications](Order67G11PairLower.lean) use the full range of smaller edge counts.

For an application to an original graph G, keep every high vertex in the retained domain. Each comparison graph contains every surviving bare edge. A removed low vertex v can decrease the sum over high vertices by at most the largest increment times its actual number of high bare neighbours. The [loss estimate](Order67G11PairLoss.lean) and [reindexing proof](Order67G11PairCompare.lean) use the labels in G throughout. [Pair.leaf_fits](Order67G11PairLeaf.lean) obtains one edge count E meeting all the bounds and the width estimate for the smaller of the two recoloured comparisons.

## Exact replay

Run `python -B Order67G11PairVerify.py` from the repository root. It reconstructs the initial 89 certificates' local inequalities using integers, checks the expected keys and matches the generated Lean tables. The tables have separate kernel proofs by `decide +kernel`. No solver or external numerical bound is a hypothesis of the Lean results. These bounds on comparison graphs alone do not establish an additional high-vertex cutoff.
