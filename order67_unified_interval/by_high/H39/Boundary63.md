# Strengthening to 63 edges outside the prescription

Under the hypotheses of [Boundary62.md](Boundary62.md), a failed blue prescription satisfies

    e(F) ≥ 63 + e(F[X]).

Here F is K₄-free, X induces a triangle-free graph, and either F has at most 23 vertices with at most 13 prescribed positions or X has at most nine positions with arbitrary order. This computer-assisted argument is outside Lean. It uses the same two imported catalogues and is required for the [126-edge exclusion](Lower/README.md).

Run `python3 -B Boundary63.py PATH_TO_SEEDS` in this directory with assertions enabled. As in the previous checker the first argument can also be a directory containing the seeds, and a second argument optionally specifies the path to `residual11_exc.txt`. The script first imports and runs the previous checker, then runs the additional tests below. The input hashes, seed theory, W census, star conditions and rules for matching and colouring are identical.

## Reducing to eleven or twelve positions

Use the same minimisation keeping every edge inside X. Suppose at most 62 edges meet its complement W. As before, w≤15. For the arbitrary-order branch at w=15 there are at most four crossings. Discard all positions of X with no crossing edge. They could always be restored with blue incident edges since X is triangle-free. This leaves at most nineteen vertices. When w≤14 the original bound of nine prescribed positions already gives order at most 23. Move positions and minimise again exactly as in Boundary62. We reach w≥11, every W vertex sees an edge of X, and 5w≤62.

For w=11 replace the degree budget by 62+e(W). The search through all 1,001 exceptional W graphs gives 3,679 graph/light masks, 5,981 degree cases and **29,488 verified colourings**. The verification includes the universal slot rule for repeated contacts. Every surviving assignment is thus colourable.

## Twelve outside positions

Write a vertex's type as (a,b), where a is its degree minus eight and b is its number of X contacts minus two. Both are nonnegative. Its internal W degree is 6+a−b. Summing a+b over W gives twice the number of edges meeting W minus 120. Hence the sum is 0, 2 or 4. Enumerate all 40 type multisets by partitioning this sum into nonzero pairs and padding with zero pairs. Fix the vertices in decreasing order of type.

Enumerate the upper triangle of the W adjacency matrix in row order, meeting the internal degrees exactly. A later vertex needing all remaining incidences must be selected in the current row. If two earlier common neighbours on a proposed edge are adjacent, that edge is impossible by K₄-freeness. A light centre has at most five light neighbours by the seed check. Moreover any pair of adjacent lights has at most one common light. This is the all-light diamond exclusion of `critical_transfer/round3/Path19.md` with only W stars restored. These restrictions can be tested even on partial rows since further edges cannot repair a violation.

For each completed row with at most one neighbour still among the future rows, the graph on all its W neighbours is fixed. A vertex of total degree eight or nine must have a signature occurring in the same seed table as in Boundary62. Higher degrees receive no such test. The search leaves no matrix.

To justify the symmetry tests, choose the lexicographically greatest adjacency matrix among permutations preserving types, reading rows and columns from position zero. If consecutive future vertices of the same type have identical earlier incidences, putting an edge only at the later one in the current row is impossible by transposing them. For consecutive completed rows of the same type ignore their own two columns. At the first difference the earlier row must have the one. If the difference lies in an earlier column the corresponding earlier matrix row already decides the transposition in this direction. Otherwise the earlier of the two completed rows decides it. These tests retain at least one representative.
