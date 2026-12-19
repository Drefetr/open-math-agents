# Order 67 · A common contact budget for 31 residuals

19 December 2026. Research continuation of the [integrated checkpoint](https://github.com/Drefetr/open-math-agents/tree/99c1335919996baa3dd5d9b40fdd51cc6259b2f1/order67_unified_interval). The arguments below are mathematical deductions with a standalone integer replay. They are not formalised in Lean.

## Scope

Work in the reduced noncolourable host with no safe fourteen-set. Safe means containing no ambient bare edge or triangle. Use A for the active vertices of the critical union R, a for their number, k for R-degree and E for the sum of k−8 on A. Write B for **all** vertices outside A, including inactive lows. We use the integrated existence of five independent pure vertices S outside A of combined degree at least 55. The deductions apply to any such five, without requiring the degree sum. All neighbourhoods below are ambient unless decorated.

For 43 highs use the project's computer-assisted inputs a=24, k≤10 and E in {20,22,24}. For X=67 use E=14 and a in {25,26}. Here X is the sum of positive bare-degree excess above nine. These hypotheses come from the critical transfer, inactive boundary and active contact work. They are not rechecked by the script.

## Exact compression

For a vertex v outside S let J(v) be its neighbours in S. Give each root its own singleton label. For a nonempty subset T of S, the residual Z consists of vertices whose labels miss T. Its ambient-safe cap is s=13−|T|, because every safe subset extends by T. Equivalently, every ambient-safe Y outside S obeys

    |Y| ≤ 8 + |union of J(v) over v in Y|.

To see this, add all untouched roots to Y. Conversely any safe set splits into such a Y and a subset of untouched roots. The condition when every root is touched uses the original cap 13. This exact reformulation alone cannot certify nonexistence without information about Y.

Crucially, for **every** vertex u, even one outside Z, the set N(u) intersect Z is safe. Thus it has size at most s. No residual edge is reclassified.

## A shared active budget

Let P be the active vertices hit by T, p=|P|, and q(y) the number of ambient neighbours of y in A. Summing the preceding inequality over the a active centres, counting only R edges on the active side, gives

    sum over y in B intersect Z of q(y) ≤ C(T)
    C(T) = a(5−|T|) − E + sum over v in P of k(v).

Indeed the active contribution is at least the sum of k(v) on A outside P. The exterior contribution counts **all** contacts into A, even into P. One may strengthen the bound by using the actual internal ambient degrees in place of k everywhere, including the definition of E.

In particular for any nonnegative weights w(T), define f(J) as the sum of w(T) over nonempty T disjoint from J. All constraints use the same population, hence

    sum_A k(v) f(J(v)) + sum_B q(y) f(J(y))
       ≤ a sum_T w(T)(13−|T|).

For equal weights f(J)=2^(5−|J|)−1 and the right side is 323a. Each root contributes 15 times its active degree. This identity also supplies a family of cuts for other weights. In a model retaining the full membership data, simply summing valid individual inequalities cannot be stronger than imposing them simultaneously.

## Recursion on the exterior

The budget holds for **any ambient-safe T contained in B** when the residual excludes T and all ordinary neighbours of T. The proof only uses that its remaining vertices have no edges to T. Every safe set I in the exterior residual can be adjoined to T. Thus

    a |I| ≤ C(T) + sum of k(v) over newly hit active vertices.

For 43 highs this yields 24|I| ≤ C(T)+10 sum_I q. In particular if C≤6 then there are at most two exterior survivors. Otherwise each of three survivors costs at least two contacts by the singleton test. All three must cost exactly two. Some pair is safe because three pairwise bare edges are impossible. For that pair 48≤6+40 fails.

Let U(s,c) upper-bound the number n of remaining exterior vertices given C≤c at 43 highs. A vertex y of exterior residual degree d and active degree q has 0≤q≤7, since it is high. On adding y the new budget is at most c−24+10q. The child has n−1−d exterior survivors, so

    d ≥ max(0,n−1−U(s−1,c−24+10q)),    d ≤ min(s,n−1,13−q).

Discard negative child budgets. Sum the minimum demands on d over n vertices subject to sum q≤c by integer dynamic programming. Their degree sum is at most twice floor(n²/3) by the K₄-free Turán bound. Use U(0,c)=0, the direct c=6 test and the trivial ceiling 43. The script also permits a harmless loose ceiling for c≥24s. The recurrence uses ordinary edges, including marked edges, so no consistency of different colourings is needed.

## Consequences for five roots

Let z count exterior vertices outside S with no neighbour in S. For every v in A, k(v)−|N_R(v) intersect P|≤8. Thus a hit vertex has k≤8+p−1. With p≤2 the total hit degree is at most 18, contradicting E≥20 at H=43. For p≥3 use c=10p−E.

| E at H=43 | z max, p=3 | p=4 | p=5 | p=6 |
|---:|---:|---:|---:|---:|
|20|5|11|17|23|
|22|4|11|17|22|
|24|2|9|15|21|

At p=3, summing the hit-vertex inequalities gives total hit degree at most 24+2e_R(P). If P does not span a triangle the first column improves to 4, 2, 2 respectively. This applies whenever a single pure root hits two members of P. For example E=22, p=3 and z≥3 force P to be a triangle and every root to hit at most one active vertex.

At X=67 the reported active order is 25 or 26 and E=14. Hence p≥2. At p=2 we have C≤4, and every fresh active vertex has k≤8+p=10. Each exterior survivor costs at least ceil((a−4)/10)=3, so z≤1. If z=1, the two hit vertices must be adjacent in R and both have degree nine. Indeed their degree sum must be at least 17. A sum of 17 leaves C=3 and forces at least one unit of unused capacity at the hit vertices, since the sum of their two residual R-degrees is at most 17−2=15. Thus the survivor could cost at most two. A sum of 18 forces both nines and their mutual edge.

## What the tests leave open

Run python Order67Residual31.py with assertions enabled. The final test is an abstract incidence pattern at H=43 and E=24. The 24 active degrees are eight each of 8,9,10. Each root hits a separate ten and eight. Among the other 38 highs give each root three private vertices, every pair one shared vertex and consecutive pairs around a five-cycle one further shared vertex. Eight highs miss all five. Each root has degree eleven. Assign three active contacts to the ten pair vertices and two to every other high, including the roots. The total of 96 matches the active capacity under saturation.

All 31 contact budgets, their summed identity, the scalar survivor bounds and the individual extension prices pass. The smallest budget slack is 18. Hence even arbitrary nonnegative combinations of these **aggregate** inequalities cannot alone exclude this incidence pattern. No exterior graph, critical graph or safe-cap realisation is asserted. This is not a check of all 17,415 integrated states.

The next test should preserve the actual active endpoints. For every T and active v, the exterior survivors adjacent to v must fit within 13−|T|−|N_R(v) outside P| positions. All 31 constraints use the same exterior-to-active adjacency matrix. This is stronger than allowing the contact budget to move between centres separately for each T.

## One matching encodes all 31 local tests

For a fixed centre u form a bipartite graph with S on the left and the positions of N(u) on the right. Join a root to a position if its label contains that root, including the singleton convention for a position itself in S. Add 13−d(u) dummy positions adjacent to all five roots. Hall's inequalities for a nonempty T are exactly

    |N(u) outside Z_T| + 13−d(u) ≥ |T|.

This is equivalent to |N(u) intersect Z_T|≤13−|T|. Thus at every degree-thirteen centre the five roots require five distinct representatives in that one neighbourhood. At a degree-twelve centre at least four require distinct representatives. This provides a direct matching formulation for pruning proposed link rows. A representative can be reused at a different centre, so no global disjointness is assumed.
