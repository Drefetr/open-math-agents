# Order 67 at 46 highs — exclusion of 93 internal low edges

## Result and scope

Under the hypotheses and core inputs of the accompanying [94-edge argument](../order67_forty_six_exclude94/Order67Exclude94.md), the internal low edge count satisfies **88 ≤ m ≤ 92**. At m = 92, the cut E is 87, 88 or 89. The proof uses a finite enumeration and does not resolve the whole 46-high case.

Lean checks the arithmetic implications in Order67Exclude93.lean. The graph-to-counting steps and the completeness of the Ramsey graph catalogues are mathematical inputs outside Lean. ContactBound.cpp checks the new finite inequalities. All data required for the checks are included.

## 1. Inputs from the previous argument

Let G be K₄-free of order 67 with no safe fourteen-set, 46 highs and noncolourable marked graph. A bare edge lies in no triangle, a marked edge in at least one. A safe set has no ambient bare edge or triangle. Highs have bare degree at least six. Write L for the 21 lows, B for the highs, and F for the triangle-free comparison graph on B whose independent sets are safe. Use the existing critical core on L of minimum degree eight and at least 88 edges. Ambient degrees are at most 13. Low degrees within L lie in {8,9,10,11} with counts a,b,f,g respectively.

At a low root v, let S be its d low neighbours and w the sum of their high degrees. Let c count highs touching S and s count those with exactly one contact, marked. At each anchor u in S select a maximum ambient independent subset of the marked singles there. Let j be the total selected and W their union with the unreached highs. Write q = c−j, h = 13−d and n = |W| = 46−q. The private group Pᵤ consists of highs whose only contact with S is a bare edge at u. Each group is independent and has size at most min(5,h+1). Put P = Σ |Pᵤ|.

The previous proof gives, for every subset I of anchors,

    α(F[W ∪ ⋃_{u∈I} Pᵤ]) ≤ h+|I|.                              (1)

It also gives, for X = w+c−s/5,

    2c ≤ w+P+s,     max(2q,3q−P) ≤ X ≤ 2w.                    (2)

We retain the same corrected coverage. Let T = Σ w, C = Σ(c−s/5), E the low–high edge count and z = 273−2m−E ≥ 0. The previous walk and coverage bounds give

    T ≤ 40a+36b+30f+22g−8z,     C ≤ 7E+138+2g.                 (3)

## 2. A degree constraint shared by all the groups

Fix x in W, with degree d₀(x) in F[W]. Let bᵤ(x) count its F-neighbours in Pᵤ. By triangle-freeness these neighbours and its neighbours in W form an independent set. Apply (1) choosing exactly the anchors with bᵤ(x) ≥ 2. This proves

    Σᵤ max(0,bᵤ(x)−1) ≤ h−d₀(x).                              (4)

The choice of I can be made independently at every x. In particular repeated copies of a pattern consume the same allowance repeatedly.

Define H = Σᵤ max(0, |Pᵤ|−3), so P ≤ 3d+H. The new computations give the following bounds.

| d | q | n | Graphs | Conclusion |
|---|---|---|---|---|
| 9 | 34 | 12 | 12 | P ≤ 28 |
| 9 | 36 | 10 | 313 | H ≤ 7, hence P ≤ 34 |
| 10 | 40 | 6 | 15 | H ≤ 4, hence P ≤ 34 |
| 10 | 41 | 5 | 9 | H ≤ 9, hence P ≤ 39 |

### Finite verification

Use the complete lists of triangle-free graphs with independence number at most h from [McKay's catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html). The checker reads the four graph6 files, verifies their counts and tests the graph conditions. Catalogue completeness is an external dependency.

As in the previous proof, enumerate a possible size-r group as a multiset of independent neighbourhood masks in W. Bound old degrees by h+1 and new degrees below by n+r−R(3,h+1) using (1) for a single group. For each nonempty subset A of that group require |A|+α(W outside all its masks) ≤ h+1. For two groups allow all cross edges with disjoint masks. For any two nonempty subsets with no allowed edge between them, their total size plus the independence number outside their masks must be at most h+2. This is a necessary pairwise test.

At order 12 the previous result allows at most two fours and no five. The checker finds that no compatible pair of fours has a three compatible with both. If there are two fours, the total is therefore at most 8+7·2. Otherwise it is at most 4+8·3 = 28.

For the other orders the checker searches for a violation of the H bound, retaining only size-four and size-five groups. Their weights are one and two. They are selected in nonincreasing pattern index order with repetitions allowed whenever the pair test permits. Any violating family contains a prefix reaching the target. Every prefix must satisfy (4) and all pair tests. The checker also sums the available allowances in (4). If the smallest floor of total allowance used per unit of weight is p, a further weight k requires at least pk units. This only prunes impossible branches.

**Forced edges.** Pairwise compatibility need not ensure that the cross edges can coexist in a triangle-free graph. For any nonempty subsets A and B in two different groups, if

    |A|+|B|+α(W outside the masks of A and B) > h+2,

there must be an edge between A and B by (1). An edge is impossible if its endpoints share a neighbour in W or have a common neighbour along already forced edges. If no candidate remains, reject. If exactly one remains, it is forced. Reject a forced triangle and repeat until there is no change. Every deduction holds in any realisation, so exhausting all candidate prefixes by these necessary conditions suffices. The search never needs the converse. In particular the order-10 case includes patterns that pass the pairwise test but fail when these implications are imposed.

## 3. Two bounds at each root

Combine the new rows with the previous private-group bounds. Each entry below is an upper bound on P. The last column follows just from X ≥ 2q.

| d | Bounds indexed by q | Range where 2q suffices for the stated X minimum |
|---|---|---|
| 8 | 29 → 25, 30 → 28 | q ≥ 31 |
| 9 | 33 → 18, 34 → 28, 35 → 31, 36 → 34 | q ≥ 37 |
| 10 | 38 → 31, 39 → 32, 40 → 34, 41 → 39 | q ≥ 42 |
| 11 | 41 → 22, all other q → 33 | q ≥ 47 |

For the degree-eleven row at q = 41, W has five vertices and independence number at most two, hence is a five-cycle. Each degree is at most two, and three nonneighbours would contain an independent pair. Adding an independent private triple would give a triangle-free graph of order eight with independence number at most three. Its degrees are at most three and at least two by R(3,3) = 6. The triple requires six edges to the cycle, which can accept only five. Thus every group has size at most two.

The key remaining case is d = 10 and q = 38. Let r count anchors with five marked singles. A group of at most four marked singles contributes at most twice the number selected there, since the ambient link is triangle-free. A group of five contributes at most one more. Hence s ≤ 2j+r. Those r anchors have no private contacts because each anchor has at most five high neighbours. At order eight, the earlier computation allows at most one private four and no five. Consequently P ≤ 3(10−r)+1. From 2c ≤ w+P+s and c = 38+j,

    w ≥ 76+2j−(31−3r)−(2j+r) = 45+2r.

This is the extra cost of attaining low corrected coverage at degree ten. Applying (2) now gives

| d | X at least | 3X+w at least |
|---|---|---|
| 8 | 62 | 217 |
| 9 | 74 | 259 |
| 10 | 83 | 294 |
| 11 | 93 | 326 |

Indeed for degree ten the q = 38 case gives 3·83+45 = 294. All other degree-ten cases give X ≥ 84 and w ≥ 42. For the remaining degrees use the integral bound w ≥ ⌈X/2⌉ at the stated minimum.

## 4. The contradiction

Suppose m = 93. The degree equations give b = 24−2a+g and f = a−3−2g. Equation (3) gives

    T ≤ 774−2a−2g−8z,      C ≤ 747+2g−7z.

Summing the X column and using Σ X = T+C gives

    1527−3a+g ≤ 1521−2a−15z,
    a ≥ 6+g+15z.

Summing the second column of costs gives Σ(3X+w) = 4T+3C and hence

    5334−7a−3g ≤ 5337−8a−2g−53z,
    a ≤ 3+g−53z.

This would require 3+68z ≤ 0. Since z ≥ 0, the contradiction excludes every cut at m = 93. No assumption of equality in any coverage bound was used.

For m = 92 substitute b = 26−2a+g and f = a−5−2g in the same inequalities. The Lean theorem bound checks the resulting restriction z ≤ 2, hence 87 ≤ E ≤ 89.

## Reproduction

From this folder run the following commands. OpenMP is optional. The output columns give the order, the zero-based catalogue index and the status. Compare after sorting because parallel output can arrive in any order.

    g++ -O3 -std=c++17 -fopenmp ContactBound.cpp -o check
    OMP_NUM_THREADS=6 ./check > replay.txt
    sort -nk1,1 -nk2,2 replay.txt > sorted.txt
    cmp results.txt sorted.txt
    lean Order67Exclude93.lean

Lean 4.33.1 with Std suffices. For the earlier checks see the accompanying 94-edge folder. Neither a complete upstream Lean proof nor a solution of the full 46-high case is claimed.
