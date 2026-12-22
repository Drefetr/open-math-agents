# Order 67 at 46 highs — a joint private-group bound excludes 94 internal edges

## Result

Under the critical-core hypotheses below, put m = e(G[L]), E = e(L,B), z = 273−2m−E and g = the number of lows of internal degree eleven. Then

    42m + 15z + 2g ≤ 3939.

In particular **88 ≤ m ≤ 93**. At m = 93 we have E ∈ {85,86,87}. The proof handles marked contacts, strict loss and every allocation of the unused degree allowance. It does not assume saturation, a degree-ten cap or any particular exceptional multiplicity. It leaves the full 46-high case open.

This is a mathematical proof with finite catalogue computations. Order67Exclude94.lean checks numerical implications. The graph reductions and catalogue completeness remain external to Lean.

## 1. Setup

Let G be K₄-free of order 67 with no safe fourteen-set and with noncolourable marked graph. A bare edge belongs to no triangle. All other edges are marked. Safety excludes both ambient triangles and ambient bare edges. A good red/blue edge colouring avoids monochromatic triangles. Let B be the 46 vertices with bare degree at least six and L the other 21.

Use the existing order-67 inputs that an edge-minimal noncolourable marked core has at least 21 active vertices, all low, minimum active degree at least eight and at least 88 edges. Its support is L. The marked subgraph on B has a good colouring, since otherwise it contains a forbidden core supported on B. Take F on B to consist of ambient bare edges and one colour of this colouring. F is triangle-free and its independent sets are safe in G. Every ambient neighbourhood is safe by K₄-freeness and the definition of bare, so all degrees are at most 13.

For a low u, write N(u) for its low neighbourhood, d(u) for its size and t(u) for its number of high neighbours. Thus 8 ≤ d(u) ≤ 13 and t(u) ≤ 13−d(u) ≤ 5.

## 2. One quantity that handles both sources of slack

At a low root v set S = N(v), d = |S| and w = Σ over u in S of t(u). Let c count highs touching S and s count those with exactly one contact, marked. For u in S let Pᵤ consist of highs having exactly one contact with S, a bare edge to u. Each Pᵤ is ambient independent. Put P = Σ |Pᵤ|. Counting multiple contacts gives

    P + w + s ≥ 2c.

Group the s marked singles by their unique anchor. Select a maximum ambient independent subset in each group. A group has at most five members, is triangle-free in its anchor's link and hence admits an independent subset of at least two fifths of its size. Write j for the total selected. Let W contain the selected highs and the unreached ones, q = c−j and h = 13−d. Then

    |W| = 46−q,     5j ≥ 2s.

For any set I of anchors, an F-independent subset of W together with the available private groups (that is, an independent subset of their union) can be appended to S without I. No private high from an anchor in I touches a remaining anchor. The selected marked singles have at most one contact each, marked, and those sharing an anchor are ambient independent. Thus no mixed triangle or bare edge can arise. Consequently

    α(F[W ∪ ⋃_{u∈I} Pᵤ]) ≤ h+|I|.                              (1)

In particular |Pᵤ| ≤ 14−d, and using I empty and the triangle Ramsey numbers 18,14,9,6,3,1 gives q ≥ 29,33,38,41,44,46 at d = 8 through 13 respectively.

Use the combined quantity X = w+c−s/5. The contact count gives

    X ≥ 3q−P + 3j−6s/5 ≥ 3q−P.                                (2)

Also X ≥ 2q since w ≥ c and j ≥ s/5. The corrected coverage is deliberately counted together with walks here. In particular any increase in s has already been paid for through the selection of j.

For d = 12, (2) gives X ≥ 132−24 = 108 while X ≤ 5d+46 = 106. For d = 13 it gives X ≥ 138−13 = 125 while X ≤ 111. Hence d ≤ 11.

## 3. Joint private groups

These bounds on P follow from (1). The old rows are implemented in Order67PrivateGroups.py, copied from the 95-edge argument. The new rows are implemented in JointGroups.cpp.

| d | q | Order of W | Upper bound on P | Check |
|---|---|---|---|---|
| 8 | 29 | 17 | 25 | old |
| 8 | 30 | 16 | 28 | new |
| 9 | 33 | 13 | 18 | old |
| 9 | 34 | 12 | 29 | old |
| 9 | 35 | 11 | 31 | new |
| 10 | 38 | 8 | 31 | old |
| 10 | 39 | 7 | 32 | new |
| 11 | any | any | 33 | each group has size at most three |

The old rows respectively give at most one four and no five, no three, at most two fours and no five, and at most one four with no five possible by size. Every group has at most five members from t(u) ≤ 5.

For the new rows let H = Σ max(0, |Pᵤ|−3). Then P ≤ 3d+H. The exhaustive upper bounds for H are 4, 4 and 2 at orders 16, 11 and 7 respectively. In particular a group of five at order 11 is entirely consistent with the proof.

### Reproducible finite argument

Use the complete [McKay Ramsey graph lists](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) for triangle-free graphs of order n = 46−q with independence number at most h. Use all graphs, including nonmaximal ones. The new graph6 lists are included uncompressed. The old lists are embedded in the Python script.

For each base graph enumerate a private group of size r by a multiset of independent neighbourhood masks in W. Repetitions are allowed. In the one-group extension (1) gives independence number at most h+1. Triangle-freeness gives degree at most h+1. The nonneighbours of each vertex have independence number at most h, giving minimum degree n+r−R(3,h+1). Impose the minimum on each new vertex and the maximum on old vertices. For every nonempty subset A of the group require

    |A| + α(W outside the union of the masks of A) ≤ h+1.

For a singleton this holds automatically. The other subsets are checked as their last vertex is inserted. This procedure cannot discard a feasible group.

Two patterns can coexist only if their most densely linked permissible extension has independence number at most h+2. Add all cross edges between vertices with disjoint masks. No other cross edge is possible by triangle-freeness. Adding all these edges preserves triangle-freeness because each group is independent. To check the extension, test every pair of nonempty subsets A,B of the two groups such that every mask in A intersects every mask in B. Require

    |A| + |B| + α(W outside all their masks) ≤ h+2.

This is precisely the condition on mixed independent sets. Single-group subsets have already passed. Any simultaneous family must be pairwise compatible. The converse is unnecessary.

At each new order the checker rules out repeated identical four-patterns and any pair of five-patterns including repetitions. A five at order seven is impossible since h+1 = 4. Search the compatibility graph of four-patterns for its maximum clique, and for each feasible five-pattern add two to the maximum clique size on the four-patterns compatible with it. Take the maximum of these bounds. If there is no four, a five is impossible by restriction. The resulting distribution of upper bounds on H is as follows.

| n | graphs | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|---|
| 7 | 9 | 4 | 3 | 2 | 0 | 0 |
| 11 | 105 | 12 | 27 | 50 | 15 | 1 |
| 16 | 2576 | 341 | 1076 | 948 | 197 | 14 |

By (2) and X ≥ 2q these rows give X ≥ 62,72,80,90 for d = 8,9,10,11 respectively. For example at degree eight the bounds are 87−25, 90−28, and at least 2·31 thereafter. At degree nine they are 99−18, 102−29, 105−31, and at least 2·36 thereafter. At degree ten use 114−31, 117−32, then 2·40. At degree eleven use 123−33.

## 4. High-side bound allowing degree eleven

For a high y write k for its low degree, cᵧ for the number of roots at which it touches S and sᵧ for the number at which it is a marked single. Let tᵧ be one if k = 1 and the unique low neighbour has degree eleven in L, zero otherwise. We claim

    cᵧ−sᵧ/5 ≤ 7k+3+tᵧ.

For k = 0,1 this follows directly, and k ≥ 3 follows from cᵧ ≤ 21. For k = 2 let the low neighbours be i and l. If adjacent, both edges to y are marked and sᵧ = 2cᵧ−d(i)−d(l) ≥ 2cᵧ−22. Hence corrected coverage is at most (3·21+22)/5 = 17.

If i and l are nonadjacent and cᵧ ≥ 18, the intersection of their low neighbourhoods has size at most 22−18 = 4. It is triangle-free, thus bipartite since an odd cycle would have length at least five. Assign one independent part to each neighbourhood and keep the exclusive parts on their own sides. Add l to the i side and i to the l side. Each added vertex sees only its assigned independent common part. This gives disjoint triangle-free classes covering cᵧ+2 ≥ 20 lows.

For completeness, such classes contradict noncolourability. Take the leftover low as pivot, removing one from a class if necessary. Colour its core edges red. Colour crossing edges red except between two neighbours of the pivot. Colour all others blue. No red triangle exists. A blue triangle would have two crossing edges and force all its vertices adjacent to the pivot, contradicting K₄-freeness.

Summing gives Σ(c−s/5) ≤ 7E+138+2g, since each degree-eleven low has at most two high neighbours.

## 5. Summation

Let a,b,f,g count the four internal degrees in increasing order. The walk sum equals Σ d(u)t(u), bounded by 40a+36b+30f+22g−8z. The unused allowances sum to z and each costs at least eight walks. Therefore

    62a+72b+80f+90g ≤ 40a+36b+30f+22g−8z + 7E+138+2g.

Substitute E = 5a+4b+3f+2g−z. This gives

    −13a+8b+29f+52g+15z ≤ 138.

Using a+b+f+g = 21 and 8a+9b+10f+11g = 2m gives 42m+15z+2g ≤ 3939. At 94 edges the first term alone is 3948. At 93 we have 15z+2g ≤ 33, so z ≤ 2 and E = 87−z.

## Replay

Run from the extracted folder with Python 3.10+, a C++17 compiler supporting the GCC bit builtins and Lean 4.33.1. OpenMP is optional. The C++ output records order, zero-based graph index and the computed upper bound on H.

    python3 Order67PrivateGroups.py
    g++ -O3 -std=c++17 -fopenmp JointGroups.cpp -o joint
    OMP_NUM_THREADS=7 ./joint > replay.txt
    cmp results.txt replay.txt
    lean Order67Exclude94.lean

The older Python output is in prior-results.txt. The Lean proofs use Std. The input graph classifications, graph constructions, partition argument and counting identities still need a formal bridge to the upstream theorem.
