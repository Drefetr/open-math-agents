# Order 67 · Exclusion of 44 highs

**Theorem.** Let G be a K₄-free graph on 67 vertices with no safe set of fourteen vertices. If its marked graph has no red/blue edge colouring avoiding monochromatic triangles, then **G has at most 43 highs**.

An edge is bare if it lies in no triangle and marked otherwise. A safe set contains neither a bare edge nor a triangle. A high is a vertex with at least six bare neighbours. This is a computer-assisted proof under the same hypotheses as the [45-high theorem](../order67_exchange45/Order67Exclude45.md). It uses that theorem and the earlier proof series. The [closing Lean file](Order67Closing44.lean) proves the summed contradiction from incidence hypotheses. The graph reductions and finite exhaustions remain outside Lean. The conclusion advances this order-67 reduction only.

## Reducing to a nine

Suppose there are 44 highs. In an edge-minimal noncolourable subgraph Q of the marked graph discard isolated vertices. The [first reduction](Order67Exclude44.md) excludes 22 active vertices and forces all 23 lows active with minimum degree eight, positive total excess and maximum degree at most ten. The [degree-ten proof](Order67FinishTen.md) excludes a ten. It covers the last two residual degrees at the extremal ten by 355,348 representatives, eight after packing. Five fail integer capacity tests. In each of the remaining three a centre exchange always works, across all 1,206 possible rows in total.

Thus every vertex of Q has degree eight or nine. Write a and b for the numbers of eights and nines, respectively, and m for its number of edges. Then a + b = 23, b is even and m = 92 + b/2. Work in Q unless an ambient edge is explicitly mentioned. The link of u is the graph induced by N(u), and t(u) is its number of edges.

Here are the residual results needed for this branch, in dependency order.

1. There is [no triangle-free eleven-set](Order67ElevenSide.md), using the twelve-set exclusion and the eleven- and twelve-position orientation lists.
2. If A is a triangle-free ten-set and a vertex outside A has at most one neighbour outside A, the other twelve vertices outside A span at least 35 edges. The [proof](Order67IndependentNine.md) checks 609,993 inputs, leaving 72 after packing. Of these 68 contain the excluded K₃,₃,₃ and four fail upon restoration. The same proof uses a preliminary count to show that **any nonadjacent pair including a nine has an edge among its common neighbours**.
3. The [coverage argument](Order67Charge18.md) now excludes 20 and 22 nines. It uses only core neighbourhoods as safe sets and allows additional ambient edges. Thus **b ≤ 18**.
4. At every nine v put S = N(v), let s be the number of nines in S and let R be the remaining thirteen vertices outside the closed neighbourhood. Let e be the number of edges of R and r its number of eights. The [centre count](Order67CentreBudget.md) gives
   D(v) = 20 − 2t(v) + s = 74 − 2e − r ≥ 0.
   Only the centre count in that proof is needed. Its subsequent population and profile refinements can be omitted.

The remaining argument gives a contradiction simultaneously for all b ≤ 18.

## Isolated contacts and shared centres

Fix a nine v. For x in R let Cₓ = N(x) ∩ S, cₓ = |Cₓ| and dₓ = |N(x) ∩ R|. Each Cₓ contains an edge. Let kₓ count its centres, the contacts meeting every edge of Cₓ, and iₓ its isolated vertices. We have

    Σ cₓ = 117 − r − 2e = 43 + D(v),
    Σ max(0, 4 − cₓ) ≤ 9,
    Σ max(0, cₓ − 4) ≤ D(v).

The middle bound is the centre count. The last follows by subtraction.

If x,y have a common centre u, then dₓ,dᵧ ≥ 3 because Cₓ minus u and Cᵧ minus u are independent in their respective links. Every independent set in a link leaves at least four positions outside it by the [critical link bound](../order67_exclude46/Order67Exclude46.md). Hence dₓ + dᵧ ≥ e − 29 for e ≤ 35. For e ≥ 36 we also have

    dₓ + dᵧ ≥ 18 − r − cₓ − cᵧ ≥ 10 − r − D(v) = 2e − 64 ≥ e − 29.

If replacing u in S by both x and y preserves triangle-freeness, we obtain a ten-set with v having just one outside neighbour. The other twelve outside vertices span at most e − dₓ − dᵧ + 1 + 6 − 2 ≤ 34 edges, since u has at most six neighbours in R including x,y. This contradicts step 2.

Consequently xy is an edge, and x,y share a contact w other than u. The edge uw is impossible by K₄-freeness. Since u meets every edge of both contact sets, w is isolated in both. No centre serves three positions, as these would form a triangle in its link. Also two shared centres cannot serve the same pair x,y. The two centres would be the endpoints of the only edge of Cₓ, giving a K₄ with x and y.

For each u in S let Zᵤ(v) be the positions at distance at least three from v within the link at u, including unreachable positions. Define Wᵤ(v) = |Zᵤ(v)| − e(Zᵤ(v)). The local check below gives Wᵤ(v) ≥ 0. We claim

    Σ over u in N(v) of Wᵤ(v) ≤ D(v).                         (1)

Indeed x belongs to Zᵤ(v) precisely when u is isolated in Cₓ. Each shared centre produces a distinct edge xy counted in some Z_w(v), by the preceding argument. Thus

    Σ |Zᵤ(v)| = Σ iₓ,       Σ kₓ ≤ 9 + Σ e(Zᵤ(v)).

Also iₓ ≤ cₓ − 4 + kₓ. With two nonisolated vertices Cₓ has two centres, with three it has one by triangle-freeness, and with at least four the bound is immediate. Summing proves (1).

## Reversing the count on edges

At any u let W(u) be the sum of Wᵤ(v) over all its neighbours v of degree nine. By (1),

    Σ over all u of W(u) ≤ Σ over nines v of D(v).

For a nine u let A(u) count neighbours v of degree nine for which uv has exactly two common neighbours. Let B(u) count those also satisfying Wᵤ(v) > 0. Set

    F(u) = B(u) − min(D(u), A(u)).

Count the directed pairs contributing to B at their receiving endpoints v. At most A(v) arrive by the symmetric codegree condition and at most D(v) arrive by (1) and nonnegativity. Therefore **Σ F(u) ≤ 0** over the nines.

For each edge joining an eight to a nine, let p count its common neighbours and j the nines among them. Assign the following integer cost, visible from either endpoint. Let C(u) be the total incident cost.

| p | j = 0 | j = 1 | j = 2 | j = 3 | j = 4 |
|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 0 | | |
| 3 | 4 | 3 | 2 | 2 | |
| 4 | 4 | 4 | 4 | 4 | 2 |

The local check gives

    2t(u) ≤ 12 + C(u) + 2W(u)                       at each eight,
    2t(u) ≤ 30 − C(u) + 2(W(u) − D(u)) + F(u)      at each nine.

Each mixed cost cancels once. Both remaining correction terms have nonpositive sums. Thus 2 Σ t(u) ≤ 12a + 30b.

On the other hand the triangle-edge incidence matrix has full column rank over the reals. A nonzero null vector would give both signs on every triangle meeting its support. Colour those edges by sign and colour the remaining proper subgraph by minimality. This would colour Q. Thus Q contains at least m triangles, so Σ t(u) ≥ 3m. Together,

    552 + 3b = 6m ≤ 2 Σ t(u) ≤ 276 + 18b.

This requires 276 ≤ 15b, impossible at b ≤ 18. At the closest population the bounds are **606 ≤ 2 Σ t(u) ≤ 600**. This excludes exactly 44 highs. The preceding theorem excludes all larger counts.

## Lean boundary

The theorem `Order67Closing44.exclude` takes an integer indicator n for nines, link sizes t, the two allowances D and A, and three directed arrays on the core vertices. Use zero entries off the relevant edges. Take P positive at the eight end of each mixed edge and negative at the nine end. W records Wᵤ(v) at (u,v) when v is a nine. B records one for a positive W entry on a nine–nine edge of codegree two. The theorem sums the local inequalities, transposes W and B, cancels the antisymmetric P and applies the rank and coverage bounds. The arithmetic for the shared-centre exchange and isolated-contact count is in `exchange` and `centre_bound`.

This formalisation assumes the pointwise bounds, the array conditions, the rank lower bound and the population bound. It does not assert those inputs for an arbitrary graph. The graph arguments above and the referenced computations supply them.

## Two checks of the local inequalities

All links are triangle-free, have degrees two through four, and every bipartition leaves at least two edges internal, by criticality and the [edge codegree bound](../order67_exchange45/Order67Exclude45.md). Mark each position by degree eight or nine in Q. At an eight, any position of degree eight in Q has link degree at most three and at most one neighbour marked eight, by the light-edge codegree and light-diamond bounds. At a nine require D ≥ 0. No other marking restrictions are needed.

* directNine.py uses the published link catalogues and checks 537 marked eight-links and 10,712 marked nine-links.
* checkDirectNine.cpp regenerates the links without input files. It prescribes nondecreasing degrees and fills successive upper-triangular rows. Among still unplaced vertices with equal degrees and identical earlier columns, neighbours of the current vertex may be placed first by relabelling. A rejection otherwise therefore loses no isomorphism type. It tests degree feasibility, excludes triangles and checks every bipartition up to swapping its parts. This gives 27 and 511 labellings, with repetitions allowed, and 1,865 and 164,856 markings. The independent calculation encodes eights in the mask and prices by the number of common eights. Both implementations also check the link size facts used in the preliminary count.

The [earlier certificate](Order67CentreSlots.md) independently gives 3,628 < 3,636 for the eighteen-nine population after stronger filtering. None of the marked-triangle or recolouring filters is needed for the shorter certificate above.

## Replay

Run from order67_exclude44 with its sibling proof directories, Bash, GNU utilities, Python 3.10+ and GCC with C++17 and assertions enabled.

    bash replayFinish44.sh --local
    bash replayFinish44.sh

The first command checks the private groups and both implementations of the final inequalities. The second also runs the short final-ten, eleven-set and independent-extension checks from their stored survivors. To regenerate the three respective censuses use the following longer commands. They share some ranges, so the linked proofs also document how to reuse outputs.

    bash replayFinishTen.sh
    bash replayElevenSide.sh
    bash replayIndependentNine.sh

These commands cover the closing stages. Run `bash replayPrivate44.sh` to [regenerate the private-group inputs](Order67Private44.md) used by the initial reduction and the 22-active transfer. Earlier bounds, generators, finite tables and the 22-active case remain dependencies, with their own replays in the [initial proof](Order67Exclude44.md), [ten branch](Order67FinishTen.md) and linked predecessors. Older documents and CSVs describe intermediate necessary conditions. Their historical open profiles have all been excluded.
