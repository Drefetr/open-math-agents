# Embedded critical cores have at least 24 vertices

**Claim.** Let G be a K₄-free graph on 67 vertices with no safe fourteen-set and at least 24 highs. Every edge-minimal noncolourable subgraph Q of its marked graph has at least 24 vertices after discarding isolates. In particular this holds throughout 30 ≤ H ≤ 43. This is a transfer of the computer-assisted proofs on [the research branch at 3522d2c6](https://github.com/Drefetr/open-math-agents/tree/3522d2c62954c00784c784c22082b97e2debf394). It concerns cores embedded in this host.

## Exterior comparison

All labels are inherited from G. Bare edges lie in no triangle, marked edges in at least one. Safe sets contain no bare edge or triangle. A high has at least six bare neighbours. A good colouring of marked edges avoids monochromatic triangles. Each open neighbourhood is safe, so Δ(G) ≤ 13. A high has at most seven marked neighbours.

Write C = V(Q) and Y = V(G) ∖ C. The critical link bound gives minimum degree eight in Q, so C consists of original lows. By the critical order bound and the intrinsic order-21 exclusion in `order67_exclude46/Order67Exclude46.md`, |C| ≥ 22. That exclusion uses only Q once its order is fixed. Suppose |C| is 22 or 23. At most 67−H−|C| ≤ 21 original lows lie in Y. In the requested interval the respective maxima are 15 and 14. If the marked graph restricted to Y were noncolourable it would contain another minimal noncolourable subgraph of the original marked graph, needing at least 22 original lows. This is impossible.

Fix a good colouring there. Let F on Y consist of the ambient bare edges and the red marked edges there. It is triangle-free because every ambient triangle uses only marked edges. Its independent sets are safe because every ambient triangle in Y has a red edge. This is the last use of the number of highs. In particular, vertices in Y may participate in other critical cores that intersect C.

## Transport of the ambient estimates

In the 45- and 44-high arguments read the inner class as C and the exterior as Y. Keep Q distinct from G[C]. Every inner vertex has at most five exterior neighbours. For a safe d-set S inside C, count exterior incidences w, exterior vertices reached c, and marked singles s, meaning exterior vertices with a unique contact in S by a marked edge. In each anchor's marked singles choose a maximum ambient independent subset, j chosen in total. Each such group is triangle-free and has size at most five before selection. Thus 5j ≥ 2s and s ≤ 2j+r where r counts groups of size five. Those r anchors have no private group. A private group consists of the exterior vertices whose only contact in S is a bare edge at that anchor. Each is ambient independent.

Write q = c−j, W for the unreached and chosen vertices, and P for total private size. Then |W| = |Y|−q. An F-independent set from W and any i private groups extends safely by the other d−i anchors. Retained private vertices miss the other anchors. A chosen single sees at most one such anchor, by a marked edge, and two chosen singles at the same anchor are nonadjacent. Hence the independence bound is 13−d+i. Applied to F-neighbours of any exterior vertex y, it gives

    deg_W(y) + Σ_groups A max(0,deg_A(y)−1) ≤ 13−d.

The basic inequalities are 2c ≤ w+P+s, w ≥ 2q−P−r and max(2q,3q−P) ≤ X = w+c−s/5 ≤ 2w. These inputs suffice for the private tables in `order67_exclude44/Order67Private44.md`, including the two historical directories under `prior/`. Their index is 46−|W|. No bound from below on exterior bare degree enters. The later group checks use the same independence and degree inequalities, the universal degree cap 13 and triangle-freeness.

## Dependency audit

**Order 22.** For |Y|=45 the table index is q+1. The enlargement cap ten in `order67_exclude45_overlap/Order67Overlap.md` applies to the ambient inner neighbourhood since it contains the core neighbourhood and is triangle-free in Q. At inner degrees 8, 9, 10 the X floors are 59, 71, 80 with w ≥ 41 at a ten. For an exterior vertex with k contacts in C its corrected coverage is at most 7k+4. At k=2 adjacent contacts give two marked edges and coverage at most (3·22+20)/5. Nonadjacent contacts have neighbourhood union at most 18 by enlargement at a ten or the sum of two degrees at most nine. Other k follow from min(10k,22). Thus the 22-active transfer in `order67_exclude44/Order67Exclude44.md` works for every exterior composition here. The excess cap 22 and neighbouring excess cap nine at a ten follow from `order67_exchange45/README.md`. The remaining pivot, overlap, packing and completion checks in `order67_exchange45/Order67Exclude45.md` are internal to Q.

**Order 23.** All paths below are in `order67_exclude44/`. Now |Y|=44 and the table index is q+2.

| Dependency | Why it transfers |
|---|---|
| `Order67Exclude44.md` | For inner degrees 8–11, the bounds on (X,w) are (56,28), (68,34), (77,39), (87,47). Degree 13 fails by P ≤ 13 and w ≤ 65. Degree 12 forces W an F-edge and twelve private pairs. Its endpoints have disjoint F-neighbourhoods of size at least 13, one missed by the root since it has at most one exterior neighbour. The resulting neighbouring weight bounds are 12, 11, 11, 8. The two-round enlargement test uses those bounds and Q, giving Δ(G[C]) ≤ 10. |
| `Order67ChargeEight.md` | Its corrected coverage charge counts actual contacts of each y with the ambient G[C]. The cases k ≤ 1, k = 2, k = 3, k ≥ 4 exhaust all exterior vertices. Adjacent contacts force marked spokes. The disjoint-pair gain uses at most four exterior neighbours of an inner nine. Thus 73A+3f+47z ≤ 1891 for ambient excess A, inner tens f and unused degree z, giving core excess B ≤ A ≤ 24. |
| `Order67TenWalk.md`, `Order67Centres.md`, `Order67FortyOne.md`, `Order67FortyTwo.md`, `Order67WeightEight.md` | The group tests use the inequalities above. A private neighbour of x misses every neighbour of x by bareness. The exchange checks budget extra inner edges from 13 minus core degree and actual exterior degree. The closure of a quad or triple under these exchanges requires no degree minimum in Y. |
| `Order67FinishTen.md` and its residual predecessors | With the transported bounds the remaining link, orientation, row, packing and simultaneous pivot restrictions are on Q. This excludes maximum degree ten. |
| `Order67ElevenSide.md`, `Order67IndependentNine.md`, `Order67CentreBudget.md` | The eleven-set, common-neighbour and centre arguments concern triangle-free sets and edges in Q. |
| `Order67Charge18.md` | Here the anchors are core neighbourhoods, safe even with extra ambient edges. Exterior contacts are still counted in G. The bound y ≤ 4k+8 on corrected coverage uses k ≤ 1, k = 2, k = 3, k ≥ 4. The refinements for the three eights charge only their actual incidences and core overlaps. Summation uses 44 exterior vertices, giving at most 18 nines. This argument directly handles 20 and 22 nines. |
| `Order67Finish44.md` | The final rank and reversed incidence inequalities are internal to Q. For b nines they require 552+3b ≤ 276+18b, impossible for b ≤ 18. |

This excludes both orders. The transfer inherits the existing graph arguments, finite catalogues and computational checks. It adds no assumption of an unrestricted Ramsey lower bound for abstract cores and no new Lean formalisation.

**Deletion consequence.** Retaining inherited labels, any induced remainder with at most 23 original lows has a good colouring of its marked edges. Otherwise an edge-minimal obstruction there would be one in G. Thus deleting any 44−H original lows suffices for 30 ≤ H ≤ 43. The argument imposes no safe-set or order hypothesis on the remainder.

**Replay scope.** For this audit the independent C++ group checks `tenSet.cpp`, `tenWalk.cpp`, `fortyOne.cpp`, `fortyTwo.cpp` and `twelveGroups.cpp` were rebuilt with `g++ -std=c++17 -O3` and assertions enabled. Each output matched its corresponding committed text file byte for byte. The historical catalogues and full residual censuses are imported results.
