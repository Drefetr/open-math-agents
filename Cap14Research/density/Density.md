# An intrinsic excess-sixteen test for the cap-fourteen band

## Mathematical statement and proof status

Let Q be a finite simple K₄-free graph with no red/blue edge colouring avoiding monochromatic triangles. Require edge minimality for this failure. Count only supported vertices. Write q for their number, d for degree, F for the sum of d−8, T for triangles and M for unordered edges. If q≥27 then F≥16. No external degree bound is needed.

[GeneralWitness16.lean](../../GeneralWitness16.lean) now proves this statement with its own kernel-checked finite data. See [the Lean argument](../README.md#intrinsic-witness-excess) for the differences. The following records the original independent proof using finite computations. It uses the existing order-67 **local** results and a new short verification of the remaining price patterns. The larger Python clause set used in this note is independent of the smaller set checked by Lean. No contact bound, order floor proof, assumption on the host's inactive count, or cap-13 comparison theorem enters. The [order argument](../order/Order27.md) treats q≥27 separately using the ambient host. The abstract statement applies directly to GeneralLower.Minimal with Q.CliqueFree 4. The witness subgraph relation supplies K₄-freeness from the host.

The proof avoids the historical strict triangle inequality, prescription tests through 18 vertices, and masks computed by iterated filtering of designated strings.

## 1. The two local prices

A **light** vertex has degree 8. All other supported vertices are **heavy**. The same definitions work in a minimal prescribed graph H with two edges of a length-two path prescribed one colour, provided all three path vertices are designated heavy regardless of degree. In that case the statements in this section concern only the free vertices. They are intrinsic to the graph being tested. They never recompute an ambient host's bare or marked labels.

Every free vertex has degree at least 8 and its link has no cut leaving at most one edge uncut. Delete the vertex and use minimality, then colour the two classes of spokes in opposite colours. Flip the classes as required by the one uncut edge. Every triangle-free link of order at most seven admits such a cut. The order-67 proofs are in the witness and r13survival directories. The eight-, nine-, and ten-position link catalogues have 7, 61, and 882 matrices respectively. See order67_lean/master/SmallCensus.lean and SmallCensusTen.lean, theorems small_census and ten_census. The verification below takes these catalogues as exhaustive. It checks the matrices individually and an optional independent enumeration produces the same labelled matrices in the same order. These are finite tests of a link, with no bound on the number of ambient vertices.

At an edge of unlike classes put p equal to its codegree and j equal to its number of heavy common neighbours. Thus p≤4 by the light link. For each fee add it at the light vertex and subtract it at the heavy vertex. Edges of like classes carry zero. The signed totals C and C' separately sum to zero.

| p | C fee by j=0,…,p | C' fee by j=0,…,p |
|---|---|---|
| 2 | 70,77,44 | 0,0,1 |
| 3 | 210,170,142,108 | 3,3,2,2 |
| 4 | 276,254,232,194,144 | 0,0,0,0,3 |

The first price is the old TenPrice. The second is a new integer price. Let t be the number of edges in the link. The two finite conclusions are

* At d=8,9 one has s=488+1680(d−8)−104t+C≥0. At d=10 one has s≥73.
* At d=8,9 in Q, if every directly forced two-edge path in the link contains every light neighbour of the centre, then C'≥12−23(d−8). Here the paths used are exactly the ones indexed by quietEntries in order67_lean/master/SmallScreenDirect.lean. The finite check verifies directly that every such path is bichromatic in every blocking word. Only this fact is used, and the assertion does not require membership of the heavy mask in any precomputed group. At d≥10 the same price bound holds trivially by C'≥−3d.

The d=10 first-price conclusion for ordinary minimal graphs is also available via Master.ten_branch_screens, branch_ten_test and LowerDensity.tenStrict in the repository. For a prescribed core one can use Master.extend_path and Master.extension_rank as in Section 3 below.

### Reproducible finite proof

The independent checker intrinsic.py uses only the Python standard library. From the repository root run `python -B Cap14Research/density/intrinsic.py` and then `python -B Cap14Research/density/intrinsic.py --ten`. It reads the small link matrices and their direct path lists and checks the short transcripts in intrinsic.json and intrinsic_ten.json. The optional --generate flag independently regenerates the selected transcripts. The optional --native flag directly compares the static matrices to the locally built TenLinks.exe. All arithmetic is integer arithmetic. No optimizer or floating-point decisions enter these files.

For each degree-eight or -nine link let the mask name the heavy neighbours. Test all its masks. The link of a light neighbour bounds the codegree by four. Two light vertices have codegree at most three, as proved by R13.light_codegree in order67_lean/r13survival/Light.lean. The only further endpoint exclusion used by the checker is position 0 of the zero-based link 54, with rows [216,480,480,289,289,30,7,7,30]. That position has codegree four and must be heavy. See Master.endpoint_exclusion and the corresponding blocked mask 1. The checker independently verifies both assertions. For a pair of adjacent vertices delete the pair and colour the remainder. Enumerate all possible outside colourings of each endpoint's link with its partner deleted and the resulting families of legal spoke strings on the four common neighbours. The checker includes every possible identification of these four coordinates. For every pair of families some strings can be joined by an edge colour. Colour 0 is available if their bitwise union fills all four positions and colour 1 is available if their intersection is empty. This would colour the graph, contrary to minimality. These arguments work for free endpoints in H too.

A word on link edges is blocked when it admits no legal spoke assignment at the centre v. Every colouring of Q−v avoiding monochromatic triangles restricts to a blocked word. The set of actual words is nonempty by minimality. In H use v free and keep the prescribed edges fixed.

The following **whole-block deletion rule** is enough. It does not track designated strings. Pick adjacent light positions x,y in the link. In a current list containing every actual word, group words agreeing outside the two stars of x and y in the link. Put A=N(v)∩N(x) minus y, B=N(x)∩N(y) minus v, and C=N(v)∩N(y) minus x. These are pairwise disjoint by K₄-freeness. We have b=|B| in {1,2} by the light-light degree bound and minimum link degree two. The variable bits of a block are xy, xA and yC.

If a block contains an actual word, freeze the colouring outside the three vertices v,x,y. For x use its eight-link with v,y removed. Project all legal spoke assignments to the ordered coordinates A,B. At y do so on C,B. The checker enumerates all possible families at either end over the seven small link shapes, all colourings of surviving local edges and all coordinate identifications. Keep only inclusion-minimal families. This is sound because every actual family contains a minimal family. For any pair of retained families and any two strings from them consider both colours of xy and exclude exactly those creating a monochromatic triangle over B. The resulting union of allowed local patterns is nonempty for every tested pair and every admissible b, checked by assertion. For families contained in the actual ones every pattern in this union gives an actual recolouring with the frozen edges unchanged. The only triangles involving both recoloured stars meet B, and both vertices are free. Thus an actual block must contain the entire union from some pair of minimal families. If no such union fits, delete the block in full. Iterating never removes an actual word. No lower-dimensional default or heuristic alignment is used.

The certificate for one forbidden set of light positions is just a list of ordered pairs x<y to which this rule is applied in succession. The set of light positions is the union of the endpoints in that list. Ending with the empty word list excludes any mask making all those positions light. The checker verifies all steps and loops over all masks independently to verify coverage. It assumes neither the 133 game clauses nor the light-diamond lemma.

For the 68 links the checker rejects 772 degree-eight and 7,417 degree-nine first-price violations plus 89 further second-price violations. The 64 affected matrices have 15,004 blocked words in total, handled by 347 clauses of 451 pair steps. The transcripts occupy 3,843 bytes with LF digest 4741f73592baa49c5253b55e9942af08cdf77ba720d556ae5bbac4bac50a92a6. A preliminary sieve without the link-54 endpoint exclusion left exactly masks 250,252,474,476 there. They have slack −28 so relying on that relaxation alone would be unsound.

The ten-link check uses the identical rule. It skips labels whose score cannot reach 3776 even at the fee ceiling using 104t+276(number of light neighbours). Among all 882 links, 131 contain 914 labels requiring rejection. All are excluded by 160 clauses and 171 steps. There are 1,257,382 blocked words across the 131 matrices. The degree-ten transcript occupies 2,396 bytes with LF digest 7ac5c3f1a55cbafbe5824c6e1fef9410b654504fb325748de6c5e7e7990dda09. The optimized independent replays used 2.86 s and 18.06 MiB at degrees 8–9 and 41.77 s and 136.61 MiB at degree 10, sampled private memory, one thread. Neither test needs external programs at runtime.

## 2. Support and ordinary rank

The usual triangle-edge rank estimate T≥M follows by assigning unknowns to edges over the reals and requiring zero sum on each triangle. A nonzero solution has both signs on every triangle meeting its support. Colour the remaining graph by minimality and use the signs on the support. This contradiction gives full column rank. The exact identity is

    Σs + 312(T−M) = 1524F − 760q.

Assume F≤14. This is equivalent to F<16 since F=2M−8q is even. All degrees are at most 22 by the minimum degree bound. For a preliminary bound one needs only s≥0 at degree eight. At degree nine the link is triangle-free and nonbipartite, hence t≤17. Indeed a shortest odd cycle has length l=5,7 or 9, is chordless, and every outside vertex has at most two neighbours on it. Otherwise an odd gap among its consecutive neighbours has length at most l−4 and gives a shorter odd cycle. Hence t≤l+2(9−l)+floor((9−l)²/4)≤17. Thus s≥2168−104·17−276·9=−2084. At every d=10,…,22 Mantel and the maximum fee 276 give s≥−1512. Since the number of heavy vertices is at most F, this proves

    760q ≤ (1524+2084)F ≤ 50512 < 760·67.

A shorter bootstrap is available for general witnesses. After `DirectBand.critical_of_witness`, the degree bound 22 suffices for `Order67.G11Core.Critical.excess_density` in `Order67G11CoreEight.lean`. This gives 398q≤48(8q+F), hence 14q≤48F and q≤48. Either bootstrap suffices for using 67-label helper theorems after relabelling and padding with isolates. The eight-link argument before this step is local, so a formal proof cannot assume that the original graph already fits 67 labels. Alternatively the intrinsic price computations apply without any padding.

At d=11 the same shortest-cycle argument gives t≤26. If at least one neighbour is heavy there are at most ten fees, so s≥5528−104·26−276·10=64. If all are light then each link degree is at most four, t≤22 and s≥204. At d=12,…,22 the crude bound 488+1680(d−8)−104 floor(d²/4)−276d gives s≥152, and s≥932 for d≥13. Together with the two small-link prices, the displayed identity gives q≤28 and F=14. At q=27 the budget is 816 so the degree is at most 12. At q=28 the budget is 56, so all degrees are at most nine.

An optional stronger estimate uses R13.root_strong to bound p≤d−4 at every spoke. For p≤4 each spoke costs at most 484 including 52p. For p>4 the fee vanishes. Hence s≥488+1680(d−8)−d·max(484,52(d−4)), giving s≥204,1400,2596,3288 respectively at d=11,…,14 and at least 3416 at d=15,…,22.

## 3. A common prescribed-core argument for orders 27 and 28

For a centre v of degree eight or nine, take one of the directly forced paths xyz in its link. No colouring of Q−v makes both edges of that path red. Keep the two edges prescribed red and take an edge-minimal failing subgraph H of Q−v containing them. If a light neighbour u of v is outside the path it cannot be in H, because its remaining degree is at most seven while every free vertex of H has degree at least eight. Thus at least two vertices are omitted. Theorem Master.path_sixteen in order67_lean/master/PathSixteen.lean applied to the critical path gives |H|≥17. Its hypotheses are intrinsic, with no word, pivot, star, or path-18 certificate.

Write O for the omitted vertices, r=|O|, h for heavy vertices in O and m for induced edges in O. Then 2≤r≤q−17≤11, W=q−3−r free vertices remain and Δ=F−exc(Q[V(H)]) satisfies

    Δ = 2Σ_{i∈O} d_Q(i) − 2m − 8r ≥ 8r+2h−2m.

For r≤9 use m≤floor(r²/3) by Turán. For r=10 and h≥2 the same works. We need one observation for r=10,11. If a light vertex has d≥7 neighbours in O, let b count the edges among those d. There are R=r−1−d≤3 omitted vertices left over. Their internal edges plus their edges to the d neighbours number at most dR. Indeed if any two are adjacent they jointly see at most four of the d neighbours, since any five positions of the eight-link contain an edge, giving K₄. The loss of at least d−4≥3 crossings covers all edges of the R-set. Therefore

    m ≤ d+b+dR.

The seven eight-link shapes all have at most twelve edges and minimum degree at least two. Thus b≤10 at d=7 and b≤12 at d=8. For r=10 and h≤1 we have m≤31. Otherwise 64>9·6+9 forces a light vertex of induced degree at least seven, and the observation gives m≤7+10+14=31 or m≤8+12+8=28.

For completeness the prescribed rank estimate can be applied as follows. Let L be the free degree excess in H and for each path vertex w write k for its H degree, K for its degree in Q[V(H)] and i=1,2,1 for the number of incident prescribed edges. Then

    F−Δ ≥ L+Σ_path (K−8).

The K term uses induced retained degrees even if H has fewer edges. By the same signed rank proof on columns for unprescribed edges only, T(H)≥M(H)−2. For the free vertices use the link price with path vertices classified as heavy. The sum of 104t−C−156(k−i), with i=0 off the path, equals 312(T(H)−M(H)+2)≥0. On free vertices each term is ≤1524(k−8)−760. On path vertices bound the term by gain(k,i). Mantel and the fee ceiling give 104 floor(k²/4)+120(k−i). At an endpoint k≥5 and in the middle k≥4 by PathCore.path_bounds. At the endpoint minimum or middle minimum all link positions have codegree at most two by PathCore.spoke_cap. Thus the gain there is at most 204 or 258 using fee≤77, respectively. Consequently

    1524 L ≥ 760 W − Σ_path gain(k,i).
    1524 Δ ≤ 1524·14 − 760(q−3−r) + 2·4776+6354.

The last step uses gain(k,i)+1524(8−K)≤4776 at endpoints and ≤6354 in the middle for k≤K≤11. Each path vertex has lost the centre v. See order67_lean/pathrank/Core.lean, Gain.lean and Drop.lean. An alternative in Lean is to use Master.extend_path in master/PathSender.lean (|H|≤33), transport the ordinary prices and apply Master.extension_rank in master/PathTransfer.lean. It has the same estimate with a degree ≤13 hypothesis on H, supplied here. Use the inequalities directly since the old DropData structure requires W≥16, which is unavailable in some cases with r≥9.

| r | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Δ lower | 14 | 18 | 22 | 26 | 26 | 26 | 24 | 18 | 18 |
| Δ upper | 13 | 13 | 14 | 14 | 15 | 15 | 16 | 16 | 17 |

The table uses the weaker q=27 upper bound. The only remaining possibility is q=28 and r=11. Now Δ≤17, so m≥36+h and h≤4 by Turán. Every degree is at most nine. Since 6(11−h)+9h<2(36+h) for h≤4, there is a light vertex with d≥7 neighbours in O. At d=8 the observation gives m≤8+12+16=36 and forces h=0. This vertex would have no heavy neighbour, contradicting s≥0 since its link contains at least ten edges. At d=7 one gets 7+b+21≥36+h, giving b≥8+h and hence h≤2. Let c be the degree, in the link, of the single missing position. Then c∈{2,3,4}. Using the actual first price at the light vertex gives

    104(8+h+c) ≤ 104t ≤ 488+276h+maxfee(c).

For c=2,3,4 the maximum fee is 77,210,276 respectively. The displayed inequalities are incompatible even at h=2. This excludes r=11 without using any triangle-rank equality classification.

Thus each direct forced path contains every light neighbour of its centre. The second price applies at all vertices of Q. Cancellation gives 12q≤23F, impossible since 324>322. This completes the computer-assisted excess argument.

For a Lean proof there is an already checked shortcut at q=28. The budget 56 implies T=M and maximum degree nine. LowerDensity.square_bound in order67_lean/lowerdensity/Double.lean needs exactly K₄-freeness, edge minimality, supported degree ≤9 and T=M. Its conclusion 2q≤3F is impossible. The present proof uses neither the square-bound shortcut nor a strict-rank hypothesis.
