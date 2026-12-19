# A triangle bound for a prescribed path in a critical witness

Comparison commit 124095dc99a4bf61074b1d602e31d0ffe993d799, Drefetr/open-math-agents. Paths below start at order67_unified_interval unless specified. R denotes critical_transfer/round3.

## Result

Under the hypotheses of R/Local.md and R/Cascade.md, consider a single edge-minimal noncolourable K₄-free witness Q of order 25. A good edge colouring has no monochromatic triangle. Write M for its edges and E for 2M−200. The following counts concern vectors of degree multiplicities from eight through twelve in R/Survivors.csv.

| M | Input | Excluded | Fractionally feasible |
|---:|---:|---:|---:|
|108|9|4|5|
|109|44|14|30|
|110|86|24|62|

In particular at 108 the only possible vectors are (9+k,16−2k,k,0,0) for 1 ≤ k ≤ 5. At all three counts at most 16 vertices have degree eight. These are necessary conditions. The 97 survivors have fractional certificates only. The numbers measure improvement over the named comparison commit. Intersect with other work by the full key (M,d8,d9,d10,d11,d12) before counting any further gains.

## The smaller obstruction

Take a root v of degree n in {8,9}. R/Seeds.py supplies some paths P on three vertices in its triangle-free link for which prescribing red on both edges in Q−v fails. Use only those paths. Choose a smallest vertex set containing P on which the induced problem fails. Its order is at least 20 by R/Path19.md. Now delete edges other than the two prescribed ones until the failure is edge-minimal subject to that prescription. Call this graph H and put W = V(H) ∖ P.

Deleting any vertex in W allows a good colouring respecting P by the first minimality. Consequently the cut restoration from critical_transfer/RoundTwo.md applies at every member of W, so each has degree at least eight even after edge deletion. The earlier omissions and conditional weak-cut omissions in R/Cascade.md are valid already at the induced stage.

**Folded rank.** In the triangle by edge incidence matrix of H over the reals replace the two prescribed columns by their sum. The resulting columns are independent. Otherwise expand a nonzero kernel vector by repeating the common coordinate. Every triangle meeting its support has both signs. If the common coordinate is nonzero, orient the signs to assign red to both edges. Colour the zero coordinates by restricting a good colouring of Q−v, available by criticality. If the common coordinate is zero, delete any supported edge and use edge minimality of H to colour the zeros respecting P. In either case we obtain a good colouring respecting P, a contradiction. Hence H has at least |E(H)|−1 triangles.

## Paying for the three path vertices

All degrees in this section are in H. Label the degree-eight vertices of W light. Label all others heavy, including P regardless of degree. Apply only the local part of TenPrice.md (repository path order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30). For each mixed edge use its table price indexed by codegree and number of heavy common neighbours. Write C for incident price sum and t for triangles at a vertex.

Here is the transfer to a constrained colouring problem. Every edge incident to W lies in at least two triangles, since otherwise deletion and restoration with a suitable colour works. Links at W are triangle-free and pass the cut test. The seven eight-links, light-light codegree bound and all-light diamond prohibition follow by the two-star and four-star restorations explained in R/Path19.md, applied only to stars in W. The local tests of TenPrice.md at a centre in W use the following freedoms.

* The triangle test deletes the edge between two light neighbours and restores the three stars with outside edges frozen.
* Pair recolouring starts by deleting the centre and varies only two light stars. Any resulting restriction must still block extension to the centre.
* The endpoint test deletes a centre to light edge and varies the two endpoint stars.

All variable stars are in W. The prescribed edges stay frozen in each test. The enumeration allows every frozen assignment that can actually occur. Its heavy positions in these tests are the complement of the light ones, with no requirement to restore a heavy neighbour outside the centre. The degree-eleven and twelve estimate uses the link at the centre alone. Thus the local bound at W is

    104t ± C ≤ 488 + 1680(d−8)

with plus for heavy and minus for light. At a path position of degree d use only Mantel on its link and the maximum price 276, giving 104t+C ≤ 104 floor(d²/4)+276d.

Sum, cancel mixed prices, apply folded rank and use 2|E(H)| = 8|W| + E_W + Σ_P d, where E_W = Σ_W(d−8). This gives

    760|W| ≤ 1524 E_W + 312 + Σ_P F(d),
    F(d) = 104 floor(d²/4) + 120d.

The positive 312 accounts for the one lost column. The stronger triangle bound on Q is used only in the original population checker.

## Omissions in Q

Write e_i = d_Q(i)−8. Let O be the omitted vertices including v. Let e(O) count internal Q edges and e(O,P) count edges between the indicated sets. The edges from O to W consume excess at W. Edge deletions can only decrease it further. Therefore

    E_W ≤ E − 2Σ_O e_i − Σ_P e_i − 8|O| + 2e(O) + e(O,P).

Indeed subtract Σ_O e_i + Σ_P e_i + e(O,W) from E and expand the cut by summing degrees on O.

For a nonempty forced set Z from the existing peel routine put z = |Z|, b_i = |N_Q(i) ∩ Z| for i in P. Start with O₀ = {v} ∪ Z. Its internal count is z+e(Z) and it sends 3+Σ_P b_i edges to P. Put p_i = min(2,e_i), known from the seed and large-neighbour marking. Define

    U = E − 2(n−8) − 5 − 6z − 2Σ_Z e_i + 2e(Z) − Σ_P(p_i−b_i).

The peel only removes eights and nines. Each path degree in H is at most 7+e_i−b_i. Replacing e_i by p_i in the combined upper bound is safe since F is increasing with increments below 1524 through degree twelve. In particular U is used jointly with the boundary term.

There can be l additional omissions with 0 ≤ l ≤ 4−z. Each contributes at most −8+3 before internal edges and ignoring its nonpositive excess charge. The number of new internal edges is at most

    J = min(floor((1+z+l)²/3) − z − e(Z), l(1+z) + floor(l²/3)).

These bounds apply the K₄-free Turán inequality to O and to the additional vertices respectively. Hence at least one such l must satisfy

    760(21−z−l) ≤ 1524(U−5l+2J) + 312 + Σ_P F(7+p_i−b_i).

The checker rejects a link choice if this fails for every l. It skips Z empty and keeps the previous cap test separately. A conditional rejection with an extra weak nine applies only under the corresponding reverse bit.

## Reproduction and scope

Place this directory at order67_unified_interval/path_boundary in the comparison tree. From that directory run

    python3 -B replay.py

Requires the existing round-three seed dependencies, Python with assertions and g++ supporting C++17. For cached input use python3 -B replay.py --seeds /path/to/seeds with the R/replay.sh SHA-256. The script regenerates the modified cascade in temporary storage and checks every row using R/Population.py. The optional --generate flag rediscovers certificates with SciPy and overwrites Certificates.csv after exact checks. Ordinary verification uses no numerical optimiser.

The price rows use integer directed incidence prices and the nonnegative mixed-edge multiplier of R/Cascade.md. The class minima exceed the scaled budget. Open rows give exact rational column weights in the new column order. The existing link catalogue, local price computations, path order theorem and host reductions remain imported dependencies. This is a computer-assisted argument without Lean formalisation.

At reduced H = 42, a witness with M = 110 inside 110 induced marked edges occupies all those edges. For M = 108 or 109 the remaining edges can change degrees. A useful next test is to require the same actual subset of omitted vertices across all reverse obligations for a fixed root and path, charging every common omission only once. Distinct paths may have different minimal failures. No exterior histogram deletion follows here without a transfer.
