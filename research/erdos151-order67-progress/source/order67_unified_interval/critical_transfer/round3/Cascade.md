# Order-25 link cascade and degree populations

Use degrees and links of the individual witness Q. Write M for its edge count and E_Q = 2M−200. The [ambient ceiling](README.md) is checked separately. [Survivors.csv](Survivors.csv) is the final projection. The extra two layers in [Populations.csv](Populations.csv) preserve the internal test run before the concurrent exterior improvement. In that file “open” refers only to fractional feasibility before the exterior cut.

| M | E_Q | Arithmetic | High degree | Missing class | Price | Fractionally feasible | After exterior |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 108 | 16 | 64 | 1 | 7 | 47 | 9 | 9 |
| 109 | 18 | 84 | 0 | 4 | 36 | 44 | 44 |
| 110 | 20 | 108 | 0 | 7 | 15 | 86 | 86 |
| 111 | 22 | 136 | 0 | 7 | 9 | 120 | 120 |
| 112 | 24 | 169 | 0 | 13 | 4 | 152 | 0 |
| 113 | 26 | 205 | 0 | 16 | 12 | 177 | 0 |
| 114 | 28 | 245 | — | — | — | skipped | 0 |

A population counts degrees eight through twelve on 25 vertices and has the specified excess. The degree cap, neighbour excess caps and strict triangle inequality follow from [Local](Local.md). At 108 edges all nine survivors belong to the 29 previously open in [Population16](../../simultaneous_selection/transition/Population16.md). The 259 remaining populations across four layers need not be realisable. They cannot be identified with the six-key records of the ambient search.

## Seeds and omissions

[Seeds.py](Seeds.py) imports the tests of [No13](../../simultaneous_selection/transition/No13.md) and [No14](../../simultaneous_selection/transition/No14.md). The small link catalogue has 7 graphs at degree eight and 61 at nine. Apply the light-edge codegree, diamond, triangle, two-star and opposite endpoint tests, retaining 6,591 seeds with marked heavy neighbours m of degree at least nine, mandatory large neighbours, local slack and prescribed paths. A path is used when the two edges cannot both receive the designated colour in any actual good colouring of Q−v. This follows from stability under recolouring the two light stars, as in No14. It need not follow from the unfiltered list of link words.

At root v of degree n choose a subset f of m of degree at least ten, containing all mandatory positions. Write h = |m|, k = |f|. Require h+k ≤ 22−n by the neighbour cap and h+k+n−8 ≤ E_Q. Split the witness into v, its link S and the remaining positions U. The total degree excess on U is at most W = E_Q−(n−8)−h−k. Every vertex of U has a neighbour there, since otherwise one could delete it and copy the colours of v on restoring it.

Fix a prescribed path in S. In a smallest induced failure containing it every other retained position has degree at least eight and its link admits no cut with at most one uncut edge. Use the restoration argument of [RoundTwo](../RoundTwo.md). By [Path19](Path19.md) the failure has at least 20 vertices. Thus at most four positions besides v are missing.

In S outside the path omit all eights. For a conditional test also omit a specific nine if the opposite link after removing v has a cut leaving at most one uncut edge. Compute this bit by enumerating bipartitions at the other root. Repeatedly omit any nine outside the path losing another neighbour. Large positions are left unpeeled. For the resulting set Z of z omissions let

    cost = Σ over x in Z of (7 + [degree nine] − degree in S).

These are the edges from Z into U. Skip an empty Z. If r positions of U are omitted then

    r+z ≤ 4,    cost + max(0, r−2⌊r²/3⌋) ≤ W+rz.

At most rz of the edges counted by cost are lost on the omitted side of U. The crossing edges within U contribute the second term by minimum degree one and the K₄-free Turán bound. All these losses at retained vertices consume excess. Take the largest feasible r as the cap on every omitted incidence, minimising across paths. No feasible r rejects the test. Without a test use cap nine. The conditional test at each nine uses its own additional seed only. This weakens the implication and keeps every realised choice.

## Two ends

For each adjacent pair of small degrees v,x compute at x the set of neighbours other than v that miss v. These are precisely its neighbours in U. If x was omitted, peel eights then nines in this set as before starting with x missing. The size of this forced set is needₓ(v). Whenever a cap was calculated at v for x, these omissions must occur within that very cap.

Match the endpoint degrees in reverse order. The common-neighbour counts in the three classes 8, 9 and ≥10 must coincide. The two bits for the opposite cuts must exchange and one reverse row must satisfy **both** needₓ(v) ≤ capᵥ(x) and needᵥ(x) ≤ capₓ(v). Both rows must support the same population of eights, nines and large vertices, with the root reserved in its own class. Rebuild all offers synchronously until stable. Actual rows support each other by induction.

[Transitions.csv](Transitions.csv) counts first rejections. The local row starts with 489,136 link labellings per M. Columns give failure of the two excess bounds, failure on some unconditional path, then no available population by multiplicity. Later rows count (labelling, population) pairs. At the first unsupported small neighbour in position order the first column counts absence of any reverse offer with the required labels and valid reverse cap. The next counts offers present but no joint pass of the two omission tests. No multiplicity is retested there. The final unchanged pass is included. [Cascade.cpp](Cascade.cpp) and [AuditCascade.cpp](AuditCascade.cpp) compare all transitions and 12,022 compressed rows byte for byte.

## Certificates

At each fixed coarse population keep the smallest local slack s for a small root with fixed degree, h, k and p. At an eight, p counts incident large neighbours with four common light neighbours and no common heavy neighbour. At a nine p is zero. At degrees ten through twelve use the large-root enumeration and slack formula of No13, including the floor 513. Negate the lower bound on the number of incidences with the same label to obtain p. Thus the aggregate p is nonnegative. Try every possible split of the large neighbours among degrees ten through twelve, and every permitted nine count at large roots. Enforce population availability including the root and neighbour excess at most 14,13,12,10,4 respectively.

Balance every pair of different degrees in one fractional assignment. The sum of local slacks is at most 1524 E_Q−760·25−312 by the mixed-price identity of No14 and T ≥ M+1. [Population.py](Population.py) regenerates all columns. It verifies the following certificates without a numerical solver.

* **cap** applies the independent first exclusion at 114. **high_degree** invokes [HighDegree](../../simultaneous_selection/transition/HighDegree.md) at excess sixteen. **empty** gives a present degree whose column set is empty.
* **price** gives a positive scale, ten integer prices indexed by increasing degree pairs in lexicographic order, then a nonnegative price for p. Multiply s by the scale and subtract the directed neighbour prices, reversing sign at the other end. Subtract the final price times p. The sum of the class minima times their populations exceeds the scaled budget. Directed prices cancel, and the last subtraction cannot increase the sum.
* **open** lists positive rational weights as index@amount. Use zero-based columns sorted by degree and then by the tuple of neighbour counts, p and s. Check each class mass, both ends of all degree totals, aggregate p and slack budget exactly.

The relaxation does not impose a common labelled realisation of the reverse choices at different incidences, nor the full large-link match. That is the remaining gap for an order-26 conclusion. The ambient insertion proof uses the full internal graph, so a numerical degree population alone is insufficient to impose its individual incidences.
