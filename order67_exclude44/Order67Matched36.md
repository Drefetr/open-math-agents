# Order 67 · Matching the two extremal pivots

Use the hypotheses and notation of [the residual population reduction](Order67EdgeCounts36.md). This note concerns cores Q with a vertex of degree ten. For each ten v write s for the sum of Q-degrees minus eight over its neighbours, t for its link edge count and e for the edge count on its twelve nonneighbours other than itself. Write B for the total weight of Q and z for the number of tens in that residual.

## A tie rule that transfers exclusions

Let H denote a ten maximising s, breaking ties by minimum e. Let M minimise e, breaking ties by maximum s. These rules depend on just two numbers. If their optimal pairs agree, every vertex chosen under either rule satisfies both. The two vertices need not be identical.

Otherwise both inequalities are strict, s_H > s_M and e_H > e_M. Indeed equality in either would force equality in the other by the tie rules. Subtracting the two formulas e = 12 + B/2 + t − s gives

    t_H − t_M = (e_H − e_M) + (s_H − s_M) ≥ 2.

Since t_H ≤ 20, **any M with t_M ≥ 19 also qualifies as H**. Independently, if e_M = 36 then e_H = 36 by the preceding upper bound and the two rules again agree. For e_M = 35 a strict separation requires e_H = 36, and if also t_M = 18 then t_H = 20 and s_H = s_M + 1.

This transfer is one-way at 36 edges. A vertex chosen as H at 36 could coexist with another ten having fewer residual edges. We cannot apply the numerical restrictions on H to all arbitrary tens at 36.

## Testing weight five

The remaining H profiles at e = 36 and s = 5 split into nine at t = 19 and twelve at t = 20. At 19 the residual has weight 13 and the exchange charge is seven. At 20 the corresponding numbers are eleven and five. We run [the same exchange and contact tests](Order67EdgeCounts36.md) on these disjoint profile groups. Group membership is fixed in the weight, local, joint and contact passes.

| Stage | t = 19 | t = 20 |
|---|---:|---:|
| Marked representatives | 232,084 | 232,084 |
| Weight candidates | 44,992 | 69,146 |
| Local transfer at 8,000 nodes | 15,301 | 13,742 |
| Joint centres with owner restrictions | 140 | 35 |
| Local transfer at 100,000 nodes | 55 | 20 |
| Joint centres with owner restrictions | 5 | 8 |
| Contact embeddings and support | **0** | **0** |

A budget limit retains the candidate. The resulting domainFive36.csv leaves the following profiles for H at 36 edges. The ranges are marginal ranges and do not imply that every combination is possible.

| t | s | B | z | Profiles |
|---|---|---|---|---:|
| 19 | 6, 7 | 22, 24 | 3–5 | 21 |
| 20 | 6, 7, 8, 9 | 20, 22, 24, 26 | 2–6 | 65 |

Thus **B ≤ 18 implies e_H ≤ 35**, since B = 48 − 2t + 2s at e = 36. At t = 19 there are at least four residual nines, since their number is 8 + s − 2z. At t = 20 the only remaining way to have B = 20 is s = 6.

## Matching population rows

For each core population (a,b,f), match each row to the table for an arbitrary ten and to both extrema. The number k of ten neighbours of a given ten and the corresponding number k′ at any distinct witness satisfy

    (k ≥ 1 and k′ ≥ 1) or (k ≤ f − 2 and k′ ≤ f − 2).

The first disjunct covers adjacent vertices, the second nonadjacent vertices. This test makes no assumption that the separate witnesses found by the program can be realised together.

For H require membership in the M table or a distinct M witness with both s and e strictly smaller. For M reverse the strict comparisons. For an arbitrary ten require its own membership in each extremal table or a strictly better distinct witness under that table's lexicographic rule. A tie in both coordinates makes that vertex itself an extremiser, even if another vertex has different neighbour populations. Iterate to stability. Genuine rows survive by induction, using their actual witnesses in Q at each step.

| Choice | Before matching | Removed at e = 35 | At 36 | At 37 | Remaining |
|---|---:|---:|---:|---:|---:|
| Maximum s then minimum e | 7,941 | 0 | 0 | 0 | 7,941 |
| Minimum e then maximum s | 9,644 | 19 | 308 | 0 | 9,317 |
| Arbitrary ten | 10,749 | 0 | 16 | 9 | 10,724 |
| Maximum-degree-nine branch | 186 | 0 | 0 | 0 | 186 |

These 352 further removals count numerical rows across overlapping pivot conventions. They are not a count of distinct graphs. The surviving H and M tables at 36 have identical 86 rows after stripping their choice labels. The arbitrary-ten table still has 562 rows at 36. The bound h ≤ 43 remains open.

## Reproduction

Use the same environment as the preceding reduction. From order67_exclude44 run

    bash replayEdgeCounts36.sh --short
    bash replayFive36.sh --short
    python3 -B matchExtrema36.py domainFive36.csv | cmp domainMatched36.csv -

Replace --short by --marked followed by the path to the marked census to rebuild the first passes, or omit the argument to include census generation. The short runs begin at the four recorded checkpoints. Both profile groups were computed in stages from the hash-checked census and replayed from the checkpoints. No fresh end-to-end generation or Lean verification is claimed.
