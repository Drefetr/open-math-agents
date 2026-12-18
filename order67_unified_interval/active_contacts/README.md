# Critical-root contacts at 33–43 highs

Assume a reduced K₄-free host of order 67 with safe cap thirteen and a noncolourable marked graph. The principal conclusion is **X≥67** for X=Σ(b−9)₊. Equality requires E=14 and one of

    (H,a) = (36,25), (36,26), (37,25), (37,26), (38,25).

In all five cases deleting **any one active vertex** makes the marked graph colourable. At least 18 vertices have bare degree at least ten, and at least 11 have bare degree at least eleven. All are pure. No high count is excluded by these results.

H and X are measured **after reduction**. They may increase under signing and saturation. The critical edge union R, active order a and critical excess E are preserved. These are computer-assisted necessary conditions with imported graph and finite-search inputs. The arithmetic replay below does not formalise those inputs in Lean.

## Contact theorem

Let c count marked crossings of A, i count marked edges within A outside R, and p(y) count bare neighbours of y in A. For B⁺=2Σ(b−9)₊p, B⁻=2Σ(9−b)₊p and K_A the actual active clipping,

    11E + max(E+24i, 6+6c+20i) + B⁻ + K_A ≤ 6a+B⁺.

Thus the compulsory loss is at least E≥14, plus at least sixteen per internal bare edge and eight per bare incidence into an inactive low. For integration with pure roots let u count such inactive-low incidences and N_j count vertices of bare degree j. After spending the internal bare loss against clipping,

    11E + max(E+24i, 6+6c+20i) + 8u
        ≤ 6a + 10N₁₀ + 16N₁₁ + 16N₁₂ + 8N₁₃.

[Contacts.md](Contacts.md) proves both versions, including the exact identity before dropping slack. [Rank.md](Rank.md) gives the strictness, selected-column and common-neighbour dependency tests. [PureClipping.md](PureClipping.md) supplies the reverse-direction charges and multiset prices. [Deletion.md](Deletion.md) gives the omission thresholds and averaged deletion coefficients.

## Bounds at each reduced high count

The following are separate extrema from [summary.csv](summary.csv) after intersection with the [inactive projection](../inactive_recurrence/Projection.md). P and P₁₁ count bare degrees at least ten and eleven, respectively. AA and AI count bare edges from A to itself and to inactive lows, respectively. Rows need not be jointly attainable.

| H | X min | P min | P₁₁ min | E max | AA max | AI max | c max | i max |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 33 | 69 | 19 | 15 | 46 | 28 | 40 | 25 | 8 |
| 34 | 68 | 19 | 15 | 52 | 27 | 40 | 36 | 12 |
| 35 | 68 | 19 | 14 | 52 | 25 | 35 | 38 | 13 |
| 36 | 67 | 19 | 14 | 52 | 23 | 30 | 41 | 13 |
| 37 | 67 | 19 | 13 | 52 | 20 | 29 | 43 | 15 |
| 38 | 67 | 18 | 13 | 50 | 17 | 25 | 45 | 16 |
| 39 | 68 | 18 | 12 | 46 | 15 | 20 | 45 | 15 |
| 40 | 69 | 19 | 12 | 40 | 13 | 15 | 46 | 13 |
| 41 | 70 | 19 | 12 | 34 | 10 | 10 | 47 | 10 |
| 42 | 72 | 19 | 11 | 30 | 8 | 5 | 47 | 8 |
| 43 | 76 | 22 | 12 | 24 | 2 | 0 | 37 | 2 |

The standalone contact certificates give the same X column. Among 1,165 triples surviving the preliminary order, parity, density and excess filters, 240 have a certified X floor strictly exceeding 4H. These are exclusions of triples, not of individual values of H.

## Integration and replay

* [Coefficients.md](Coefficients.md) specifies the full five-class ordered inequalities, the projection actually priced, rank and peeling rows, deletion inputs and the certificate convention. The two directions of a pure contact have different clipping rules.
* [contacts.py](contacts.py) constructs the columns. For each a call `system(a, states(data,a))` with `data=verify.deletion_table()`. The return values are the equality keys, fixed right sides and columns of (tag, coefficients, objectives). Add `high=H` and `boundary=boundary(a,H)` to the right sides. Omitted right sides are zero. The sign of each objective in verify.LABELS is the minimisation sign.
* [profiles.csv](profiles.csv) gives all 66 (H,a) rows without the inactive projection, with [bounds.csv](bounds.csv) summarising by H. [excess.csv](excess.csv) records fixed E, the guaranteed deletion size and the X bound. A value 4H+1 denotes exclusion. [joint.csv](joint.csv) and [summary.csv](summary.csv) apply the additional independent intersection.
* In the tables e=E+2i, Dextra=D−E and W=Σ(2b+h). AA and extraAA are undoubled edge counts, extraAA=i. The k columns count critical degrees, with k10up counting all k≥10. The b columns count bare degrees. P11 and P12 are cumulative. Mixed counts highs with positive marked degree. Rich counts bare incidences between A and P. Gross is B⁺. Loss is F+B⁻+M+6ρ+Δ+I_A plus clipping from A to P, in the notation of (1). It excludes the unused floor slack and the remaining clipping.
* [Prices.json](Prices.json), [Fixed.json](Fixed.json) and [Cuts.json](Cuts.json) contain integer multipliers. The fixed-excess comparison prevents mixing a low-excess deletion cost with a high-excess population. A mixed-high projection after peeling and a short odd-cycle split remove the lowest X cases of the earlier relaxations.

From this directory run the following with Python 3.10+ and g++ supporting C++17.

```sh
bash replay.sh
```

This checks the ordered count on 958 small graphs with three partitions, 23,968 link placements, 22,127 pure-donor multisets, 26,251 omitted-set assignments and 103,092 deletion coefficient comparisons. It regenerates the existing UpperFloor table, then checks 1,200 integer price vectors for 3,013 bounds and the independent intersection. No optimiser or network is needed. Run the neighbouring packages' own replays separately to audit their inputs. The order-24 dependencies are pinned by [Frontier.md](../critical_transfer/Frontier.md), the pure-thirteen ones by [AnchorDemand.md](../pure_neighbourhoods/AnchorDemand.md) and the inactive projection by commit 7b2ef36.
