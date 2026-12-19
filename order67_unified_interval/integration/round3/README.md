# Round three joint catalogue · v1

The reduced noncolourable projection retains **6,460 states in 388 groups, with 38,190 detailed records**. Relative to the Hall cap replay this removes 91 states, two groups and 1,312 records. The missing groups are (H,a,E)=(38,27,38) and (39,27,38). The maximum E at H=38 drops from 50 in the round-two catalogue to 48 here and at H=39 from 46 to 42. All counts refer to necessary conditions under the [input ledger](Dependencies.md).

| Reduced stage | States (H,a,E,D) | Groups (H,a,E) | Records (H,a,E,D,e,j) |
|---|---:|---:|---:|
| [Terminal](../Latest.csv.gz) | 6,616 | 399 | 40,846 |
| [Induced e caps](../../hall/ReplayFrontier.py) | 6,551 | 390 | 39,502 |
| [Eight prices inside the search](v1/Hall.csv.gz) | 6,540 | 390 | 39,356 |
| [Also 87 crossing prices](v1/Joint.csv.gz) | **6,460** | **388** | **38,190** |

| Reduced H | States | Groups | Records | X range | E at most |
|---:|---:|---:|---:|---:|---:|
| 34 | 272 | 30 | 845 | 77–99 | 48 |
| 35 | 595 | 61 | 2,427 | 77–103 | 52 |
| 36 | 933 | 76 | 4,833 | 77–109 | 52 |
| 37 | 1,089 | 71 | 6,887 | 77–115 | 52 |
| 38 | 1,092 | 58 | 8,125 | 77–119 | 48 |
| 39 | 972 | 41 | 7,023 | 79–125 | 42 |
| 40 | 774 | 28 | 4,782 | 79–131 | 38 |
| 41 | 513 | 16 | 2,541 | 79–135 | 32 |
| 42 | 220 | 7 | 727 | 79–139 | 28 |

**Reduced conclusion.** The interval remains 34–42 and X≥77. At X=77 there are still 35 states, 15 groups and 92 records. At H=42 the minima for E=16,18,…,28 are still 79,81,83,85,87,88,91. The common bound 2(X−E)≥124+7r remains sharp for this projection.

**Original conclusion.** The interval remains 33–42. At H₀=33, all 119 origins still have paired routes. The original floor X₀≥41 and the completed floors X≥79 have different scopes. There are 187 successor states, 33 groups and 291 six-key records in each orientation. The paired count drops from 135,929 to **135,629** after enforcing the original crossing condition. No existence or joint attainment in a graph follows. The good-colouring comparison is unchanged.

## Reproduction

Use an LF checkout with Bash, GNU coreutils, gzip, Python 3.10+ with assertions and g++ supporting C++17 and signed 128-bit arithmetic. Lean 4.33.1 checks the optional arithmetic file. From this directory choose one mode.

```bash
bash Replay.sh --check /tmp/order67-report
bash Replay.sh --full /tmp/order67-full
bash Replay.sh --cached /tmp/order67-full
```

The default check validates the manifests and both sets of prices, repeats the original cap and ID joins, checks the new pair/triple cases directly and reconstructs the signed bounds and summaries using the published reduced records and fixed-parameter masks. Full mode regenerates the round-two search layers from the specialist inputs, runs the [private-group audit](Private.md), checks the historical terminal catalogue, bridge, omission, normalisation, Two and Pages, then regenerates both new searches and the masks. Cached mode uses a previous full work directory with all nine verified layers and partner.lines. Both search modes repeat the private-group audit. Every mode compares every v1 table after decompression. The inherited specialist censuses remain historical inputs even in full mode. To run Lean alone use `lean Hall.lean`.

## Why the assignment matters

Write aa for the number of internal bare edges, u for the sum of unused active degrees and c=D−e−u for the marked cut. E is the excess of the critical union and e counts all induced marked edges above the degree-eight baseline, with multiplicity two. In the output B instead counts pure vertices of degree at least eleven. X is the pure excess above nine.

[Search.py](Search.py) specializes the regenerated terminal search in a work directory. It considers the original 119,655 input rows with H=33 discharged separately by [Omission](../Omission.md). For each allowed u the earlier boundary, coverage and capacity constraints bound aa. Before testing a population, form the mask of **every** count b in that range satisfying the prices. A zero-only price is tested precisely when b=0. The inner loop can use only set bits and enforces the same restoration restrictions as Terminal. Relaxed rich bounds computed with the outer interval still enclose the masked choices. For fixed remaining counts a smaller feasible rich dominates because the final cost slopes are nonnegative.

None of these new inequalities varies with the inactive defect t, the mixed distribution or a choice of deletion partner at fixed (a,e,u,aa,c). Thus the [earlier dominance arguments](../JointProof.md) still hold. A singleton t or m query is imposed before selecting its optimum, with the earlier dominance rule comparing equal m only. The search recomputes minimum X, maximum X and the separate bits through 80. The [changes](v1/Changes.csv) demonstrate why the stored minimizer cannot be used to exclude a record. For the eight prices, 269 failing old minima have a replacement, 86 at a larger X. With the additional prices another 5,090 failing assignments have a replacement. In this second step 631 minima rise and 19 maxima fall.

The [new price proof](CrossingHall.md) gives a direct explanation of the two lost groups. When a=27 and e=38 the pair price with t=1162 forces aa=0. The conditional price with t=4910 gives 3254u+295c≤470, so u=0 and c≤1. A positive cut in the reduced host costs at least five. Thus c=0, the exterior is pure and H=40. At E=38 the cap and E≤e force e=38. At a=25 and e=28, the new prices give aa=0 and 780u+63c≤1188.

## Paired reconstruction

Start with [Transport](../Transport.md) restricted to open IDs in [Original5](../../simultaneous_selection/transition/Original5.csv). This ID join alone gives 135,929 rows. The [Pages argument](../../simultaneous_selection/transition/Pages.md) additionally requires c₀≥4 at a=32 in the original graph. Of the 465 paired rows at that order, 300 violate this. The 35 remaining rows at id 424 have c₀=4 and the 130 at id 425 have c₀ in {4,5}.

For each orientation fix its six-key record, u=D−e−c, mixed count m=n−r, inactive defect t and internal bare count b. Here n is the common marked exterior support. Use the paired masks from Pre and the boundary range from Bridge. [Search.py](Search.py) tests every integer X in the earlier record interval in 26,977 such queries over both sides. Bit i of [Points](v1/Points.csv.gz) certifies that X=offset+i passes this fixed numerical search. A zero mask is retained. No interval-filling rule is used.

[Signs.py](Signs.py) also prices the original assignment (a,e₀,u₀,z,c₀), with z its internal bare count and u₀=D₀−e₀−c₀. For an orientation let p and q be the positive internal and crossing edits and G=D₀−D. Additional insertions must number b−z−p internally and G−2(b−z)−q across the cut. Both counts are nonnegative precisely when

    b−floor((G−q)/2) ≤ z ≤ b−p.

For the reversal use (e₀−e)/2−p and c₀−c−q. Keep the same z and the same original defect t₀ on both sides, requiring t≤t₀ separately. Re-evaluate the [promotion price](../BridgeJoin.py) with singleton t₀ and t masks on the minimum-positive side only. On each side intersect with its original stored X floor. Union the surviving X sets separately within each (z,t₀), then take the two extrema of each set and their sum over compatible choices. This is exact for this relaxation because the remaining tests separate after fixing those counts and the transport row. Joint exterior vertex assignments remain relaxed.

The fixed-parameter checks lift the first lower bound by one on 1,530 rows over 32 origins. The reverse lower bounds stay unchanged. No additional row empties here. Both lower bounds attain equality in the common inequality on 85 rows with (H₊,H₋,a,E,n)=(40,40,27,18,0) and one with (37,37,28,16,2). For s=r₊+r₋ from zero to four the minima of X₊+X₋−2E are 124,130,132,136,138. The remaining 135,543 rows have strict surplus on at least one side.

## Reading v1

* [Counts](v1/Counts.csv), [Groups](v1/Groups.csv) and [Eliminated](v1/Eliminated.csv.gz) give each stage by H, final group ranges and the first removal of each missing six-key record.
* The two reduced archives use the [Terminal schema](../Terminal.md). A displayed population witnesses the minimum of the numerical projection only. The prior flag is historical. See [SignedCounts](v1/SignedCounts.csv) for conditional successor counts.
* [Signs](v1/Signs.csv.gz) preserves all original transport columns including the historical minX and reverseMinX. Xlo, Xhi, reverseLo, reverseHi, sumLo and sumHi are recomputed. z0mask and t0mask are marginal bit sets. A set bit in each does not imply that the two bits coexist.
* [Origins](v1/Origins.csv), [Removed](v1/Removed.csv.gz) and [Paired](v1/Paired.csv) give original IDs, rejected paired rows and bounds on the paired sum minus twice E. The specialist's 540 records distinguish a crossing count in a different projection.
