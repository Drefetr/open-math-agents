# Order 67 · Round five after all five reviews

**Historical catalogue.** The [H = 34 audit](../../../by_high/H34/README.md) replaces the final restoration calculation. Fourteen certificate references have changed. All masks and counts here are unchanged. The separate [H = 35 exclusion](../../../by_high/H35/README.md) uses this catalogue as input and advances the reduced lower bound to at least 36.

In the historical noncolourable branch, **34 ≤ H₀ ≤ 42** on the original host and **35 ≤ H ≤ 42** after signing and completion. The reduced pure-contact floor rises from 77 to **80**. These are conditional computer-assisted bounds. The original and reduced lower endpoints differ because signing and completion can create highs.

This update integrates all five streams through `17190a5734f3d2243a466d12a67929f388c43ec3`. None is pending at that revision. Use this directory for the current projection. The [reconciled baseline](../README.md) remains reproducible with its historical inventory. The [dependency ledger](Dependencies.md) identifies the exact revisions, imported graph lemmas, independent checks, coverage and residual relaxations.

## Endpoint verdicts

| Host | Verdict |
|---|---|
| Original H₀ = 33 | **Excluded.** [Path rank](A1.md) eliminates 70 of 92 remaining parents, covering 35,666 paired routes. The surplus argument eliminates the other 22 and their 18,194 routes. |
| Original H₀ = 34 | **Open.** [Original-host transfer](Original.md) leaves 1,246 triples (a,e₀,D₀) from 1,560 after the two witness floors. The first is (25,18,18). At a = 25 either e₀ = 18 or e₀ = 20 with exactly four internal bare edges, zero active deficit and two to eight marked crossings. |
| Reduced H = 34 | **Excluded.** [Simultaneous restoration](A2.md) clears all 241 states, 28 groups, 739 records and 3,448 record/X pairs. |
| Reduced H = 35 | **Open.** From 542 states and 2,181 records, 173 states and 579 records remain with a in {30,31,32}. The first key is (35,30,20,29,20,1) at X = 91 through 96. |
| Upper endpoints | **Open at 42.** The [existing 109-edge audit](../Endpoint.md) and [histogram masks](../Masks42.csv.gz) are unchanged. All 37 reduced records at 42 with E = e = 18 retain their 1,206 D/X pairs. No new 109-edge search was run. |

On reduced support 25 the [inactive-low result](A3.md) together with the earlier 42 endpoint forces E = e = 18. On support 26 [every witness spans and has at least 114 edges](A4.md), so E ≥ 20 and j = 1. The [contact prices](A5.md) and the other conditions leave **one** reduced record admitting X = 80, namely (37,27,30,43,30,2). The reduced X bound is not transferred backwards.

## Joint reduced catalogue

The host is K₄-free on 67 vertices with maximum degree 13 and no safe fourteen. A bare edge lies in no ambient triangle. A safe set has no triangle and no bare edge. Keep these labels under restriction. A high has at least six bare neighbours. Write a for the active support size of the critical union. Each minimal noncolourable marked witness uses its own order for excess over degree eight. Both union excess E and induced marked excess e subtract 8a from twice the respective edge counts.

The record key is (H,a,E,D,e,j), with D equal to e plus the active degree deficit and the marked cut, and j the greedy deletion length. X sums positive degree excess above nine on pure highs. States project to (H,a,E,D), groups to (H,a,E). Each line below counts survivors after the preceding lines.

| Test | States | Groups | Records | Record/X pairs |
|---|---:|---:|---:|---:|
| Reconciliation at `a8771a7` | 5,686 | 355 | 34,689 | 422,877 |
| 1 · Greedy deletion | 4,643 | 310 | 24,848 | 292,595 |
| 2 · Simultaneous restoration | 4,337 | 273 | 23,931 | 288,362 |
| 3 · Inactive lows | 4,185 | 262 | 23,558 | 281,666 |
| 4 · Order 26 | 4,010 | 256 | 21,788 | 250,111 |
| 5 · Contacts | 3,911 | 248 | 20,567 | 234,831 |
| 1 and 4 · Stronger greedy bound | 3,907 | 248 | 19,738 | 224,988 |
| Historical tests on full H = 35 placements | 3,889 | 242 | 19,703 | 224,843 |
| Common marked cut and mixed count | 3,883 | 242 | 19,681 | 224,486 |
| All tests on the same H = 35 placement | **3,881** | **242** | **19,671** | **224,415** |

The last three intersections remove 26 further states, six groups, 67 records and 573 bits. A graph must use the same placement across tests. At (35,32,18,35,24,1) the separate projections allow 89–92, but one needs one mixed high while the other needs two. [Refine.py](Refine.py) and [Alternate.py](Alternate.py) check these intersections by different implementations. The [ledger](Dependencies.md) explains the common variables and the scope of each price.

## Reading the data

* [Reduced.csv.gz](Reduced.csv.gz) contains the residual catalogue. In the decimal Xmask, bit X denotes X. The legacy near field uses bit X−67 for 67 through 80. Filling intervals would add 785 unsupported values to 776 masks.
* [Decisions.csv.gz](Decisions.csv.gz) records the input, individual tests, coarse intersection, final decision and certificates for every baseline key. [Refinements.csv.gz](Refinements.csv.gz) contains 59,718 finer queries. [Counts.csv](Counts.csv) splits the frontier by H, support and their joint values. [Effects.csv](Effects.csv) separates standalone, incremental, cumulative, overlapping and complementary deletions.
* [Routes.csv.gz](Routes.csv.gz) tracks original-33 transports separately. [Signed.csv](Signed.csv) and [SignedEffects.csv](SignedEffects.csv) give both signs with one original assignment. Agents 2–5 together leave 50,720 routes on 80 parents and 50,114,977 of 58,318,087 pairs. The parent proof clears all routes, including all 42,741 input routes with zero cut.
* [Original34.csv](Original34.csv) gives the earlier screens of 18,761 → 1,880 → 1,588 → 1,560 triples. [Predecessors.csv](Predecessors.csv) uses bit D₀ and records the further 314 losses, including the [enlarged seven-label budget](Seven28.txt).

## Clean replay

From `order67_unified_interval` in an LF checkout run

```sh
bash integration/round5/update/Replay.sh
```

The driver enables assertions, checks both sets of pinned inputs, runs the independent audits, regenerates the eleven outputs in temporary storage and compares every uncompressed result. Tested on Linux with Bash, CPython 3.12.16, g++ 14.2 with C++17, GNU coreutils and gzip. To replay the frozen baseline and the five specialist drivers first, append `--sources`. The older baseline's inventory messages belong to that snapshot. The optional Lean 4.33.1 check covers only the five earlier [arithmetic lemmas](../Transfer.lean).

The graph reductions, imported finite classifications and new joins remain outside Lean. No conjecture, timeout or floating-point optimiser decision is used for an exclusion. Every retained record is a necessary-condition candidate. Whether it lifts to a graph remains unresolved.
