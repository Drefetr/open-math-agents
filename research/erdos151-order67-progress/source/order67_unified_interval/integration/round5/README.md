# Round five · Reconciled order-67 projection

The comparison at `96ac27ea986b23e75eeb0a1afb66978af37bc26c` leaves **5,686 reduced states, 355 groups, 34,689 records and 422,877 record/X pairs** after the verified transfers. The reduced interval is **34–42**, the original interval **33–42**. Both endpoints remain open. These are necessary conditions in the historical noncolourable branch. A surviving row gives no graph.

## What changed

| Step | States | Groups | Records | Record/X pairs |
|---|---:|---:|---:|---:|
| [Round four](../round4/README.md), exact masks reconstructed | 5,939 | 365 | 35,415 | 439,285 |
| [Order-25 witness floor](Floor.md) | 5,712 | 356 | 34,741 | 424,490 |
| [Induced 110 exclusion at H = 42](Endpoint.md) | 5,686 | 355 | 34,689 | 422,894 |
| [Published 109 mask intersection](D42.csv) | **5,686** | **355** | **34,689** | **422,877** |

Use the completed, reduced K₄-free order-67 host of maximum degree 13 with no safe fourteen. A high has at least six bare neighbours. Bare means no ambient triangle. A safe set contains neither a triangle nor an ambient bare edge. Labels survive restriction. The active set A is the support of the union R of minimal noncolourable marked witnesses. Keep three different edge sets in view. A witness Q has its own excess 2|E(Q)|−8|V(Q)|. The union excess E and induced marked excess e both use 8a with a = |A|. The marked subgraphs satisfy Q ⊆ R ⊆ G_marked[A]. The excess comparison for Q requires attention to order.

At a = 25 every Q spans. Our independent [108-edge test](Floor.md) checks all 64 degree populations. Two have no local row, 61 have positive integer price gaps and the remaining all-small case has at most 326 triangle incidences against 327 required. Thus E ≥ 18 at every covered H. This removes all 674 records with a = 25 and E = 16, across 227 states and nine groups.

At H = 42 the 110-edge contradiction applies to **induced** edges, even when a witness inside the induced graph has fewer edges. The order and edge floors and the induced ceiling now force Q = R = G_marked[A] with 109 edges, E = e = 18. The floor and 110 cuts individually remove 674 and 78 records. Their 26 common records carry 798 bits. Their union removes 726 records. The [independent effects](Effects.csv) count missing states and groups by projecting survivors, so a record in the overlap need not represent a lost state.

The [existing 109 audit](../../hall/edge109/README.md) is replayed only. Check every input Xmask against v3, then intersect with the round-four retained mask at the identical (E,e,D,aa,u,m5,m6,m7). The layer goes from 1,451 histograms and 34,023 histogram/X pairs to **1,160 and 27,052**. All 37 D values remain. The D projection loses 17 of 1,223 bits, at D = 22,26,32,41,43,45,46,47. The sole B = 5 histogram is (18,18,18,5,0,0,0,0) with the 53 bits X = 85 through 137. This is the published restriction. No new 109 search or population elimination enters here.

## Five assignment baselines

| Stream | Independently checked input after reconciliation | Verdict |
|---|---|---|
| 1 · Original H₀ = 33 | 53,860 routes, 92 IDs, 42,741 zero-cut routes covering all 92 | Open. Both signs reach H = 35–41 and a = 26–31. |
| 2 · Reduced H = 34 | 253 states, 29 groups and 772 records become 241, 28 and 739 | Open. This slice contains no successor of stream 1. |
| 3 · H = 41 and a = 25 | 195 records become 91. The (E,e) counts are 33 at (18,18), 30 at (18,20) and 28 at (20,20). | Open. Another 1,805 records at H = 41 have a = 26. |
| 4 · a = 26 | 6,480 records including 4,882 with E < 26 | Every witness spans in those 4,882. The split alone removes zero. |
| 5 · X = 77 | 92 records, 35 states, 15 groups at H = 34–38 | Every equality record has H+a = 67. These records and the 92 original IDs count different objects. |

At a = 26 a nonspanning witness needs at least 109 edges on its 25 vertices and at least eight **other** union edges incident to the last active vertex. Therefore 104+E/2 ≥ 117. The smallest remaining forced-spanning layer has E = 16, with 1,300 records and 112 edges in each spanning witness. See the [proof and split](Floor.md).

The [paired check](Signed.md) uses the same original transport, support entry, defect and internal bare count, reapplying the two oriented prices and joint sum constraint. It reproduces [every prior paired row](../round3/v3/Paired3.csv.gz). On transport 1 each marginal minimum is 79, but their sum must be at least 159. Over 50,664 routes the two minima together fail the sum floor. The original X₀ floor stays 41 and the completed X floors stay 79. The reduced global X floor stays 77.

## Data and certificates

* [Records.csv.gz](Records.csv.gz) lists all 35,415 full keys (H,a,E,D,e,j), with reconstructed input and retained masks and a reason. Bit X denotes allowance at X. The 1,672 surviving masks with gaps omit 1,708 interior integers. In particular (42,25,18,18,18,1) admits 81 through 137 and 139, excluding 138.
* [Reduced.csv.gz](Reduced.csv.gz) stores only survivors, with extrema and legacy near bits X−67 for 67 ≤ X ≤ 80. Read Records for full masks. [Wide](Wide.md) reconstructs orders 26–33 by fixed-X evaluation. At order 25 the finer [support rows](../round4/Support25.csv.gz) survive exactly when their retained bit survives the structural test on the enclosing record at H < 42.
* [Masks42.csv.gz](Masks42.csv.gz) retains the full key and both masks of all 9,798 round-four live histograms. The labels floor25, exclude110 and exchange109 refer respectively to [Floor](Floor.md), the [110 union](Endpoint.md) and the [exact gaps](../../hall/edge109/Cuts.csv). A plus joins overlapping reasons. Keep denotes an unchanged mask.
* [Counts.csv](Counts.csv) splits each stage by H, a and their joint values. States use (H,a,E,D), groups (H,a,E). [Assignments](Assignments.csv), [X77](X77.csv), [D42](D42.csv) and [Signed](Signed.csv) give the smaller queries.
* [Dependencies](Dependencies.md) documents the proof boundary, input commits and importer. [Intake](Intake.csv) and [Impact](Impact.csv) record this snapshot. All five round-five streams were pending at baseline. Zero applied deletions from a pending stream make no claim about its research.

## Clean replay

From order67_unified_interval in an LF checkout, with Bash, Python 3.11+, GNU coreutils, gzip and g++ with C++17, run

```sh
bash integration/round5/Replay.sh
```

This regenerates the floor, endpoint, full masks and both signed routes in temporary storage, checking the tables twice. The default imports historical restoration censuses. For the historical round-four quick driver and full three-bare replay add `--history`. Either mode accepts an optional absolute directory of regenerated round-three layers as its second argument. Lean 4.33.1 runs if available. [Transfer.lean](Transfer.lean) covers five conditional arithmetic consequences only. The reduction, finite enumerations and catalogue proof are outside Lean. No uncompleted search or conjecture contributes a cut.
