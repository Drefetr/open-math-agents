# Round four · Independent audit and joint projection

Under the historical reduced noncolourable hypotheses, **5,939 states, 365 groups and 35,415 records** remain. At H = 42 there are **105 states**, including 78 supported by induced e = 20. On that layer, 369 histograms survive, all with three bare edges. At H = 41 with 25 active vertices, induced e = 22 is now excluded as well. All high counts from **34 to 42 reduced** and **33 to 42 original** remain open in this projection. These are necessary conditions. No surviving graph or final contradiction has been established.

## Scope

Keep the labels of the ambient K₄-free 67-vertex graph under restriction. A bare edge belongs to no ambient triangle. A safe set has no triangle and no bare edge. There is no safe fourteen, and the maximum degree is thirteen. Use the completed reduced host, the critical support A of marked minimum degree eight, and the sign and comparison hypotheses in [Dependencies](Dependencies.md).

For a = |A| = 25, write E_Q for the excess of an individual minimal witness, E for that of the critical edge union, and e for that of the induced marked graph. The historical order floor makes every such witness span A, so each excess equals twice its own marked edge count minus 200 and E_Q ≤ E ≤ e. We audit the induced ceiling **e ≤ 20 at H = 42** and restrict the entire induced e = 20 layer. At larger supports no cut here bounds the entire union by a bound on a 25-set.

## Endpoint audit

| H = 42 stage | (E,D) | (E,D,e) | Histograms | Histogram/X pairs | (E,D,e,X) |
|---|---:|---:|---:|---:|---:|
| [v3](../round3/v3/README.md) | 122 | 256 | 16,518 | 350,299 | 8,181 |
| [Saturation and restored eight](Saturation.md) | 113 | 221 | 16,326 | 345,960 | 7,135 |
| [111-edge contradiction](Graph111.md) | 112 | 217 | 16,322 | 345,800 | 6,975 |
| [110-edge replacement](Prices110.md) at the comparison commit | 106 | 198 | 15,652 | 330,234 | 6,645 |
| [Four-bare and small-bare pure exclusions](Dependencies.md) | 106 | 198 | 15,436 | 323,703 | 6,510 |
| [Extended rates and profiles](Joint.md) | **105** | **196** | **9,798** | **220,986** | **6,390** |

* The B = 2 restoration has 75 zero-bare and 1,348 one-bare base classes. For the 3,090 zero-bare leaves a direct test removes 749 by degree, 2,340 by a forced four-clique and the last by a two-edge disjunction. In the B = 3 single-mixed case the missing total-contact check is 570 > 504, so five marked contacts consume all its active contacts.
* The [independent certificate](Local111.md) regenerates all four row systems and the centre bounds. Every one of the [28 empty-row cases](Local111.csv) passes. The published minimum 1/20 is valid because every two-contact coefficient is nonnegative. Counting both incidences gives minimum 1. Reusing the N = 16 inequalities at N = 15 gives an alternative proof with margin at least 1/26, avoiding the enhanced path allowance.
* The [110-edge recursion](Recursion110.md) independently reproduces 9 and 313 clipped profiles. The [price table](Prices110.txt) gives a k = 4 minimum of 210 and a minimum signed correction of −180. A search with exact remaining capacities reproduces the published [Survivors.csv](../../hall/edge110/Survivors.csv) byte for byte. No dependent cut required quarantine.

The first failing reasons in [Masks42.csv.gz](Masks42.csv.gz) partition all 16,518 v3 inputs. The key is (E,e,D,aa,u,m5,m6,m7). Each row records input_Xmask (v3), baseline_Xmask (comparison) and retained_Xmask (live), with bit X denoting allowance at integer X. The retained mask is checked against the input before any projection. Here aa = B counts internal bare edges, u sums ambient deficits on A, c = D−e−u is the marked cut and K = 125−e−2B−u is the entire cut. Mixed counts record total marked degrees. X sums positive degree excess above nine on pure highs.

| Reason | Keys | Certificate |
|---|---:|---|
| restore8 | 20 | B = 2 requires K ≥ 100 |
| marked | 168 | Endpoint and marked prices, including the reserve for 15 vertices |
| spokes | 4 | e = 22, B = 3 and the only remaining positive marked cut |
| hall111 | 4 | Saturated contradiction at B = 3, u = c = 0 |
| fail110 | 670 | 141 fail a rate bound, then 529 fail the profile test |
| four_bare | 201 | Agent 1, B = 4 |
| pure | 15 | Agent 3, B ≤ 2 and no mixed high |
| rate25 | 1,129 | A uniform price exceeds the budget |
| profile25 | 4,509 | Every clipped profile fails |
| pass110 | 369 | Retained at e = 20 |
| carry | 9,429 | Retained at smaller e |

### Comparison at 124095dc99

Within e = 20 the post-saturation 97 states, 1,258 rows and 31,685 pairs become **78 states, 588 rows and 16,119 pairs**. Of the 19 lost states, 13 survive at smaller e. Each E in 16,18,20 retains 26 D values through 46 and 196 histograms. There are 196 distinct (B,u,D,m5,m6,m7) tuples across all three E values. The filter may reuse its arithmetic there because it depends only on those six quantities at fixed e and H. Each input mask is still looked up separately.

| E at H = 42, all e | States | Records | Histograms | Histogram/X pairs | Minimum X |
|---:|---:|---:|---:|---:|---:|
| 16 | 42 | 108 | 12,500 | 258,898 | 79 |
| 18 | 38 | 64 | 2,956 | 65,963 | 81 |
| 20 | 26 | 26 | 196 | 5,373 | 83 |

At this checkpoint 370 retained histogram masks have holes, including 12 at e = 20. Among retained records, 38 minima increase and 21 maxima decrease, with 12 overlaps.

### Live projection

The two published specialist proofs reduce e = 20 to 372 histograms with 9,588 pairs. The single-positive odd-cycle charge removes three more histograms with 84 pairs. The layer retains 123 distinct six-tuples across three E values, **369 histograms and 9,504 pairs** with X ≥ 85. Across all layers, the extended profile capacities also exclude (E,e,D) = (16,16,57) and (18,18,55). Only (18,55) disappears as a state. [Joint.md](Joint.md) gives their short certificates and the proof of the transfer to smaller e.

| E at H = 42, all e | States | Records | Histograms | Histogram/X pairs | Minimum X |
|---:|---:|---:|---:|---:|---:|
| 16 | 42 | 107 | 8,101 | 180,627 | 79 |
| 18 | 37 | 63 | 1,574 | 37,191 | 81 |
| 20 | 26 | 26 | 123 | 3,168 | 85 |

[Stages42.csv](Stages42.csv) gives both excess axes at every stage. [Exact42.csv](Exact42.csv) takes the live union at fixed E,e,D. There are 265 live histogram masks with holes, three at e = 20. No displayed v3 assignment is reused as a proof that another assignment fails.

## Transfer and remaining obstruction

| Stage | States (H,a,E,D) | Groups (H,a,E) | Records (H,a,E,D,e,j) |
|---|---:|---:|---:|
| v3 | 6,011 | 367 | 35,723 |
| H = 42 comparison update alone | 5,995 | 366 | 35,665 |
| Also the comparison transfers below H = 42 | 5,940 | 365 | 35,417 |
| Live joint projection | **5,939** | **365** | **35,415** |

[Transfer25](Transfer25.md) proves that e = 22 on a reduced 25-support requires at least two exterior vertices of marked degree at least eight. They must be inactive lows, forcing H ≤ 40. Its [133 record exclusions](Transfer25.csv) are all contained in the [repricing](Reprice.md) of 1,376 records below H = 42 on this support. Repricing retains 1,128 records, including 229 at e = 22. [Join.py](Join.py) checks containment, intersects before projecting, and leaves every other support unchanged. [Support25.csv.gz](Support25.csv.gz) is a structural test at fixed total m applying to **all** decompositions. [Records25.csv](Records25.csv) gives the masks by full record.

[Reduced.csv.gz](Reduced.csv.gz) holds the new bounds, with [counts by H](Counts4.csv) and [groups](Groups4.csv). The near field retains the v3 convention of bit X−67 through X = 80. The minimum reduced X is 77 on 35 states in 15 groups and 92 records. The endpoint still satisfies X−E ≥ 63, with ten tight histograms at e = 16 or 18. Even excluding individual 110-edge witnesses would leave the smaller critical excesses at e = 20 to handle.

The [signed comparison](Signed4.csv) retains all 53,860 paired routes of 92 original H₀ = 33 IDs. Both successors have 26 ≤ a ≤ 31 and 35 ≤ H ≤ 41. The original floor is X₀ ≥ 41, and both completed X values are at least 79. The 42,741 zero-cut routes cover all 92 IDs. Each sign uses 136 states. The paired masks and sums replay unchanged. Neither the original 33-high endpoint nor the reduced 42-high endpoint is closed.

## Replay

Use an LF checkout, Bash, Python 3.11 or later with assertions, GNU coreutils, gzip and g++ with C++17 and signed 128-bit integers. From order67_unified_interval run

```sh
bash integration/round4/Replay.sh
```

This includes the published restoration search, both reference checkers, independent tests, catalogue join, paired signs and, when available, Lean 4.33.1. For a shorter run use `bash integration/round4/Replay.sh --quick`. This imports the longer restoration and specialist graph searches and rechecks their price, mask and projection consequences. To verify the packed cache against an existing v3 layer build, append its absolute directory as the second argument after `--full` or `--quick`. The replay rebuilds in a temporary directory, verifies [inputs](Inputs.sha256) and [outputs](Outputs.sha256), and compares compressed tables by decompressed bytes. Earlier snapshots remain immutable. See [Dependencies](Dependencies.md) for provenance and the boundary of the Lean checks.
