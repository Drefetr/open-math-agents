# H34 after Trim, without collision credits

Lean proves that **none of the 140 supplied cells admits a common nonnegative internal bare count satisfying the required incidence systems**. The proof covers 12 groups, 14 prices, 184 cell/price pairs and 182,488 projected column occurrences. It discharges the table calculation in the [repaired argument](../../order67_unified_interval/by_high/H34/CollisionFree.md). The graph-to-table implications remain open.

## Public interface

Import `order67_lean.prices34.Full` using the private output tree described below. Open `Erdos151.Order67.Prices34`. The principal result in [Full.lean](Full.lean) has type

```lean
theorem table_exclusion {p : Point} (hp : p ∈ points) {b : Int}
    (h : Supports enumerated p b) : False
```

The count `b` is the number of bare edges inside the positive set C, including the mixed high when present. [Chains.lean](Chains.lean) defines `Supports` by requiring `0 ≤ b ≤ p.initial` and, at **every** step on the cell's route whose input cap bounds b, a realization of that step. The common cell and b stay fixed. The cleared multiset and its denominator can change with the step. [Pilot.lean](Pilot.lean) only imports the first two column modules. Its `pilot_points`, `pilot_first`, `pilot_second` and `pilot_exclusion` isolate the 38-cell result.

The exact next consumer is the reduced h = 34 case of the [A2 and H34 obligations](../audit/ledger.json), before the Round 5 join advances to h ≥ 35. Instantiate `exclude_with_tables` with the host predicate, actual `cell`, `bare`, `den` and `cols`. Its five proof arguments are separate in [Consumer.lean](Consumer.lean).

1. `trial` must take a reduced, capped, noncolourable K₄-free host at h = 34 to a Trial triple. This requires the witness and comparison inputs, placement coverage, high and peeling tests, early restoration and Limit. Account for the earlier branches before specializing to a = 33 and r = 0. Keep ambient labels on restrictions.
2. `trim` must preserve the host's actual X bit at that triple through the [Trial calculation](../../order67_unified_interval/inactive_recurrence/round5/Replay.py). The file named Trial stores the outputs of Trim. The proof here starts at these output masks, where E ≤ e ≤ 22 and c = 0 or 5. The synthetic E field in extraction is only an upper bound.
3. `initial` must give 0 ≤ b ≤ 27 when c = 0 and 0 ≤ b ≤ 25 when c = 5, from the earlier [Round 5 bounds](../../order67_unified_interval/inactive_recurrence/round5/README.md).
4. `realize` must prove `Incidence` at each reached cap. Establish spanning witnesses, both deletion comparisons, width bounds, rank, strict triangle surplus, slack, omission, private, clipping, conflict and contact inequalities for the reduced host. Match actual column types to the emitted row maps, including diagonal multiplicity, link interpolation and a common positive denominator q. Prove all row sums and the objective on the same enumerated multiset.
5. `size` must bound its length by 13000q. The lemma `mass_bound` suffices given component bounds 67q vertices, 435q edges, 34q private choices and 2·34·13²q clipping mass. These add to 12028q.

The application does not assert any lower bound on the original count h₀. No H35 exclusion, historical Fixed, Last or End verdict, or collision-credit inequality is used.

## Exact domain and prices

[Trial.lean](Trial.lean) records all 210 distinct triples and output masks. [Partition.lean](Partition.lean) proves `trial_keys_nodup`, `mask_size`, `mask_exact`, `points_nodup` and `point_iff`. Nine masks are nonempty. The 128-bit scan is proved sufficient for every natural X, with membership tested bit by bit. The point coordinates are (e,c,D,X), with e the induced marked excess. Set m = [c ≠ 0], u = D − e − c and V = 594 − D − u + 26m − c. The cap W is the largest integer at most V + 18(34 − m) + 2X congruent to 264 + e + 2c modulo four. See [width_round](Domain.lean). The first width in each unmixed e = 18 or 20 family is a cutoff. Zero in a group key allows every width.

`group_counts`, `unique_group`, `price_counts` and `price_present` check the partition in manuscript order. `maxima` proves bounds and attainment for W, V and the signed RHS separately over each price's actual cells. `minimum` proves both the universal column floor and its attainment. `column_count` and `total_count` count occurrences, allowing coincident projections. The two widths marked “all” show the checked maximum in parentheses.

| Step | e | c | W | V max | Cells | Rows / equalities | Column minimum | Adjusted numerator | Caps |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| p01 | 18 | 0 | ≤1366 | 576 | 38 | 295 / 193 | -4760 | 1287577715893 | 27 → 6 |
| p02 | 18 | 0 | ≤1366 | 576 | 38 | 326 / 192 | -7037 | -999999908520186 | 6 → -5000 |
| p03 | 18 | 0 | 1370 | 576 | 8 | 313 / 189 | -6968 | -999999909416704 | 27 → -5000 |
| p04 | 18 | 0 | 1374 | 576 | 8 | 330 / 193 | -13466 | -999999824942340 | 27 → -5000 |
| p05 | 18 | 0 | 1378 | 576 | 6 | 299 / 193 | -4508 | 1798364151801 | 27 → 8 |
| p06 | 18 | 0 | 1378 | 576 | 6 | 292 / 190 | -9665 | -999999874355188 | 8 → -5000 |
| p07 | 18 | 0 | 1382 | 576 | 4 | 295 / 190 | -10689 | -999999861043155 | 27 → -5000 |
| p08 | 18 | 0 | 1386 | 576 | 1 | 283 / 168 | -6536 | -999999915031040 | 27 → -5000 |
| p09 | 18 | 5 | all (1376) | 592 | 13 | 329 / 219 | -5846 | -999999924001869 | 25 → -5000 |
| p10 | 20 | 0 | ≤1368 | 574 | 33 | 320 / 192 | -6937 | -999999909819078 | 27 → -5000 |
| p11 | 20 | 0 | 1372 | 574 | 6 | 338 / 193 | -1420072 | -999981539063970 | 27 → -5000 |
| p12 | 20 | 0 | 1376 | 574 | 5 | 325 / 193 | -5029 | -999999934620747 | 27 → -5000 |
| p13 | 20 | 0 | 1380 | 574 | 3 | 318 / 192 | -8404 | -999999890744716 | 27 → -5000 |
| p14 | 22 | 0 | all (1378) | 572 | 15 | 298 / 171 | -9043 | -999999882440536 | 27 → -5000 |

## How the bound is checked

The [extractor](Extract.py) checks all labels, the RHS and every physical column for the absence of both `inc` and `inc2` before scoring. It compares [Dual.verify](../../order67_unified_interval/by_high/H35/Dual.py) with the independent row-wise [Check.transpose](../../order67_unified_interval/by_high/H35/Check.py). It checks every projected dot product against the full column and every cell against the integer replay. The full systems have 12,648 columns and 1,146 rows with 242 equalities (1,145 rows for e = 22), or 18,064 columns and 1,362 rows with 338 equalities for the mixed group.

Each private `MapNN.json` is indexed by projected row. Entries give the zero-based source row, label, direction and price. Keep the ten equalities A, I, M, Y, D, e, u, x, T, S with RHS (33,0,m,34−m,D,e+c,u,X,c,0), followed by the other priced equalities. Lower bounds start with upper, B, rankcost, rank and strict at (−Wmax,−2·cap,6,6,25392−1524(e+c)), then slack at −2352 or −6619 only for the two eligible unmixed families. Other retained rows have zero RHS. The final position n repeats B as an objective with scale S = 10¹¹. At p06 the ordinary B multiplier is −142935360116159, so dropping either use would change the calculation.

[Columns.lean](Columns.lean) extends [Sparse](../certificates/Sparse.lean) locally. Prices are 64-bit words biased by 2⁶³. Each 32-bit column word has ten low bits of index and a coefficient biased by 2²⁰. Large entries split additively across repeated indices. The largest code uses 23 words. Two slices of at most 13 words allow the original row evaluator to check these columns. `column_floor` counts one unit of mass per physical code. Each generated block contains at most 32 codes with five-bit word counts, low end first. Lean checks every block using kernel reduction. Python verifies packing round trips and file correspondence. The interpretation of the labels and the completeness of this enumeration for graphs remain external.

Write N for the number of codes, P for the ordinary priced total, R for the maximum RHS, and ℓ for the minimum score including the objective. [Bound.lean](Bound.lean) uses `Sparse.upper` with unrestricted equality prices and nonpositive lower-row prices. The objective identity is −2bq. The three rows in `adjusted` are

```text
P − Rq ≤ 0
−P + ℓN + 2S(bq) ≤ 0
N − 13000q ≤ 0
```

The [Lean 04 checker](../certificates/Core.lean) verifies the combination with weights (1,1,−ℓ). Cancelling q > 0 gives b ≤ ⌊(R − 13000ℓ)/(2S)⌋. `Step.valid` checks the signs, dimensions, minimum witness, exact division and strict decrease. `all_chains` checks each starting cap, every transition and strict negativity at termination. `chain_sound` applies the implication to the same b throughout.

## Focused reproduction

From an LF checkout at the repository root, using Python 3.11+ with assertions and Lean 4.33.1, run

```sh
python3 -B order67_lean/prices34/Verify.py --jobs 3
```

Use `--lean /absolute/path/to/lean` to select the compiler and `--out /new/external/path` to retain private sources, objects, maps and diagnostics. Point `LEAN_PATH` at that output directory for downstream imports. Without `--out` the temporary tree is removed. The serial default is one worker. Every Lean process uses `-j1 -DElab.async=false`. The only external Lean import is Init. The build compiles the published Core, Coverage and Sparse modules and this directory's focused modules. The driver checks the [build manifest](../build/dependency_manifest.json) for compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures `9097e2f90e66` and Mathlib `0df444a360ea`. Neither external project is imported.

The starting revision was `eedfba756acb5a3a456ab20371acb92c81184b0b`. The inputs match comparison `e7c4798da4f158a6c5b6b55aa72b9a7f86573c89`. [sources.sha256](sources.sha256) pins files relative to `order67_unified_interval/`. [checker.sha256](checker.sha256) pins the reused files relative to `order67_lean/certificates/`. [generated.sha256](generated.sha256) pins the two tracked tables, fourteen private Lean modules and fourteen maps. `Extract.py OUTPUT` regenerates all 30 files outside the repository. The verifier runs the published collision-free replay with no arguments, compares the tracked bytes and rebuilds from scratch.

[Negative.lean](Negative.lean) exercises the cutoff, a missing cell, an interior hole, changed coefficients, a lowered RHS maximum, the split long column, wrong mass and broken chains. [Mutations.py](Mutations.py) checks both collision names in labels, RHS and hidden column entries, plus missing and repeated cells and invalid encodings. [Consumer.lean](Consumer.lean) checks exact types. A separate generated consumer reports transitive axioms for 43 declarations, allowing only `propext`, `Classical.choice` and `Quot.sound`.

On Linux x86-64 with Python 3.12.16 and three workers the clean check took **288.479 s**, including 27.932 s for replay, mutation tests and generation. Peak single-process RSS was 1,427,144 KiB in Partition. The 43-declaration report had SHA-256 `973b77642eb7a024301634831797a187c7795fce5bd3b70e08bdd77e3db7d151` in both private output trees. Both public exclusion theorems depend only on the three allowed axioms.
