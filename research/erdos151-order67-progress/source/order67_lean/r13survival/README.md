# Round 13 link survival

**Checked result.** Given K₄-freeness, a coverage certificate and nonnegative
rates at thresholds 1–9, the graph supplies the third field of
`Exterior41.Inputs`. The concrete coverage certificate is open. No price
inequality is used to prove admission. There is no assumption on the
number of highs.

Import `order67_lean.r13survival.Certificate` and open
`Erdos151.Order67.R13`. The argument is about one individual minimal
witness Q, with isolates allowed. Every link, degree and common-neighbour
label is in Q. The public result has the following type.

```lean
theorem survival_of_certificate {G : Host} {rows : List Row} {r : Rate}
    (k : K4Free G) (c : Certificate rows) (ratesOK : PositiveRates r) :
    Survival G rows r
```

[Consumer.lean](Consumer.lean) checks the fully expanded field and its
composition with `joinInputs`. The optional [WithData.lean](WithData.lean)
imports Lean 15's `Data` and exports
`survival_filtered h4 c : Survival G filteredRows rates`, using
`rates_positive`. The missing argument is `c : Certificate filteredRows`.
The next consumer can then use
`joinInputs groups failure (survival_filtered h4 c) prices_checked`.
The private groups, prescription floor and price theorem are independent
obligations. This directory supplies no proof of the order-27 floor by itself.

## What is proved about an actual graph

| Files | Main declarations and content |
| --- | --- |
| [Restore](Restore.lean), [Light](Light.lean) | `minimal_failure` retains the whole prescription. `retained_strong` restores an unprescribed vertex across a split with at most one exceptional edge. The seven-position result gives size at least eight. `Strong.codegree` proves the d−4 bound. `light_codegree` sharpens four to three for a light-light edge by two-star recolouring. |
| [Diamond](Diamond.lean), [Endpoint](Endpoint.lean), [Sieve](Sieve.lean) | `Diamond.light_common` and `Diamond.seed_light` prove the second light test given the four-star instance and local chart checks. `endpoint` and `triangle_test` prove simultaneous star projection tests on a fixed exterior. `Sieve.actual_survive` preserves the actual words for every finite schedule of light-pair tests, including repetition. Anchored families keep the designated word. |
| [Closure](Closure.lean), [Loss](Loss.lean), [Forcing](Forcing.lean) | `scan_twelve` computes the least closure after twelve complete sequential passes at degree at most twelve. `small_trigger`, `eight_trigger` and `disappearance` justify starts. `loss_le` bounds the loss for any omitted subset. `preliminary`, `crossing_edges` and `screens` justify both filters. `Remains.survives` tests one extra deletion. |
| [Packing](Packing.lean), [Projection](Projection.lean) | `decode_edge` proves five exact base-16 counts, both decimal bounds, common count, target excess and signed 32-bit fit. `compatible_edge` uses the same reverse token in both directions. `reciprocal`, `row_links`, `row_net` and `covers_of_raw` use one global `Offers`. |
| [Labels](Labels.lean), [Enumerate](Enumerate.lean), [Seeds](Seeds.lean) | `actual_guards`, `Guards.enumerate` and `Represents.allowed` prove both mask bounds, forced heavy and large positions, all cap refinements and actual recursive degree-word membership in any numbering. |
| [Numbering](Numbering.lean), [LocalStrong](LocalStrong.lean), [LocalClosure](LocalClosure.lean), [LocalLoss](LocalLoss.lean), [LocalRow](LocalRow.lean) | `Numbering.screens` transports the preliminary masks and cost tests. `Numbering.row_eq` transfers every token and the sorted list to a matrix and label vector. `isomorphic_rows` proves independence of the ambient realisation. |
| [Census](Census.lean), [Small](Small.lean), [Certificate](Certificate.lean) | `number_neighbours` constructs a bijection. `Numbering.shape` proves all unlabelled hypotheses. `representative` transports a certified relabelling. `Numbering.must_large` obtains the forced small labels from tests at nine. `Certificate.raw_member` computes the actual row from the certified stages. |
| [Match](Match.lean) | `Match.mem_prune` relates the thresholded maximum to the explicit reversed pair test. `Prunes.survive` preserves true endpoint rows simultaneously. `Prunes.audit` permits set-based rounds, `Prunes.fixed_unique` compares stable traces, and `Match.token_count` preserves repetitions. |

For a start v in the link at x, choose its own minimal retained set S.
A retained light common neighbour would lose v. The start forces x out,
so every retained position y must satisfy
`9 + into Q Z y ≤ degree Q y` for each known omitted subset Z of the link.
Thus the least closed set starting from v is omitted. Removed edges cost
`d + Σ (degree Q y − 1) − e(Z) ≤ 58` by the ordered budget in `Starts`.
For the preliminary mask the same S supplies both inequalities on its
retained positions U. Each start is free to choose its own U.

The demand is one for required survival, plus the number of **distinct**
missing common neighbours across the relevant starts. For each such z,
`missing_spare` uses the retained link for that z's own start. It witnesses
a strong link at y after dropping x and z. This gives `reverse_offer` by
inclusion of predicates, without simultaneous removal of their union.
The common code is symmetric. Skew uses the signed threshold zero entry.
Only the positive thresholds need a sign condition. The row payment
is the net adjustment before adding the degree and link terms.

## Exact open certificate

Use `Certificate.of_tables census masks emits steps` from [Small](Small.lean).
It constructs the large-input branch directly from the matrix list.
All four arguments must refer to the same data. The first two are the
remaining graph-to-catalogue work. The last two concern only finite data.

| Argument | Required proof | Source in the archived tree |
| --- | --- | --- |
| `Census matrices` | Every symmetric loopless triangle-free shape at 8–12 with the cut test and degrees in [2,n−4] admits an explicit bijective relabelling to a listed matrix. Completeness of maximal generation, deletion and isomorphism pruning remains open. | `order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/{TenLinks.cpp,MaxLink.cpp,MaxLink.md}` and `critical_transfer/round5/README.md` |
| `MaskCoverage matrices small` | Supply the heavy mask and a forced mask at every 8/9 numbering. One route uses `maskCoverage_of_diamond` with a checked `Diamond.Instance` and the seven `localOK` results, followed by `masks_of_nine`. It still needs the finite translation of the projected families and sieve, mixed slack, four forbidden 8–9 labels and the 9–9 codegree-five test. | `Order67G11CoreDiamond*.lean`, `TenPrice.md`, `critical_transfer/round3/Seeds.py` and the eights and nines in `simultaneous_selection/transition/No13.md`. No later path screens. |
| `Emits (seedInputs matrices small) raw` | Every allowed finite label vector passing the local screens maps to a row in raw. This includes the correspondence of the compact data to the semantic definitions. `Link.row` reads only that numbered link. | `critical_transfer/round13/Gen.cpp`, ceiling **123** |
| `Prunes raw filteredRows` | Certify the concrete sequence or supply each bounded explicit pair round with `Prunes.audit`. Complete-row deduplication can be interleaved. Preserve token repetitions. No evaluation of the quadratic list specification on the full table is claimed. | `critical_transfer/round13/{Match.cpp,Audit.py}` and the emitted Lean 15 `Data` |

Here `critical_transfer` and `simultaneous_selection` are under
`order67_unified_interval`. A count or digest alone discharges none of
these four arguments. In particular there is no inferred row membership
from pricing or from a final order theorem.

## Focused verification

Use Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` on PATH
or set `LEAN` to that executable. Run from the repository root.

```sh
python3 -B order67_lean/r13survival/check.py
python3 -B order67_lean/r13survival/check.py --data
```

The first command needs only `r13prices/R13Interface.lean` from Lean 15.
Before publication add `--interface /absolute/path/R13Interface.lean` or
supply the original assignment Markdown with that option. The second
command can take `--prices /absolute/path/to/r13prices` for a private
source snapshot. Repository files take precedence. The driver checks the
interface SHA-256 `8caf2c65195475ba782d6afbaa64dfdb67e643353b23e05dc33531d68ab33590`,
builds serially with one private LEAN_PATH, treats warnings as errors and
rejects missing or unexpected axiom reports. Only propext, Classical.choice
and Quot.sound are allowed.

The initial sparse checkout and comparison tip were both
`02424758be60e12bb98985a76fb1b838c0d8c092`. Verification used the locked
private interface and a source snapshot from Lean 15's parallel workspace.
The completed focused run covered 58 modules and 46 reports in 66.746 s.
The separate data build passed 47 reports across 69 modules in 89.264 s.
All imported price sources matched Lean 15’s local revision
`3744eaa95166c82a59227315fd206943a9ffa0e7` byte for byte. This checks
the conditional consumer against the generated data and the sign lemma.
The price proof itself runs separately.
[Probe](Probe.lean) checks the supplied two-rate fixture. Further kernel
tests cover swapped roots and decimal digits, offers satisfying opposite
halves separately, an unsupported key, a two-round cascade, loss of a
duplicate token, a base-16 carry and the three recursive cap boundaries.
No broad project build was run.

## Independent numerical replay

The Round 17 bundle was verified at SHA-256
`40f4d4383b309541c848a2dc6fa685e81a624d9d88e6b16fd5b5a3ccf8b0ff6b`
with both prerequisite commits from manuscript §9. The archive commit was
`1a9cb153674c52b2dcffd1f548fa3be8e15a7915`. Use that separate tree.
Given digest-checked seeds and catalogue in a private directory D, set R
to the absolute path to its archived `critical_transfer/round13` and run

```sh
g++ -std=c++17 -O3 "$R/Gen.cpp" -o "$D/gen"
g++ -std=c++17 -O3 "$R/Match.cpp" -o "$D/match"
"$D/gen" "$D/catalogue" "$D/seeds" 123 > "$D/raw"
"$D/match" "$D/raw" > "$D/filtered"
python3 -B order67_lean/r13survival/audit.py "$R" "$D"
```

[The audit](audit.py) pins the source and data hashes, verifies every
supplied seed's forced bits, the matrix inventory, row order, arities and
both genuine rates in the probe. It checks A = 7426554 and C = 27834010
on their signed sentinel keys and B = 0 by absent lookup. It then runs
the independent pair and price audits. The catalogue and seeds were
reused from a verified cache. Generation took 262.616 s, matching 1.829 s
and the combined audit 20.654 s. The independent set sizes were
395,672 → 199,725 → 196,927 → 196,927.

| Degree | Matrices | Pre-screen seeds | Raw with repeats | Final distinct | Maximum score |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 7 | 393 | 216,542 | 10,305 | −98 |
| 9 | 61 | 6,198 | 300,413 | 41,509 | −98 |
| 10 | 882 | — | 145,434 | 31,588 | −97 |
| 11 | 14,002 | — | 324,676 | 113,503 | −96 |
| 12 | 278,316 | — | 26 | 22 | −98 |
