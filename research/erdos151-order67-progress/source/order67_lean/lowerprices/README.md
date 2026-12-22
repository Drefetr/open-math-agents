# Lower prices on the original order-67 host

The main result is a conditional exclusion at 26 highs. Two price vectors suffice. The first bounds full active excess without any deletion hypothesis. The second rules out the entire resulting interval given one ordinary deletion inequality. A separate terminal argument checks the first weighted slice at both 26 and 27. The original lower bound of 33 is still open.

All declarations below are under `Erdos151.Order67.LowerPrices`. All graphs use the Init model on `Fin 67`. Work starts at `08d6ae0c445c50623651dec4d40955f84c3c9d5a`, a descendant of Lower33 publication `6be97b7fe59748a78929ef85a2ca8cd6c7f404a1`. The two revisions agree on the lower price data and Lower33. The later tree also supplies the comparison bridge. The only local completion used below is of marked neighbourhoods. No global completion, signing, or lower interval conclusion is assumed.

## Public consumers

In the following signatures `G : Host`, `k : V → Nat`, `L : Links G k`, and `w : Bool`. See `Consumer.lean` for elaborated applications including the quantifiers over the chosen links.

```lean
DeletionRow G k w loss : Prop
pays : DeletionRow G k w loss → 39 * 1336 ≤ score G k w loss
exclude : scale * (value - target) ≤ upper → upper < 0 → target ≤ value → False

excess26_scaled : K4Free G → Cap G → highCount G = 26 →
  (L : Links G k) → Inputs L → scale * (full G - 103) ≤ -983938586

original26 : K4Free G → Cap G → highCount G = 26 →
  (∀ k (L : Links G k), (∀ x, Retains G x (k x)) →
    (∀ x, ∃ I, count I = k x ∧ Saturated (L.F x) ((marked G).adj x) I) → Contacts L) →
  full G ≤ 93 ∧ exc (J G) ≤ 92 ∧ full G < 103

exclude_original26 : K4Free G → Cap G → ¬ Colourable (marked G) →
  highCount G = 26 → WitnessCore.OrderFloor G 21 → WeakDensity G →
  (∀ k (L : Links G k), (∀ x, Retains G x (k x)) →
    (∀ x, ∃ I, count I = k x ∧ Saturated (L.F x) ((marked G).adj x) I) →
      Contacts L ∧ Live26 G k) → False

exclude26_e8 : K4Free G → Cap G → highCount G = 26 → ¬ Colourable (marked G) →
  (L : Links G k) → Inputs L → WitnessCore.OrderFloor G 21 → WeakDensity G →
  Weighted66 G → Pair66 G k → exc (J G) ≤ 14 → False
```

`exclude26` accepts a particular `L`, its `Inputs L` and `Live26 G k` in place of the universal construction. `exclude27_e8` has the corresponding 27-high type. `early_entry` gives all initial domain tests at 26 through 29 under the same contact, order and weak density hypotheses. These bounds hold separately.

| High count | Full E at most | Internal e at most | Further checked result |
|---:|---:|---:|---|
|26|93|92|All even slices with Live26, or e ≤ 14 with the direct comparison|
|27|94|94|e ≤ 14 with the direct comparison|
|28|96|96|Full bound|
|29|97|96|Full bound|

Here `A = active G` is the union of witness supports, `T = supportSize G`, `J = Lower33.J G` is induced on A with ambient labels, `e = Lower33.exc J`, and `D = Reduction.debt G`. `full G` sums ambient marked degree minus eight over A. `crossing_identity` proves E = e + m with m counted from A once. The price uses signed integers at scale 100000000. For example E ≤ 103 − 983938586/100000000, so E ≤ 93 by integrality. Parity applies to e only.

## Host proof and checker

The source model is `order67_lower/Order67Lower.py`, including `domain`, `private`, `System`, `cases` and `LIMIT`. The inputs are the original JSON prices under `order67_lower/prices` and the historical mode-0 loss generator `order67_lower/LiveDeletion.cpp` built with `-DT56`. No fitting step is used.

The Mathlib theorem `Erdos151.Order67.G11.LowerDual.certificate` requires a feasible vector with nonnegative multiplicities, equality or lower-bound rows, signs only on lower bounds, family limits, column inequalities and a strictly negative corrected gap. The current `certificates/Sparse.lean` packs ten-bit row numbers and at most 13 terms per column. Even the first unprojected system has 2,016 rows. A direct Init proof avoids renumbering, splitting and a second matrix-to-host map. Its equality prices are Int. Only lower-bound prices and defect ceilings are Nat. The host proof aggregates repeated columns by actual incidences, with no assumed abstract feasibility oracle.

| Modules | Responsibility |
|---|---|
|Interface, Types, Catalog, Columns|Score, admissible keys, variants, compatible pairs, signed rates, column tests and corrected gap|
|LinkFloor, LinkCompletion, Domain, Anchors|Construct saturated triangle-free links and retained sets from K₄-freeness, prove the moment refinement and map vertices to the 162 keys|
|Incidence, Ends, EdgeBounds|High and low bare counts and marked counts, unordered edge charges and the raw profile ceiling|
|Units, UnitsCover, UnitBound|Integer units from a donor link to each marked neighbour, supply, coverage and all priced high-recipient tails|
|Payments, Auxiliary, Pure|Reverse counting, transfer, three repairs, demand, slack exchange, pooled flow, private rows and their charges|
|Balance, Application|Sum root inequalities, cancel equality terms, retain lower-bound signs, charge crossing marks once, prove price_bound, full_bound, slice_bound and no_slice|
|Crossing, Cut|Full and induced excess, debt, the eight-edge cut on every witness, inherited live-set drops, terminal deletion and weighted fee loss|
|Comparison, Terminal|Lean 21 bridge, retained-colour comparisons and ordinary terminal payment|
|Excess, Eight, Family, Loss, Wide26|Concrete prices on the original host, packed loss bound and two-price exclusion|
|Selection|H32 objectives and conditional retained-case consumer|

The eight maximum multiplicities in order are 67 vertices, 435 bare edges, 435 marked edges, 10452 ordered units, 35912 slack, 67 repairs, 175071 receipts and one cut. The edge proofs sum both orientations and divide the degree bound by two. The raw/clip/repair arguments follow `order67_lower/Order67G11LowerRepair.md`. The cut contributes only in a slice. The objective is E against 103 for a full price. Otherwise it is `score` against 52104, using the same loss on both sides. In the weighted case the row reads `13 * (width3 + 3 * (loss - 1336)) ≥ 3 * (psi - bonus e)`. The ordinary case just requires `width3 + 3 * (loss - 1336) ≥ 0`.

## Checked numbers

The counts refer to historical columns. Lean checks all keyed columns and proves a bound on the actual cut separately. Zero-price rows may be omitted in the typed rates.

| File stem | Columns | Cuts | Prices | Gap | Rounding | Upper |
|---|---:|---:|---:|---:|---:|---:|
|26_excess|21419|0|742|−984138998|200412|−983938586|
|26_e8|30015|8596|782|−68139983565|39010|−68139944555|
|26_e30|45989|24570|826|−58292640885|201576|−58292439309|
|27_excess|21419|0|741|−842120175|33717|−842086458|
|27_e8|29629|8210|787|−17829801749|32981|−17829768768|
|28_excess|21419|0|744|−693261801|194923|−693066878|
|29_excess|21419|0|732|−531647859|23198|−531624661|

There are 403 equality rows in the first full system and 407 in the first slice, with 1,613 lower bounds in both. The name e8 means even e from 8 through 14, with 21 ≤ T ≤ 67−H, 14T ≤ 48e and e ≤ D ≤ 5T. `terminal14` proves colourability after any active deletion under the stated witness conditions. `e8_cut` selects one deletion, with cut numerators at most −5 and −10 at 26 and 27. `one_row` uses exactly that vertex. Its loss may improve on the historical prefix maximum.

### Wider 26-high cut

The published e30 range is 30–48. Keep every rate and replace its cut allowance of 26 by 43457142903. For each of the 98,224 mode-0 even rows, `loss_bound` checks

```math
7(L-D) \le 3T + 9e - 107.
```

Thus the cut expression
`3900000000(L−D) − 1671428571T − 5014285714e + 103071428571`
fits the new allowance for the entire domain 21 ≤ T ≤ 41, even 8 ≤ e ≤ 102, 14T ≤ 48e and e ≤ D ≤ 5T. The larger allowance leaves a corrected upper bound of **−14835296432**. `wide_checked` reuses all non-cut theorems. `wide_cut` uses the full-price conclusion before looking up the loss. This calculation certifies the envelope of the emitted integers. The deletion recurrence associating a valid loss to the graph remains a separate obligation.

## Remaining mathematical inputs

The first gap on a capped K₄-free original graph is in the local root estimates. `completedLinks` supplies saturated links and retention. `Contacts.inputs` uses the following unpriced hypotheses.

* `Anchors.eleven_thirteen` proves the eleven-anchor bound and strengthens it at thirteen. `Anchors.twelve` reduces the remaining case to `Contacts.noPure`, which must rule out a pure degree-twelve vertex with exactly six high bare neighbours.
* `Contacts.five` needs three high bare contacts at an active vertex of bare degree five.
* `Pay.Floors` needs the basic clipped outsider bound at b ≤ 8 and both heavy residual bounds at b ≥ 9. `Pay.FuelSplit` needs the private assignment or reverse-six alternative at a tight low degree-thirteen root. Subsequent allocation, exchange, reverse credit and mass bounds are checked.
* `Pure.Lifts` needs private contact at least 148 for a pure eleven with six zero outsiders, 150 with at least seven and 168 for a pure twelve with three. `Pure.of_lifts` derives the priced private rows.

For the deletion domain every original minimal witness Q must have order N ≥ 21 and 14N ≤ 48F, with F = exc Q. `live_density` transfers these bounds to noncolourable restrictions with at most 41 live vertices. No original high count is transferred to a restriction.

For the ordinary 26-high route Lean 24 should give `Live26 G k`. Its conclusion is `DeletionRow G k false (loss26 G)` after 21 ≤ T ≤ 41, even 8 ≤ e ≤ 102, 14T ≤ 48e and e ≤ D ≤ 5T have been established. Alternatively supply `Paid G k (loss26 G)` on those states. `live_of_paid` uses Lean 21's `ComparisonFloors.Nine` and `Elementary` through `terminal56`. The missing argument includes deletion choices, payments and terminating comparisons. For the independent e8 proof `weighted66` gives `Weighted66` from the same two floor hypotheses. `Trim.of_deficit` reduces `Pair66` to the retained-colour construction when six times the deleted vertex's crossing count fails to cover the star and leaf saving.

## Historical inventory and H32

`Inventory.csv` records domains, source paths, hashes, dimensions, objectives, prerequisite prices, graph obligations and kernel status. Host status stays open while graph hypotheses remain. The inventory preserves the historical subdivision even where a new cut spans multiple slices.

| Route | Prices | Columns |
|---|---:|---:|
|26–29 shared (6 + 6 + 5 + 13)|30|1,180,098|
|30 shared|6|275,183|
|31 shared|11|464,158|
|32 upper, boundary and final (8 + 7 + 15)|30|1,125,181|
|Conditional total|77|3,044,620|
|Additional 31 fallback|8|315,419|
|Additional 32 final fallback|35|1,315,918|
|Three complete noncolourable logs|120|4,675,957|
|Separate H31 intermediate checks|5|196,071|

The eight H31 extras are D, W, low and bare at each of e14 and e16. The 35 H32 extras are 01–32 and 36–38. The final shortcut keeps 33–35 and 39–50. Small, Large, Exterior14, Prices14 and Prices32 remain separate checks. The replay uses isolated workers for the source trees under `order67_lower` and `order67_lower33`.

The shortcut requires the original order floor, strict density, individual rank and spanning. `Exterior41.original_floor30` applies only to eligible original hosts with at least 30 highs. Its completed-host inputs are privateGroups, failure, survival and prices. No 26–29 proof uses it.

`Selection.exclude32` consumes K₄-freeness, Cap, marked noncolourability, exactly 32 highs, `OrderFloor G 27`, `RankBound G`, T < 2e, spanning of every witness when e ≤ 20, `data : Selection.Data G`, `Selection.GraphRows G data` and `Selection.Prices G data`. Lean 26 can use `Selection.fromScore` from `PriceInequality G c` to `SelectionRow G c`. Host results include `hinc`, `cent` and `crossing_degree`. All 30 retained price inequalities, including the prior weighted and legacy conditions, remain explicit. The sign check for fifteen final bounds does not establish those inequalities.

## Reproduction

Use Python 3, g++ with C++17 and Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Run from the checkout root.

```sh
python3 -B order67_lean/lowerprices/Inventory.py
python3 -B order67_lean/lowerprices/Inventory.py --replay
python3 -B order67_lean/lowerprices/check.py --inputs-only
python3 -B order67_lean/lowerprices/check.py
```

The last command builds the focused dependency closure with `-j1 -s65536 -DwarningAsError=true -DElab.async=false` in temporary directories. Set `LEAN` for the executable and `TMPDIR` for scratch space if needed. The driver follows the integration checker, hashes the shared sources and generated Lean modules and checks each axiom report. `--consumer-only OLEAN_ROOT` is an incremental import test against previously checked objects. Use the default command for an independent rebuild.

`Extract.py` checks each historical vector and reported gap, emits typed rates and checks groups of two keys against every partner via `decide +kernel`. Modules hold at most twelve keys. The packed lookup uses ten bits per debt. The generator checks mode-0 SHA-256 `232a26728a0d7cbd6d863ecf0a6ffa9fb9ffc2e2745b36567d1d385febf618e6`. Generated Lean files stay outside the checkout. `Negative.lean` tests the flow sign, tight vertex of degree 13 with b = 9, t = 8, k = 3, underestimated defect, missed multiplicity, wrong rounding and omitted key. The extractor also rejects a negative flow rate.

### Verification record

The historical replay passed in 228.9 s. The 160 generated modules took 957.53 s summed over successful serial invocations, with peak recorded RSS 673176 KiB. Memory pressure interrupted some initial runs. All 31 local Lean modules were rechecked serially in 52.78 s, then `check.py --consumer-only` with the checked output directory regenerated inputs and passed in 9.68 s. The 49 reports used only propext, Classical.choice and Quot.sound. This was a staged build. The import closure uses 47 shared modules, with six existing comparison objects reused after checking the pin and transitive source equality. No broad build was run.
