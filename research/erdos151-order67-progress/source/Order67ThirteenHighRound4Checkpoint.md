# Erdős 151 order 67, Round 4 checkpoint

## 16 December 2026 NZDT — restricted results above 25 highs

At `428b57df41642f07374f6e9652386b44ef642f76` the [two-heavy result](Order67G11Double.lean) covers all K₄-free graphs of order 67 with H ≤ 26 and at most two vertices of bare degree at least eleven. The [29-high results](Order67G11Frontier.lean) require the pointwise bound d + b ≤ 21, or any of the stated sufficient local or global independence hypotheses. The [proof guide](Order67G11Frontier.md) separates the cases. The unrestricted cutoff remains 25.

The combined Lean audit with precompiled imports passed on 820 project modules and 29,241 declarations. All 44 exact endpoint signatures and 55 independent arithmetic replays passed. The fresh build through 25 is tracked separately.

## 16 December 2026 NZDT — twenty-five high vertices

At `4a5f79b72daa6acad5405883582e0c0daeaee0da` the [original-graph proof](Order67G11TwentyFive.lean) gives a safe set of at least fourteen vertices and a clique transversal of at most 53 for every K₄-free graph on 67 vertices with at most 25 highs. A high vertex has at least six neighbours along edges in no triangle. Any counterexample at this order must have at least 26 highs. The unrestricted case remains open here.

The [proof guide](Order67G11TwentyFive.md) explains the two contact bounds, the weighted comparisons and the twelve deletion alternatives. The 35 noncolourable certificates cover all 312 combinations of an alternative and a count of vertices with at least eleven bare neighbours. Six additional certificates cover the colourable case. The proof uses no G15 hypothesis.

Both endpoint declarations passed Lean using precompiled imports. All 53 arithmetic replays passed against the frozen source tree. The independent source rebuild and transitive audit through 25 are tracked separately.

## 16 December 2026 NZDT — twenty-four high vertices

At `f74588564e61fbe4ecdfd76a6ebc85f7c5fa7ce6` the [safe-set and transversal theorems](Order67G11TwentyFour.lean) take just K₄-freeness and at most 24 highs. The [proof guide](Order67G11TwentyFour.md) explains the stronger contact bounds, the two comparison cases and the five alternatives for the deletion argument. This is a separate rank-free argument. It uses no G15 assumption.

The [frozen audit through 24 highs](Order67G11TwentyFourVerification.tar.gz) covered 576 imported project modules and 22,389 declarations. It checked 32 exact signatures, and all 45 independent arithmetic replays passed. These replays include all 125 population cases and 3,110,625 initial tuples.

## 16 December 2026 NZDT — two-stage verification and the twenty-three-high theorem

The [two-stage reduction](Order67G11Stages.md) now supplies every one of its lower-order graph inputs. At `32d55c7008328d008651f45adb7cc8a115186fe9` its [clean build and audit](Order67G11StagesVerification.tar.gz) covered 149 imported project modules and 4,545 declarations. It checked twelve signatures and four arithmetic replays. The original K₄-free and high-count hypotheses suffice in both final conclusions. The optional rank-based proof used a cached environment with [known differences from the source inventory](Order67G11Stages.md#reconstructing-the-rank-inputs).

The [extension guide](Order67G11BeyondFourteen.md) describes the [22-high](Order67G11TwentyTwo.lean) and [23-high](Order67G11TwentyThree.lean) theorems. The [audit at 22](Order67G11TwentyTwoVerification.tar.gz) at `7d0c58a56ffb2d97945de3c0c24e9b7b7bb10559` covered 392 imports and 12,766 declarations with hash-checked reuse from prior builds. The evidence includes 28 exact signatures and 32 arithmetic replays. The [frozen audit through 23 highs](Order67G11TwentyThreeVerification.tar.gz) at `e7251c3a68dfce6eb84428fdfaf42b75650022d2` covered 480 imported project modules and 15,894 declarations. It checked 30 exact signatures, and all 39 independent arithmetic replays passed. The proof uses the [21-vertex and 88-edge core proof](Order67G11CriticalCore.md) and a verified deletion argument. The conditional G15 proposal remains separate.

The [frozen audit through 21 highs](Order67G11TwentyOneVerification.tar.gz) at `bdedb6d498364fbd642b2709cbe7f05be0accc2f` covers 304 imported modules and 7,702 declarations. The archive includes 18 endpoint types and 25 arithmetic logs.

## 15 December 2026 — unconditional thirteen and fourteen

See [the proof and reproduction guide](Order67G11Proof.md) for the rank-free theorems and [the frozen verification archive](Order67G11ThirteenVerification.tar.gz) for the complete proof logs. Revision `b647b9b89019bf3accd7facd36241f80182e0bd0` proves both the safe-fourteen and transversal-at-most-53 conclusions directly from K₄-freeness and the indicated high-count bound. The clean rebuild and transitive axiom audit covered 116 imported modules and 3,617 declarations. No numerical premise remains in those endpoints.

The following records describe earlier revisions and their then-outstanding inputs. The later proof establishes row D and the degree-ten ceilings. It also gives a direct proof without a rank split.

## Historical record of the conditional G12 integration

Proof revision `c586f5ca4c6f5ddb0baa65e832604bd343f333e1`, based on `d4cfde3b34a08982a958e00cdf6e038f507f012d`.

At this revision the unconditional cutoff was twelve highs. Rank twelve is excluded at thirteen highs. Ranks ten and eleven supply the common bare-degree ceiling ten in the new conditional argument. The latter still allows grade ten. No G15 cutoff follows.

### Original graph theorems

Each theorem below takes an original K4-free graph on Fin 67 with at most thirteen highs. The conclusions are a safe set of size at least fourteen and, for the transversal counterparts, clique transversal number at most 53.

* `safe_fourteen_thirteen_high_of_weighted_rows` uses the cap-12 order ceiling 59 and row A.
* `safe_fourteen_thirteen_high_two_stage` and `transversal_thirteen_high_two_stage` use the cap-11 order ceiling 52 and rows A and B. The graph theorem `exclude60` and the restriction theorem `ceiling59` prove the intermediate cap-12 ceiling. Alternatively `ceiling59_of_wide` uses only row C.
* `safe_fourteen_thirteen_high_wide` and `transversal_thirteen_high_wide` use only row D on reduced graphs. This is the shortest current list of graph premises in this approach.

In all cases the graph class consists of finite labelled K4-free graphs with the indicated safe cap, at most thirteen vertices of forbidden degree at least six, and forbidden degrees at most ten. A ceiling bounds the order of every graph in the class. Each row bounds **100e − 31M** from below in increasing order, with at most twelve highs required of the graph at the first order only. Reduced graphs have a triangle witness on every marked edge. The adapter `weightedRows_of_reduced` allows each weighted input to be proved only on reduced graphs.

| Row | Safe cap | Orders | Required floors |
|---|---:|---|---|
| A | 12 | 55–59 | 20461, 22748, 24081, 25519, 26704 |
| B | 11 | 48–52 | 16726, 17018, 19339, 20757, 21751 |
| C | 11 | 48–53 | 16726, 17018, 19339, 20757, 21751, 23882 |
| D | 12 | 55–60 | 21550, 22750, 24060, 25160, 26200, 28350 |

The wide scan includes every child order through 66. For a child larger than 60, restrict to any 60 vertices, preserving both labels and the safe, high and forbidden degree caps. The identity 100e − 31M = 69e + 31B shows that restriction cannot increase the potential. Thus 28350 also applies at orders 61–66. The same argument extends C through 59. Neither wide scan requires an order exclusion. None of these arrays is asserted as an unconditional graph theorem.

### How the sums connect

`SharedRoot` keeps the saturation witness, maximum independent set, embedding and selected image, the same graph reindexed onto the marked neighbours, and the true deletion order, safe-cap drop, high loss and both profile inequalities. The zero-link case uses the empty set. A triangle witness rules out marked degree one.

`physical_exclusion` fixes one such family. The deletion aggregate uses its actual residual bound. The contact sum uses the reindexed extensions, via the generalized local charge floor, clipping bounded by the raw contact count and `raw_all_le`. Hence the total contact contribution is nonnegative without the high-pair correction. The joint comparison uses 138a ≤ 200c and replaces the two link terms together. The finite row checks need no local contact test, either high-contact score or arbitrary retained-set floor. For at most thirteen highs the population maxima are −114 for A, −124 for B and C, and −30329 for D.

Restriction preserves both labels. Each unwitnessed marked edge removed subtracts exactly 69 from the potential. The inherited forbidden-edge cap at order 55 with twelve highs is 167. This cap alone does not sharpen the old two-coordinate adapter, as e = 254, M = 113 already gives 21897 within the cap.

### Remaining semantic work

The replay in `Order67Generalisation12ElementaryReplay.py` feeds the 468 checked-in Lean profiles to the G11 elementary integer verifier, checks its full transcript, then compares the K = 13, forbidden cap = 10 entries to A, C and D. At cap twelve the six numerical entries are 21876, 23125, 24401, 25746, 27174, 28678. At cap eleven the first exclusion is 54, which explains the extra order in C. This replay uses the elementary branch and does not require the published-input tables. It does not prove these bounds on graphs.

The companion `Order67Generalisation12Reachable.tsv` gives the conservative predecessor list for D in the elementary K = 13, forbidden cap = 10 replay. Each finite value is a certificate target for 100e − uM at the stated weight u. The six targets use weight 31. Other rows keep all slope inputs to the joint integer projection and every positive support entry. An excluded order accounts for omitted supports at or above that order. The list can overcount where the verifier returns early. It omits the separate triangle-free recurrence and catalogue construction.

To close the wide endpoint, prove row D. The open G11 obligations include completeness and transport for maximal triangle-free links, semantic validity of the distributions in the weighted recurrence, the colourable and noncolourable branches with their elementary base bounds, and induction through the needed predecessor rows. No published theorem, catalogue coverage assertion or numerical replay was installed as a Lean axiom.

### Verification scope

Lean 4.33.1 compiled the changed proof files against cached imports. The transitive axiom audit passed for 116,501 constants in 5,222 imported Order67 modules with the allowed set `propext`, `Classical.choice` and `Quot.sound`. The separate source-only import check resolved 6,062 project sources including Mod and the changed targets. The full source dependency closure has **not** been rebuilt. The theorem hypotheses above remain open regardless of the axiom report.

`Order67Generalisation12Verification.txt.gz` records the proof revision, source and log hashes, build commands, exact theorem types, imported module counts and the numerical replay. Its SHA256 is `d2a66977e66cbc71040ba92e1a10d2f0000e773cc8ff02890e816c4f953e2e62`.

The historical Round 4 module artifact ends with 3,112 modules and 63,491 constants. The direct checkpoint artifact covers 65 project sources and 97 reports. The historical claim of 3,143 modules and 63,752 constants was not supported by that stored artifact. The new imported-module audit has a different scope.


## Historical checkpoint, 14 December 2026

### Generalisation route: G12 high-incidence identity

The assembly target is now the generalisation route (G11-G15) rather than the rank-by-rank `excludeTen`/`excludeEleven` split. It proves safe-cap-13 order bounds uniformly in the high count, so `highCount = 13` is covered by the same argument as the higher-cap cases.

`Order67Generalisation12EIdentity` formalises the first of the three global G12 score identities. With `H` the set of vertices of bare degree at least six, `t_v` the number of high bare neighbours of `v`, and `i_v b_v` the bare degree at a high and zero at a low, it proves

- `sum_highBareContacts_eq_sum_highDegreeIndicator`: `∑_v t_v = ∑_{v high} bareDegree G v`, by counting the ordered bare incidences with a high endpoint from either end;
- `sum_highIncidence_eq_zero`: `∑_v (t_v - i_v b_v) = 0`.

The same file supplies `highSet`, `highBareContacts`, `highDegreeIndicator` and `highIncidence`, matching the `E_v` of the G12 weighted count.

`Order67Generalisation12GlobalArithmetic` formalises the arithmetic step that consumes the three global inequalities. For the stage coefficients `a=2`, `c=2`, `g=7`, `ell=28`, if the local score decomposes as `z_v = 2 r_v + 200 C_v + 700 D_v + 5600 E_v`, then `0 ≤ ∑ r`, `∑ C ≥ -2H(H-1)`, `∑ D ≥ -2H(H-1)` and `∑ E = 0` imply

`0 ≤ ∑ z + 3600 H(H-1)`.

This isolates the remaining graph content to exactly the two counting inequalities for `C` and `D`; the stage scan and `no_nonnegative_population_of_main_stage` then supply the H≤13 contradiction.

`Order67Generalisation12ContactCount` formalises the forbidden half of the `C` count. With `X_v = univ \ insert v (N v)` the outsiders of a root, it proves

`∑_v ∑_{x∈X_v} bareContacts G (N v) x = ∑_y (d_y − 1) · bareDegree G y`.

The proof expands the bare contacts into the forbidden link, swaps the root and outsider sums, and evaluates the remaining root sum on a bare edge `xy` as the link `(N y) \ {x}` of size `d_y − 1`.

`Order67Generalisation12NonedgeCount` supplies the marked-link base: for a finite simple graph `F`,

`#F.edgeFinset + #Fᶜ.edgeFinset = (Fintype.card V).choose 2`.

Thus the saturated-link term `C(h,2) − m` is the complement-edge count of the link, which is where the useful marked contacts (distance-two pairs) live.

`Order67Generalisation12DistanceTwo` closes the marked-link bound. With `distTwoPairs F` the orderered distinct nonadjacent pairs having a common neighbour in `F`, it proves

`#(distTwoPairs F) ≤ 2 * #Fᶜ.edgeFinset`.

The proof embeds the distance-two pairs into the ordered nonedges and uses `SimpleGraph.two_mul_card_edgeFinset` for the complement graph. After halving the ordered count, the useful marked contacts are bounded by `C(h,2) − m`.

`Order67Generalisation12PairRemoval` adds the high-root correction. With `H = #(highSet G)` it proves

`#(nonadjacent ordered high pairs) ≤ H(H−1) − ∑_{y high} t_y`,

where `t_y` is the number of high bare neighbours. The proof counts the ordered distinct high pairs as `H(H−1)`, identifies the bare-adjacent ordered pairs with `∑_{y high} t_y` by a fiber count over the first coordinate, and embeds the nonadjacent pairs into the complement of the bare pairs.

`Order67Generalisation12ScoreAssembly` performs the final `C`/`D` arithmetic.  Given the contact double count `Λ ≤ F + M − P + 2P₂` with `P₂ ≤ H(H−1)`, the per-root bound `L ≤ Λ`, and `C = F + M − L − P` (and the same shape for `D`), it proves `∑C, ∑D ≥ −2H(H−1)`.  The remaining graph input is exactly the contact double count; the numerical stage and the population scan are already sealed.

`Order67Generalisation12ContactObjects` fixes the per-root contact objects: `contactB` (forbidden contacts into `N(v)`), `commonNeighbours`, `contactU` (nonisolated common neighbours), and `contactLambda2 = min 4 (2B + U)` (twice the clipped `λ`).  It records the clipping bounds `contactLambda2 ≤ 2B + U` and `contactLambda2 ≤ 4`.

`Order67Generalisation12ContactIncidence` adds the markedness bridge for the contact incidence: if `y` is a common neighbour of the root `v` and outsider `x`, and `z` is another common neighbour adjacent to `y`, then both `v` and `x` are marked neighbours of `y`.  This is `not_bare_of_common`, `common_witness_marked` and `contactU_witness_marked`, the structural fact that turns `contactU` into the per-vertex distance-two count in the marked link.

`Order67Generalisation12ContactBijection` formalises the cyclic incidence bijection.  With `contactLeftSet` the rooted triples `(v,x,y)` and `contactRightSet` the per-link triples `(y,v,x)`, the swap `(v,x,y) ↦ (y,v,x)` is a bijection, so `#contactLeftSet = #contactRightSet`.  The witness `z` makes the two non-bare conditions automatic (`not_bare_of_common`).  The remaining step is the fiberwise identification of the two triple sets with `∑_v∑_{x∈X_v} contactU v x` and `∑_y #(distTwoOrdered y)`.

`Order67Generalisation12ContactFiber` completes that identification.  It defines the explicit outsider set and the ordered distance-two link set, proves each rooted fiber has cardinality `contactU v x`, each per-link fiber has cardinality `#(distTwoOrdered y)`, and concludes the incidence identity

`∑_v ∑_{x∈X_v} contactU v x = ∑_y #(distTwoOrdered y)`.

The pinned aggregate reports `expected 3642 present 3642 missing [] bad [] errors []`. The expanded import check resolves 6,043 local sources. The stored changed-module audit covers 63,491 constants in 3,112 modules, with only `propext`, `Classical.choice` and `Quot.sound`.

### Tight four-contact grade-nine profile

`Order67ThirteenHighTenNineFourTight` compiles with the pinned compiler. In the original rank-ten counterexample, take a grade-nine high `x` with `bareContacts G H x = 4` and a non-bare adjacent high `y`. The set `J = bareRow G x ∪ {y}` is an independent ten, and `rank_ten_original_nine_four_tight` proves `(J∩H).card = 5`, `∑ v∈J∩H, bareDegree G v = 45`, and `bareDegree G v = 9` for every `v ∈ J∩H`. It also proves that every `v ∈ J\H` has `bareDegree G v = 5`, that `effective G J = 63`, and that every exterior `z ≠ x` has `bareContacts G J z ≤ 2`.

The proof applies `retained_grade_cost` to `J` for the lower bound on the selected high grades and the grade-nine ceiling for the matching upper bound. The raw bare-degree identity and the effective floor then give the total `70`: `x` is exterior to `J` with all nine bare contacts retained, so its excess term is exactly `9-2=7`, which saturates the total together with the grade bounds on the five selected highs and five selected lows.

`rank_ten_original_nine_four_triangle` records the structural consequence. The two non-bare neighbours of `x` and `y` coincide in a non-bare triangle `x,y,w`; `w` is high, each of `x` and `y` has degree `11`, and each non-bare neighbourhood has exactly two vertices. The tight profile is arithmetically saturated, so excluding this branch still needs a global structural argument.

The pinned aggregate reports `expected 3622 present 3622 missing [] bad [] errors []`. The expanded import check resolves 6,032 local sources. The changed-module audit passed for 63,661 constants in 3,132 modules, with only `propext`, `Classical.choice` and `Quot.sound`.

Commands used were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py`, and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family16-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family16-all-constants`.

### Four-contact grade-nine profile and non-bare cap

`Order67ThirteenHighTenNineFourExact` and `Order67ThirteenHighTenNineNonbare` now compile with the pinned compiler. At independence ten, a grade-nine high with exactly four high bare contacts has exactly five ordinary low contacts, all of them bare: `rank_ten_original_nine_four_exact` gives `ordinaryContacts G (lows H) x = 5`, `spokes G H x = 5`, `(bareRow G x ∩ H).card = 4` and `(bareRow G x \ H).card = 5`. The low part of its bare row and its low-neighbour set therefore coincide, so `nonbareOrdinary G x` contains no low vertex (`four_contact_no_nonbare_low`).

The non-bare neighbourhood of any grade-nine vertex is controlled independently of the contact count: `grade_nine_nonbare_clique` proves it is a clique with at most two vertices, because two non-adjacent non-bare neighbours together with the nine-vertex bare row would be an independent eleven-set. Consequently `grade_nine_degree_le_eleven` gives `G.degree x ≤ 11`. In the original rank-ten counterexample `rank_ten_original_nine_four_nonbare` combines this with the four-contact profile: all non-bare neighbours of such a vertex are high, they form a clique of size at most two, and the local degree is at most eleven. The four-contact branch therefore has at most two ordinary-high neighbours and needs no larger local search.

`rank_ten_original_nine_grade` now derives its grade-nine clause directly from `rank_ten_original_nine_at_least_four`, so the three-contact endpoint construction is vacuous and no longer used by the cutoff consumer. The pinned aggregate reports `expected 3620 present 3620 missing [] bad [] errors []`. The expanded import check resolves 6,031 local sources. The changed-module audit passed for 63,638 constants in 3,131 modules, with only `propext`, `Classical.choice` and `Quot.sound`.

Commands used were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family15-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family15-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.

### Grade-nine three-contact rows eliminated

The seventeen `Nine*` modules added after `c28c05f95` now compile with the pinned compiler, together with the already tracked `NineTwoSwap`. They give `NineRow.mate_column`, `mate_sum`, `rich`, `odd`, `three_swap`, `low_mate_bound`, `no_excess`, `mark_spokes`, `mate_loss`, `mate_sparse`, `low_clique`, `shared`, `no_high_triple`, `slot_sum`, `balance`, `pair_pure`, `other_column`, `NineRow.impossible` and the headline `rank_ten_original_nine_at_least_four`. In the original rank-ten counterexample every grade-nine vertex has at least four bare high contacts. This eliminates the three-contact grade-nine branch that `RankTenNineGrade` and `nine_three_endpoint` were built around, so the remaining grade-nine problem has four or more high contacts. `NineRow.impossible` is the contradiction for a nine-row of width five with three high contacts.

The chain is imported through `Order67ThirteenHighTenNineThreeImpossible` in `Mod.lean`, and all 25 new declarations have direct `#print axioms` entries. The pinned incremental aggregate passed 3,614 named transitive reports. The changed-module audit checked 63,621 constants in all 3,129 changed modules since `5b657996`, with only `propext`, `Classical.choice` and `Quot.sound`. The expanded import check resolved 6,029 local sources. The two elaboration errors in `NineBalance` and `NineThreeImpossible` were repaired before this freeze.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family14` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family14-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family14-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.

### After c28c05f95, retained grade-nine probe

Remote HEAD verified against the local commit. New direct checks in TenSlack give `NineRow.mate_column`, `NineRow.mate_sum`, `NineRow.rich`, `NineRow.odd`, `NineRow.three_swap`, `NineRow.low_mate_bound`. For an independent ten J of width five retaining eight contacts of an exterior high x with d=3, under the grade-nine ceiling and the established row bounds, the five highs have grade sum exactly 44. Four have grade nine and the other has grade eight, at least seven ordinary low neighbours, and one, three or five bare high neighbours. Their total U of ordinary low contacts is 31 or 32. If S is their total low spoke count, 64+S≤3U. The three-contact root now has a sharply restricted enlargement.

Next use D equal to 20 minus the sum of the five high mate counts. Each mate is an exterior low with a bare selected high and one other selected contact. Each selected low i with a private neighbour has independent mates. Two nonadjacent mates at i force both directed slots between their distinct bare high anchors to be absent, by the checked three-swap. Thus three independent mates cost six slots. With D≤5 this bounds mates at i by two if there is a private neighbour and by four otherwise. The retained grade sum 44 leaves no bare excess elsewhere, so the improved spoke estimate should give S≤20+2(U−28)−D. Since S≥27, this forces U=32, D≤1 and the unique grade-eight neighbour to have eight ordinary low contacts. Analysis of that last equality is in progress. The three-contact local nine endpoint is closed by the preceding section; the larger-contact endpoints are separate open routes.

### Audited grade-ten exclusion at independence ten

The pinned incremental aggregate passed 3,589 named transitive reports. The changed-module audit passed for 63,491 constants in all 3,112 changed modules since `5b657996`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The expanded import check resolved 6,012 local sources. The two lower-rank contradictions are still needed and the clean build remains separate.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family13` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family13-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family13-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### New consuming reduction

`rank_ten_original_nine_grade`, `safe_fourteen_of_thirteen_high_remaining_nine_grade` and `transversal_of_thirteen_high_remaining_nine_grade` compiled and passed their direct transitive checks. The consumers still require contradictions at independence ten with `RankTenNineGrade` and at eleven with `RankElevenNoTen`, the width and retention bounds and the stated counterexample cuts. The ten-side conditions that only concerned grade-ten roots have been removed from the active interface. The independent nine with at most one high is impossible under the grade-nine ceiling. The rank-ten low replacement lemmas `nine_mixed_cap` and `NineRow.two_swap` check in that regime. The updated G12 root completion transport checks too.

### Grade-ten exclusion on the original graph at independence ten

Direct pinned Lean builds and `#print axioms` now pass for `TenSlack.rank_ten_original_no_five` and `TenSlack.rank_ten_original_no_grade_ten`. For a simple graph on Fin 67 they require K4-freeness, highCount exactly 13, every Safe set of size at most 13, and indepNum exactly 10. They exclude the five-contact case and then every grade-ten vertex, giving `PrivateDegreeRows G H ∧ ∀ x, bareDegree G x≤9`. There is no further graph-shape, saturation, selected set or arithmetic hypothesis. The only transitive dependencies reported are propext, Classical.choice and Quot.sound.

The delicate equality is 5+4·6=29. The first attempted profile argument did not exclude it. The checked `general_slack` bounds missing private lows and third or later contacts by one at U=29. The checked `five_spoke_injection` then limits each selected high of grade at least nine to five low spokes. This contradicts 27 spokes if every selected high has grade at least nine. The remaining cycle profile has two tens and one unique grade eight. The two length-two walks force a second common ten, contrary to `five_second`. Terra's original four-plus-eight bridge and Luna's `four_nine_seed_saturates` give the grade-nine ordinary-low bound. The six- and seven-contact exclusions use `private_contradiction` with Terra's checked per-vertex bounds.

The independent rank-ten maximum-nine investigation has a checked endpoint for any grade-nine vertex with three bare high neighbours. Its row enlarges to an independent ten of width five retaining all three high neighbours and at least eight contacts, with selected high grade sum at least 44. No selected high can have a private exterior low. Terra has checked the local-nine bonus upper bound 18 and is investigating larger high degrees. Luna eleven has returned to the seven-vertex no-leaf case. Rank twelve remains excluded. Neither lower rank has been excluded in full.

Luna twelve also checked the 674 marginal certificates, their exact compression to the 468-profile table, and `maximal_graph_covered_by_root_completion`. The two public declarations in the previous profile replay expose the same table for this proof. Exhaustive catalogue coverage, recursion and the top graph premises of the generalisation packages remain separate obligations. The supplied finite replays alone do not prove the cutoff.

### Strict five-contact coverage and private exchange

Pinned direct checks now pass for `five_grade_ten_low_equality_profile`, `five_high_anchor_other_high_at_most_four`, `five_costly`, `five_strict_coverage`, `six_five_equality`, `five_pair_overlap`, `five_no_triple`, `five_second`, `four_plus_eight_original_exterior_degree_le_four`, `retained_grade_cost`, `private_high_cost`, `private_pair_cost` and `private_scalar`. In particular the original graph forces U≥29 at a five-contact ten and a six-five edge would give U=28. No such edge remains. The count of five-contact neighbours of the same type is at most two.

The new six- and seven-contact route uses B equal to the sum of selected high grades above five, k the number of selected highs, D their total bare high degree, g,d,u each selected high's grade, high degree and ordinary low degree, and p its number of private exterior lows. Raw retention gives B≥21. Spoke loss gives D+k≤B+3. The required low coverage is 16k≤52+Σ(u+p). One exchange gives p>0 only at g≤B−15. Two full private fibres at different highs admit a nonadjacent choice by K4-freeness and then their grades sum to at most B−9. Thus at most one full fibre has 2g>B−9. The resulting weighted arithmetic checks in `private_scalar`; the individual graph bounds and complete callers are being integrated. None of these working files has yet received the next aggregate audit.

### Five-contact exchange and overlap programme after a3f9cd1cc

Checked directly with the pinned compiler and permitted transitive axioms in TenSlack are `five_overlap`, `adjacent_disjoint_high`, `no_six_five_five`, `four_retained_high`, `four_nine_tens`, `private_choice` and `mixed_swap`. Terra checked `RankTenJoint.seven_pivot_high_excess_le_eight` and the double-low exchange privately. Luna twelve checked all 674 explicit marginal distributions by kernel evaluation. Catalogue coverage and the graph-to-recurrence implication remain open.

The next target is no grade-ten vertex with five high contacts at independence ten. For such a vertex x let P be its five high neighbours and U their total ordinary low degree. At U=28 Luna eleven is checking two private lows at every selected low and at most two row contacts per exterior low. By mixed exchange every bare low neighbour of a selected grade-nine or ten must also meet another selected high. Terra is checking the resulting four-neighbour bound. But some selected high has grade at least nine and at least five spokes by summing three times grade plus twice spokes. Thus expect U≥29. A six-five edge would force U=28.

For a grade-nine vertex with four high contacts and six or more ordinary low contacts, the width-four ten forces four grade-ten neighbours. The spoke loss equality should force all four to have five high contacts, with the eight other highs each meeting two of the four. Only complementary pairs can meet, and each pair occurs at most twice by overlap. This would exclude any other grade-ten neighbour of the four, impossible. Luna and Terra have the two structural steps.

Proposed finish after these bounds. Every five-contact ten needs a neighbour of grade at most eight since otherwise ordinary low degree totals at most 28. Hence at least two tens. Three five-contact tens around the same centre would have three size-five neighbourhoods in eight positions with a common point. Their pairwise intersection sizes sum to at least eight but every two sum to at most five by the exterior excess bound. Thus exactly two tens, unique grade eight, grade sum 46. Two tens sharing a centre must share exactly one more neighbour, of high degree at most two. Applying this to both two-step paths from one ten forces the same grade-eight neighbour and therefore the same opposite ten. This gives a forbidden second common ten. These last steps are pending Lean verification.

### Audited profiles of five, six and seven high contacts

The pinned incremental aggregate passed 3,499 named transitive reports. The changed-module audit passed for 62,961 constants in all 3,065 changed modules since `5b657996`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The expanded import check resolved 5,965 local sources. The two lower-rank contradictions are still needed and the clean build remains separate.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family12` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family12-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family12-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Combined profiles checked

`rank_ten_original_neighbour_profiles` and `original_maximum_spoke_bound` have been integrated into `safe_fourteen_of_thirteen_high_remaining_neighbour_profiles` and `transversal_of_thirteen_high_remaining_neighbour_profiles`. All four passed the pinned compiler and direct transitive reports. The two rank exclusions are still explicit hypotheses in these consumers. At rank ten the grade-ten vertices have five, six or seven high contacts. At rank eleven the maximum-set spoke loss is at most seven.

`TenSlack.five_unique_six` also checks. The edges between grade-ten vertices having five and six high contacts form a matching, using the opposite direction from `six_five_others`. A new investigation asks whether such an edge xy is isolated among grade-ten vertices. If a second five-contact ten z meets the five-contact endpoint y, then x and z share at least three high neighbours. Equality should force those common neighbours other than y to have at most two high contacts, contradicting the grade sum at z.

### Refined six- and seven-contact results

`TenSlack.six_five_others` proves that if a grade-ten centre has six high contacts and one is a grade-ten vertex with five high contacts, then the other five have at most four high contacts each. The two rows would otherwise share three highs, contradicting `five_six_grade` and the exterior bound. `rank_ten_original_six_refined` now gives bonus 21–24, exterior excess 4–7, D≤21, B≥17+E and at most one such five-contact neighbour. Bonus 24 requires its presence. It uses `six_pivot_four_nine_impossible` and the weight-seven row bound with the single possible penalty of three. The independent weight-nine proof `rank_ten_original_six_profile` gives the weaker B≤25 without that overlap.

Terra's checked `RankTenJoint.seven_pivot_high_excess_le_nine` uses `rank_ten_original_five_mate` in the opposite direction at seven contacts. Both conclusions are for the original rank-ten graph on 67 vertices with no four-clique, exactly thirteen highs, every safe set of size at most thirteen and the indicated grade-ten centre. The rank-eleven no-leaf Mantel transfer to the actual bare graph also passed. Its additional hypotheses are grade nine at every high, at most six low spokes and exactly two hub contacts per hub. It gives exterior sizes two, three or seven with the latter two having two or twelve induced edges respectively.

### Five-contact profile and seven-contact bound

`TenSlack.rank_ten_original_five_profile` checks with just the original rank-ten hypotheses for grade-ten x with five high contacts P. The sum of grades in P lies between 46 and 47, with one to three tens. There are at least 27 bare and 28 ordinary low contacts, counted with multiplicity. The proof uses the low-only private count, so it does not charge private outsiders at high anchors twice. `rank_ten_original_five_exterior` permits at most one exterior vertex other than x with three bare contacts to the row, and none with four. Its sum of excesses and selected low grade deficits is at most one. `rank_ten_original_five_mate` excludes an adjacent grade-ten seven-contact neighbour. If the neighbour has six high contacts instead, `five_six_grade` forces grade sum 46 at x. This leaves no spare exterior contacts above two and should force uniqueness of the five-contact neighbour at that six-contact centre.

The seven-contact case now has Terra's original graph `RankTenJoint.seven_pivot_high_excess_le_ten` checked under the same hypotheses. At six contacts the lead has checked the weighted inequality and a row cap with weights nine and two. A refinement combining the five-six overlap and the four-contact grade-nine exclusion is in progress.

The separate q55 route now includes six kernel checks over 468 literal profiles and the final rounding calculation. Graph coverage of the literal list, the marginal conditions and the child-column inputs remain independent obligations. A diagnostic search on high-only rank-ten data found relaxed patterns with two or four grade-ten vertices of high degree five. These do not certify actual counterexamples.

### After the seven-high publication

Remote branch HEAD verified at `46436a847617af912f0c64b22792575d7727e5a0`. Since the freeze, `TenSlack.spoke_balance` and `maximum_spoke_loss` have checked. At a maximum independent set the sum of high spoke deficits from seven, low grade deficits from five, exterior high contact shortages below two and exterior high contacts into selected lows is at most thirteen at independence ten and seven at independence eleven. For a grade-ten centre with five high contacts, `four_miss` and `five_private` check. No exterior low may have just one ordinary contact to the row if that contact is a high. Replacing the high would force an independent ten of width four with at least nine centre contacts, while the removed high misses the four retained highs. This overspends the cross budget.

The next tests are a low-only private fibre count and a bound of 28 ordinary low contacts on the selected five highs. The spoke budget gives 27 bare low contacts. These should confine the sum of their grades to 46 or 47. Terra reports `seven_pivot_high_excess_le_eleven` for the seven-contact centre. Luna eleven has the abstract and physical Mantel transfer, with the size 2/3/7 cases pending. Luna twelve reports checked rounding from six explicit minimum bounds, with the 468-profile replay pending.

### Audited exclusion of eight high contacts at grade ten

The pinned incremental aggregate passed 3,455 named transitive reports. The changed-module audit passed for 62,639 constants in all 3,033 changed modules since `5b657996`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The expanded import check resolved 5,933 local sources. The two lower-rank contradictions are still needed and the clean build remains separate.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family11` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family11-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family11-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Consumer checked

The pinned incremental compiler passed both `safe_fourteen_of_thirteen_high_remaining_seven_high` and `transversal_of_thirteen_high_remaining_seven_high`. Their two remaining inputs are rank-ten and rank-eleven contradiction proofs under the counterexample assumptions and the additional cuts in `Order67ThirteenHighSevenHighCutoff.lean`. The new `RankTenSevenHigh` bound is derived internally. The clean reconstruction targets the earlier two-rank theorem, not this incremental consumer.

### Original rank-ten eight-contact branch closed

`TenSlack.eight_impossible` and `TenSlack.rank_ten_original_grade_ten_high_contacts_le_seven` passed the pinned Lean compiler with only propext, Classical.choice and Quot.sound. For a graph on Fin 67 the hypotheses are clique-free at four, exactly thirteen high vertices, a cap of thirteen on every safe set and independence ten. Every grade-ten x then has at most seven high bare neighbours. Together with the earlier grade-five lower bound on the number of high neighbours this leaves five, six and seven. The case without a grade-ten vertex has maximum grade nine. Rank eleven is still open and rank twelve is closed.

The checked combination uses `RankTenJoint.eight_pivot_grade_sum_le_twenty_two` (Terra), `TenSlack.eight_seven_trigger` and the original weight bound. At E ≤ 6, `TenSlack.six_excess_impossible` selects the second high neighbour of the seven. Its grade-nine row sees the omitted vertex and another pivot neighbour. Any width-five enlargement keeping those three highs incurs extra excess at x by `nine_blocked_triple`. Otherwise E ≥ 7 forces B=22, E=7 and D≤17 and `thin_exchange_impossible` applies.

The independent G12 q55 semantic transfer now derives the bare edge cap 179 from the child profile. It still assumes the two affine bounds at slopes 30 and 35. The rank-eleven Mantel count checks under the abstract triangle-free hub partition and nonhub degree bounds, with transfer to the original high graph still in progress.

### Exchanges below bonus 23

The original-graph `TenSlack.eight_seven_trigger` checks under just the counterexample assumptions at rank ten, given a grade-ten x with eight high contacts. A row with d=4 and either g=8 with seven ordinary low contacts or g=9 with six would yield an independent ten retaining the entire row by `four_seed`, impossible by `four_cap`. Outside those rows and the seven trigger, the pointwise inequality 11(g−5)+5l ≤ 60+3d is kernel-checked by `EightExterior.trigger_scan` and `trigger_ok`. Summation contradicts B ≥ 15+E and D ≤ 10+E with E ≥ 6. The exchange forces every d ≤ 3.

`TenSlack.thin_exchange_impossible` has passed Lean for E ≤ 7, D ≤ 17, B ≥ 22, adjusted low sum ≥ 60, physical no-pivot rows and every d ≤ 3. Two degree-three rows force the omitted vertex to have two selected and two pivot contacts. Its loss at least one lets `nine_costly_triple` force four distinct grade-eight neighbours against the upper bound three. Terra's `RankTenJoint.grade23_profile_terminal_impossible` also passed. The remaining E ≤ 6 case has checked `TenSlack.selected_star` and `nine_blocked_triple`. Their graph transfer and the combined seven-high ceiling are in compilation. No unconditional rank-ten contradiction follows from a ceiling alone.

### Checked grade-23 profile and next exchange

The canonical pinned checks passed for `TenSlack.grade23_profile` and `grade23_columns`. In the original rank-ten graph (four-clique free, thirteen highs and safe cap thirteen), let x have grade ten and eight high contacts P, and assume their grade bonus is at least 23. There is exactly one (high contacts, grade) pair (1,8), four (2,7) and three (3,9). The four sevens have at least nine low ordinary contacts after the purity deduction. D is exactly 18 and every exterior high has at least two contacts into P. `selected_grade_bounds` and `selected_grade_eq` checked for the four-high independent ten containing x. Terra is connecting the equality and partition lemmas.

At bonus 22 the new `EightExterior.grade22_thin_data` needs D ≤ 17, low sum at least 60, no-pivot physical rows and all high-contact counts at most three. It forces at least two degree-three rows, a seven exchange and at most three degree-two rows of grade at least eight. `TenSlack.nine_costly_triple` now excludes a degree-three high of grade nine adjacent by bare edges to three distinct highs with losses at least 3, 1 and 1, where the first two have grades at most seven and eight and high-contact counts at least two. Work continues on using that result twice at the omitted high. The branch with four or more contacts needs a different argument.

Luna twelve reports `q55_floor_from_two_affine_rows` checked, conditional on m ≤ e, e − m ≤ 179 and affine floors 22001 and 21410 at slopes 30 and 35. These last two are still semantic obligations. Luna eleven is proving the degree identities needed by the Mantel reduction.

### Post-publication proof frontier

Remote HEAD verified at `6bff0a8a152ee70480c9a43b21259fe48a32033c`. The new local `EightExterior.point_scan` is kernel-decided with no axioms. `point_ok` and `grade23_thin` passed the pinned compiler. If the eight-high bonus is 23, every selected high has at most three high contacts by the two physical exchange bounds and the pivot exclusions. The next obligations are the exact 1/4/3 degree histogram and its original-graph transfer. Terra is proving the omitted-high geometry, and the lead is checking the grade bounds on the other three selected highs. The equality case needs at least two contacts per exterior column, since grades 8,9,10 with degrees 1,3,5 otherwise pass the sum test. Luna eleven reports a checked Mantel count with exceptional cases remaining. Luna twelve continues the child-floor bridge.

### Audited grade-seven exchange and eight-high budget

The pinned incremental aggregate passed 3,399 named transitive reports. The changed-module audit passed for 62,357 constants in all 2,997 changed modules since `5b657996`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The expanded import check resolved 5,897 local sources. The two lower-rank contradictions are still needed and the clean build remains separate.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family10` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family10-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family10-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Grade-23 consumer checked

`RankTenJoint.eight_pivot_grade_sum_le_twenty_three` uses the physical seven-row cap to force an actual grade-eight pivot at bonus 24 and then applies `TenSlack.no_pivot`. The combined `RankTenJoint.rank_ten_original_eight_twenty_three` discharges the excess hypothesis. For any grade-ten x with eight high contacts in the rank-ten counterexample it gives B ≤ 23, E ≤ 8 and D ≤ 18. Equality E = 8 forces bonus 23, total raw excess ten and both selected lows of grade five. `safe_fourteen_of_thirteen_high_remaining_exchange` and `transversal_of_thirteen_high_remaining_exchange` passed with the two outstanding contradictions. They also use `rank_eleven_original_no_ten` for the grade-at-most-nine case.

`TenSlack.six_exchange` uses an independent triple in the triangle-free marked low link at a (d,g) = (2,6) pivot with at least ten ordinary low contacts. `six_row_cap` bounds the sum of (d−3) truncated at zero over P by two. At the grade-seven exchange `seven_zero` reduces this sum to zero. A four-contact row cannot meet the omitted high while that high sees two selected highs, because the two adjacent vertices need disjoint contacts. Avoiding the omitted high costs an extra unit of excess. At grade nine, `nine_two_sevens` forbids a high with exactly three high bare contacts from having two grade-seven neighbours if one has at least two high bare contacts. This last proof counts all the low contacts to the grade-nine root and both selected row losses.

The next target at bonus 23 is one row with (d,g) = (1,8), four (2,7) and three (3,9). The arithmetic proof and Terra's graph transfer are in progress. Luna eleven is checking a Mantel argument on the exterior of the six-spoke hubs. The H13 weighted scan has passed a canonical source replay against the cached compact checker.

### Nine-set exchange at rank ten

Verified publication `99dc1063372fb65854b9290f5b5513ecfdfac026` contains 3,369 named reports and a transitive audit of 62,188 constants in all 2,978 changed modules. For clarity, the earlier rank-ten degree-ten ceiling is already eight high contacts by `RankTenJoint.rank_ten_original_grade_ten_high_contacts_le_eight`. The earlier nine-contact statement for general vertices was weaker.

The post-freeze `TenSlack.cross_budget` works at rank ten because a grade-ten high must see at least five high neighbours to pay its high-grade bonus of at least 21. `TenSlack.seven_seed` chooses an independent pair among actual nonbare lows for a grade-seven high u with two high bare neighbours and at least eight ordinary low neighbours. `seven_exchange` forces an independent ten with four highs retaining both old highs. `narrow` bounds total excess by five if one retained high is the original eight-high grade-ten centre. `column_sum` and `seven_row_cap` then bound the sum of high degrees above three over the eight selected highs by one. `no_pivot` excludes the existing exterior terminal types directly. The key physical count is at least five excess at the pivot, five low contacts and three units of loss at the grade-ten centre, exceeding the available twelve. This direct proof bypasses the longer column certificates for this step.

The independent H≤13 version of the G12 finite scan passed with row maxima −9,648 and −19,788, giving global endpoint −154,236 when q55 is reduced to 21,897. The semantic child-floor vector at orders 55–59 is still required, namely 21,897, 24,184, 25,522, 26,967 and 28,471. The E67 estimates alone at cap twelve for all five give a positive endpoint 98,592. None of the imported numerical floors is being treated as a graph proof.

### Audited bonus bound and low-spoke restrictions

The pinned incremental aggregate passed 3,369 named transitive reports. The changed-module audit passed for 62,188 constants in all 2,978 changed modules since `5b657996`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The expanded import check resolved 5,878 local sources. The two lower-rank contradictions are still needed and the clean build remains separate.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family9` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family9-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family9-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Seven-spoke refinements

`ElevenSlack.seven_companion_paid` and `seven_marked_types` passed. For a grade-eight high with seven low spokes, any nonbare neighbour either has grade eight and at least six low spokes or grade nine and exactly five. The forced local ten retains the companion, and its four highs have total grade at least 38. The grade-ten option contradicts the marked-neighbour bound. The grade-nine six-spoke option contradicts purity.

Under the additional hypothesis that all high grades are at most nine, `no_ten_six_retained` gives at most five selected low contacts on every independent ten, `no_ten_nine_seven` gives at most six on each independent nine and `no_ten_seven_missed` proves the common missed set of seven low spokes is a clique of size at most three. These results use the original graph, thirteen highs, safe cap thirteen, rank eleven and the proved six-spoke restriction above grade eight.

Terra is investigating a surviving scalar row at E=9, B=24, D=19. The row includes two highs with exactly two high bare neighbours, grade seven and ten ordinary low neighbours after the purity adjustment. The graph implication required to discard it remains open. The scalar row is not evidence of a counterexample.

### Sharp rank-ten pivot and broader purity conclusion

`RankTenJoint.rank_ten_original_eight_twenty_four` now checks. On a rank-ten counterexample with grade-ten x, eight high contacts P and bare row J, write B for the sum of grade minus five over P, E for high-column excess and D for the sum of high bare degrees over P. Lean gives B ≤ 24, E ≤ 9, D ≤ 19 and B at least 15 + E + the total grade deficit from five on the two selected lows. At E = 9 both lows have grade five, B = 24 and the full excess is eleven. The centre contributes eight to full excess and six to high-column excess. Terra is testing the equality case, with no solver result used in the proof.

`ElevenSlack.seven_enlarge` forces an independent nine-set containing seven low spokes to have exactly two highs and admit a one-step enlargement into a local ten with four highs, retaining six low spokes. `seven_companion_high` and `seven_marked_high` imply that all extensions of the bare row of an (8,7) high, including its marked neighbours, are high. `six_retained_profile` bounds the total deficit from grade ten on the four highs by two if at least seven contacts are retained and the exterior budget is at most twelve. In this case all selected lows have grade five.

`rank_eleven_original_retention`, `safe_fourteen_of_thirteen_high_remaining_retention` and `transversal_of_thirteen_high_remaining_retention` passed direct transitive checks. The reductions still have both rank contradictions as inputs. Luna's all-grade-nine exceptional-neighbour corollary and `Generalisation12.Luna.q55_root_deletion_child_high_cap12` also passed. The latter requires the labelled deletion, root degree, order and marked-link size inequalities in its statement. The potential estimate at that cap has yet to be supplied.

### Remote head and continuing investigations

The research branch was verified at `2bf867c6d3bdb3e690e51849c476631cba7441a1`. This is the audited width-five and excess-nine reduction. The full report counts 62,049 constants in 2,954 changed modules and the aggregate has 3,337 named checks. The separate reconstruction of the earlier two-rank result resumed after the audit. Neither remaining rank has been excluded.

Post-freeze, Terra's `RankTenJoint.eight_pivot_grade_sum_le_twenty_four` has checked under the same rank-ten assumptions and an exterior excess cap of ten supplied by the existing reduction. The eight finite blocks check without axioms. The grade-nine missing-column guard removes the two earlier countermodels. The combined caller in progress keeps the centre's two extra units of excess over the high-column count.

At rank eleven Luna's `rank_eleven_grade_nine_six_spoke_pure_of_cut` uses the new ten-set locality and retention inequality. An extra ordinary neighbour gives a local ten with nine retained contacts and six low contacts. Twice the effective floor plus nine plus four times six is 159, exceeding the 158 cap. No all-six assumption remains. `ElevenSlack.seven_marked_pair` and `seven_grade_eight_degree` imply that an (8,7) high has at most two marked neighbours, adjacent when both present. These results passed direct reports after the freeze.

## Checkpoint, 13 December 2026

### Audited width and exterior bounds

The pinned incremental aggregate passed 3,337 named transitive reports. The changed-module audit passed for 62,049 constants in all 2,954 changed modules since `5b657996`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The expanded import check resolved 5,854 local sources. The two lower-rank contradictions are still needed and the clean build remains separate.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family8` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family8-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family8-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Two-rank reduction and retention on arbitrary ten-sets

`rank_eleven_original_width_five` now checks with K4-freeness, exactly thirteen highs, the safe cap and independence eleven on 67 vertices. Every independent eleven-set has at least five highs and obeys the maximum budget. `safe_fourteen_of_thirteen_high_remaining_width` and `transversal_of_thirteen_high_remaining_width` consume it and the rank-ten excess bound with only the two rank contradictions outstanding, retaining the previous ordinary, core, saturated and pivot restrictions.

`ElevenSlack.maximum_cross_budget` also charges every contact from omitted highs to selected lows, replacing the high-only column shortage by the whole-row shortage. For an independent J and high x, `ElevenSlack.retained_cost` gives twice effective plus contacts plus four times low contacts at most 13 times the size of J plus 28. At rank eleven this proves `eleven_low_cap` of four and `ten_low_cap` of six, even if the ten-set is not initially known local. Six forces locality since a one-step enlargement loses at most one. By `seven_missed` any seven low spokes of a high miss at most eight other vertices in the ordinary graph. An independent triple among the missed vertices would violate the ten-set bound, so the nine-vertex Ramsey theorem applies.

For the potential route, the order-55 slice with degree thirteen and marked independence two can have three, four or five marked neighbours. Only the first gives the immediate contradiction from ten bare neighbours and two marked ones at rank eleven. Degree twelve and marked independence one also remains possible. High-root deletion lowers the labelled child cap to twelve. No potential floor of 22,932 has been proved here.

### Width four excluded by equality

`ElevenSlack.maximum_budget` and `ElevenSlack.ten_five_budget` checked. Write X for all contacts above two on the independent row J. Write I for the selected highs. Charge twice the deficit from grade five on selected lows, the deficit from grade plus low spokes equal to fifteen on I, and each omitted high's shortage below two bare contacts to I. The sum of these charges and X is at most three times the width minus twelve at a maximum eleven-set. On a grade-ten row with five low spokes it is at most ten, including eight units already spent on the centre.

`ElevenSlack.tight_four` passed independently of the direct worker profile. Zero slack forces every exterior count to be two and each selected high to satisfy d+15=2g where d counts high neighbours and g is its bare degree. The d values are odd and at most five, and sum to eighteen. Hence one is three and the remaining three are five. This gives exactly the inputs of the checked odd-overlap exclusion. The separate longer profile draft is outside the audit. Luna eleven has moved on to the (9,6) purity question without a global six-spoke assumption.

### Interim report after batches 13–15

The complete exclusions since `5b657996` are catalogued by rank below. The Round 4 crossing succeeds on actual supports, including retention, purity and available columns. The independent replay had six satisfiable controls and six unsatisfiable strengthened problems. The weighted caller `rank_twelve_no_eight_weighted_grade_ten_no_nine_seven` covers the seven-A and nine-A cases. The later `G13.rank_twelve_original_impossible` rules out the whole rank under just K4-freeness, thirteen highs, safe cap thirteen and independence twelve on 67 vertices. This includes every no-A, positive-mark and eight-spoke branch. No solver verdict enters these proofs.

The same first three hypotheses with independence ten or eleven give the seven-spoke ceiling and the six-spoke ceiling above grade eight. At ten the maximum grade is nine or ten, with at most nine high bare neighbours. The rooted probe and selected-mate exclusions in the rank table, the tight pivot and exterior cuts and the new excess-nine bound still leave both maximum grades to investigate. At eleven there are no grade-eleven or eight-spoke vertices. `FourHigh.exclude_four_pattern` passed under the indicated selected and exterior degrees. Luna eleven is checking their derivation. `ElevenSlack.capacity` passed on any independent J in the rank-eleven context, retaining both excess sums and the low-grade, selected-row and exterior-column deficits. Width five and above still need a contradiction. For both ranks the colourable nonbare case is closed and a counterexample has to support the critical low core, ordinary bounds and saturated contact cuts described below.

Terra identified two countermodels to the relaxed four-column calculation for grade bonus 25. The weaker test omitted the prohibition on a grade-nine selected vertex seeing two high neighbours in the pivot row and none at the omitted vertex. The proposed repair is pending. Luna twelve is checking the actual child cap and potential conversion. The physical child at order 55 would need 22,932 against a known 21,897 at cap twelve. Batch 15's successful numerical regeneration does not supply this implication. Current verified aggregate is the incremental build at `058117db7`. The separate source reconstruction is over 2,300 modules into the earlier two-rank reduction. No unconditional cutoff has passed.

### Tighter original-graph bound after 058117db7

The remote head was verified at `058117db79377d917194cdb54b29b5ff1f9da444`. Terra's `RankTenJoint.eight_pivot_high_excess_not_ten` and the combined `RankTenJoint.rank_ten_original_eight_exterior_nine` passed direct pinned Lean checks with standard axioms. In the K4-free order-67 graph with thirteen highs, safe cap thirteen and independence ten, take any grade-ten x with eight high bare neighbours P. The sum of grade minus five on P is at most 25 and the high excess over the bare row of x is at most nine. The certificate keeps the omitted column and the same selected pivot throughout. Terra is checking the stronger grade sum bound of 24.

At independence eleven, `FourHigh.complementary_degree_bounds`, `FourHigh.odd_overlap` and `FourHigh.five_high_overlap_floor` passed. The last bound counts the excess from x and the distinct w on the actual row. Width four is still conditional on the profile and final contradiction being compiled. The second Luna is testing the physical q=55 child with safe cap twelve and at most thirteen highs. The required potential is 22,932 and the existing 21,807 bound alone is insufficient.

### Audited exclusion of grade nine with seven low spokes

The pinned incremental aggregate passed 3,301 named transitive reports. The changed-module audit passed for 61,876 constants in all 2,935 changed modules since `5b657996`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The expanded import check resolved 5,835 local sources. The two lower-rank contradictions are still needed and the clean build remains separate.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family7` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family7-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family7-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Original nine–seven exclusion, now consumed

`G13.Swap.original_nine_seven_impossible` passed in the original K4-free graph of order 67 with thirteen highs, all safe sets of size at most thirteen and independence ten or eleven. No assumption on a preferred graph, maximum anchor shape or supplied high profile remains. `original_six_spokes_above_eight` combines it with the marked deficit to give at most six bare low neighbours at every vertex of grade at least nine. Both `safe_fourteen_of_thirteen_high_remaining_six_spoke` and `transversal_of_thirteen_high_remaining_six_spoke` checked with the two outstanding rank contradictions as hypotheses. The exchange proof uses the physical fibres from Luna, exact 12-set extensions, the represented label replacement in `strict_shared`, the mixed-contact bound, and both exchanges in `swap_contradiction`. All direct reports use only the three permitted axioms.

Next rank-eleven route. A maximum eleven-set with four selected highs would require grades 10,10,10,9 and high contact counts 5,5,5,3. All nine outside highs would have two selected contacts. Let w be the grade-nine high. For each selected ten x let a count their common high neighbours. These three a values sum to three, so one is 1 or 3. At 1 every high neighbour of x has high contact count at most four, hence grade at most nine, impossible by the ordinary local ten floor. At 3 the two neighbours missing w have high contact count two and thus grade at most eight. The grade sum is at most 46 but w adds another unit of excess besides the eight at x, requiring at least 47. This is a proof plan pending Lean.

The G12 same-retention bridge and aggregate `sum_g12_root_score200_nonneg_of_actual_root_data` passed canonical checks conditional on physical root data and child floors. Luna is investigating which child orders and high caps actually occur.

### Verified repair sets, mixed contact count and exchange

`G13.original_nine_seven_repairs` now checks under the original K4-free, thirteen-high, safe-cap-thirteen hypotheses at either remaining rank with a grade-nine root and at least seven low spokes. Its four independent anchors make a safe thirteen with the root neighbourhood. Their ordinary degree sum is at least 51. At least eight single-contact outsiders miss all four and can each replace their unique contact. This is a graph theorem independent of any catalogue.

The next argument has checked intermediate declarations `G13.Swap.census`, `clean_anchor`, `Basis.exchange_basis`, `score_after_exchange`, and `labels_cover`. A clean anchor means twelve exterior neighbours, one neighbour at the root, one private vertex, and no exterior neighbour of score above two. The one-private bound still needs Luna's physical proof. The proof draft now covers the deficient case too. If every S label is represented, exchange forces a missing label. If one is missing then every anchor is clean. A private vertex must touch the missing label, either by the exchange or because its edge to the anchor is nonbare. Two anchors avoiding that label would force their two private vertices and a third private vertex to form a triangle in its link. At least one anchor avoids the label since otherwise eight of the root neighbours and all four anchors are independent. Exchange that one anchor. The three others now avoid the new missing label, contradiction. These last steps are being checked in the SwapLabels, SwapMissing and SwapContradiction modules.

Terra's eight split kernel blocks and `RankTenJoint.EqualityColumns.column_witness_false` passed privately. The selected-grade and four-column physical bridge is pending. Luna's two six-hub caller modules checked canonically. The G12 physical profile bridge checked privately, preserving the exact retained subset. No unconditional cutoff is claimed.

### Saturated reduction and next nine–seven argument

Direct pinned checks and transitive reports now pass for `RankTenJoint.eight_equality_original_rows`, `saturated_counterexample`, `G13.saturated_missing_marked_deficit`, `G13.saturated_seven_dominates`, `safe_fourteen_of_thirteen_high_remaining_saturated` and the matching transversal consumer. Maximising the bare-pair count under the original cap of thirteen highs gives an admissible replacement graph in which every nonedge without a common neighbour has a grade-five endpoint. Hence an undominated root of grade at least eight incurs deficit at most 56. Seven bare lows already cost at least 59. The dominance statement for grade eight is on this selected graph. The rank-ten equality theorem applies directly to the original rank-ten graph under the grade-ten, eight-high-contact and exterior-excess-ten hypotheses.

Current investigation strengthens G13 Appendix A by allowing one unit of slack. In the pure nine–seven case an independent four-set A in the addable pool would leave 53 outsiders. Score each by its bare contacts with S and ordinary contacts with A. Total at most 94, so at least twelve singles. The planned proof bounds each of the thirteen singleton fibres by one, then swaps a private bare partner into A. Eleven other neighbours of a clean anchor must become singletons after swapping. Two singleton labels are unavailable when every S label occurs. With a missing label, analyse the private partners forced to touch that same label. This swap argument is still in development. The local scripts and build logs are under `.local/order67-thirteen-high/generalisation10-lead`.

### Live frontier after verified publication 69f83b960

The remote research head was verified as `69f83b9604b13378ef4e4e50b22488e87ede39c5`. The active original ranks remain ten and eleven. The clean source rebuild targets the earlier two-rank reduction.

Direct Lean checks passed for `EightExterior.terminal_eight_structure`, `absent_pivot_score` and `equality_rows`. With eight physical rows, total high contacts at most 20, grade excess at least 25 and low score at least 60, the two terminal tests and weighted inequalities force a grade-eight pivot and one or two three-contact rows. All rows have at most three contacts and grade at most nine. At most two have grade nine. The graph caller and Terra's eight column blocks are separate checks. The initial monolithic column run exceeded its memory bound.

Luna's `Generalisation12.Luna.sum_g12_root_score200_nonneg` checked canonically under explicit child potential floors, residual tail caps and selection conditions. Connecting it to the physical children remains open. The rank-eleven worker checked the two disjoint three-vertex paths for an actual three-spoke exception with six hubs in the all-nine branch, and is following the four-spoke common terminals. No computational screen is being used as a Lean premise.

### Audited contact bounds, larger minimal cores and weighted deletion

The pinned incremental aggregate passed 3,210 named transitive reports. The changed-module audit passed for 61,443 constants in all 2,887 changed modules since `5b657996`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The expanded import check resolved 5,787 local sources. The two lower-rank contradictions are still needed and the clean build remains separate.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family6` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family6-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family6-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Physical child under a saturated link

`Generalisation12.Luna.actual_link_child` passed the pinned compiler and the three-axiom check. For a finite K4-free labelled graph with safe cap s and root with at least two marked neighbours, it produces an embedding onto those neighbours, a triangle-free supergraph of the actual link, a maximum independent set, the nonlinear lower bound on link edges, and a bound on the deleted internal edges by the same residual link. Its actual child has order n minus one minus the root degree plus the retained size, loses at least the high root indicator and the high forbidden neighbours from the high count, and has safe cap at most s minus one. This is an unpruned child. It supplies no unproved edge or potential floor.

### Further pivot and link checks

`G13.nine_seven_grade_totals` checks for either remaining rank. At a grade-nine root with seven bare lows, there are two bare highs of combined grade at least 19 and the seven lows have combined grade at least 34. The total deficit of these nine grades from their individual caps is at most one. `Generalisation12.Luna.actual_marked_link` identifies the physical marked neighbourhood with a finite triangle-free link. The compact profile bridge checks the exact floor and the signed combined correction for any maximum independent retention set in its saturated extension.

### Active two-rank reduction with the 61-edge core

The safe-set and transversal consumers are now `safe_fourteen_of_thirteen_high_remaining_critical_contacts` and `transversal_of_thirteen_high_remaining_critical_contacts`. Both passed direct pinned Lean checks and transitive reporting. Their two remaining hypotheses exclude the respective original rank-ten and rank-eleven counterexamples satisfying `CounterexampleOrdinaryBounds`, `OriginalLowCore`, `CriticalContactCuts` and the previous rank-specific conditions. Rank ten additionally receives `RankTenExteriorCuts`. The same critical Q has all 61 edges, at least fifteen active vertices, degree floors and two triangle witnesses per edge.

Luna's rank-eleven `rank_eleven_exact_six_hub_degrees_one_two_luna`, `rank_eleven_exact_six_regular_hubs_impossible_luna` and `rank_eleven_exception_served_fiber_cap_luna` passed canonical compilation. With all grades nine and at most six spokes, an exact-six hub set has induced degrees one or two and cannot be regular of degree two. The fibre of a three-spoke exception has size at most k minus four, and that of a four-spoke exception at most k minus three for k hubs. Mixed degrees and larger hub sets still need exclusions. Terra's `grade_ten_bare_high_grade_sum` forces the sum of the grades of high bare neighbours to be at least five times their count plus 21 at rank ten. Numerical screening of the remaining equality cases is separate from this proof.

The signed link comparison `LinkBounds.monotone_joint_link_term`, the actual table lookup `LinkBounds.physical_link_profile`, and `Generalisation12.Luna.weighted_root_deletion_identity_all_neighbors` all passed. The link comparison keeps both the internal edge count and deleted tail together, using the correct coefficient order. The higher-batch numerical exclusions remain conditional on their lower-order input certificates and graph bridges.

### Seven low spokes at a grade-nine vertex

Direct Lean checks passed for `G13.nine_seven_needs_ten` and `G13.original_nine_seven_dominates`. For a K4-free order-67 graph with safe cap thirteen, a set H with outside grades at most five, and a grade-nine root with at least seven bare neighbours outside H, there is a bare neighbour in H of grade at least ten. The proof uses exactly the same physical bare row. At the two remaining independence ranks with thirteen highs such a root is pure, dominates every exterior vertex and has a grade-ten bare neighbour. If an outsider missed the root neighbourhood, its insertion would contribute at most ten contacts rather than twelve, forcing deficit at most 61. Seven lows and the other two neighbours already cost at least 62. This removes all (9,7) pivots under the grade-nine ceiling. Grade-eight vertices with seven spokes still need separate treatment.

### Physical fifteen-core theorem and pure nine-seven pivots

`G14.original_counterexample_fifteen_core` checks for an order-67 four-clique-free graph with at most thirteen highs and safe cap thirteen. One edge-minimal noncolourable subgraph on the original vertex type has at least fifteen active original lows and at least 61 edges. It retains the degree-nine witness and two distinct triangles per edge. The contact upper count for each marked neighbour loses at least one further unit. `G13.original_marked_deficit` gives the sum of 13 minus the bare grades of the bare neighbours, plus the number of marked neighbours, at most 63 whenever bare degree is at least eight. `G13.original_nine_seven_pure` applies at rank ten or eleven with exactly thirteen highs. A grade-nine vertex with seven low bare spokes has ordinary degree nine. The one-unit margin cannot accommodate a marked neighbour because it would require a second one.

`LinkBounds.choose_link` and `Generalisation12.Luna.deleted_tail_bound` also passed. The latter injects actual deleted-tail edges into the saturated link outside the retained set. These are direct checks since the preceding publication.

### Fourteen-vertex minimal cores impossible

`G14.fifteen_of_critical` now checks in Lean with the restricted transitive axiom set. It requires a K4-free, noncolourable graph with all positive degrees at least eight, each strictly smaller edge subgraph colourable. No lower bound on a Ramsey–Folkman number is assumed. The checked steps are `G11Core.colourable_of_triangle_and_merged_pair`, `G11Core.link_misses_form_clique`, `G11Core.link_bipartite_of_misses` and `G14.restore_bipartite`. The same-graph order-67 transport and 61-edge corollary are next.

`LinkBounds.saturated_link_ledger` and `Generalisation12.Luna.weighted_root_deletion_identity` also passed direct pinned checks. The former uses a maximal triangle-free link of order at least two and a maximum independent set in that link. The latter is an exact integer identity for the child before pruning. It uses the actual set of retained marked neighbours. Applying the lower-order potential floors still requires their proofs.

### Post-publication work

Both the publication script and a second `git ls-remote origin refs/heads/research/order67-ten-high` returned `1784b74b9f6d042faa1a8411281898515a94dd9b`. The separate clean build is running from the isolated project directory. The current prospective strengthening to fifteen low vertices and 61 edges is unverified. In a 14-vertex minimal core choose a degree-nine-or-higher vertex. For each link edge the associated triangle has at most three exceptions to common-pair colouring. Two nonadjacent exceptions could share one of the two remaining palette labels. Thus the missed link vertices must be a clique. The link has an independent neighbourhood of size at least four, since otherwise an edge would miss at least three vertices in a triangle-free link. Any vertex meeting that independent neighbourhood must see all but at most one of it. Its positive and zero contact classes are both independent, allowing a two-colour star extension. The implementation is being checked.

Luna's isolated rank-eleven six-hub degree-two subcase checked. Degree-one hubs are still possible in the current constraints. Terra's rank-ten equality consequences restrict the grades of the two bare lows to 3 through 5 with sum at least eight, and add the selected grade-eight count to the crossing inequality. Neither result yet eliminates the equality case. These private results are outside the preceding audit.

### Rank twelve excluded and the colourable cutoff checked at all ranks

The pinned incremental aggregate passed 3,165 named transitive reports, and the changed-module audit passed for 61,250 constants in all 2,860 changed modules since `5b657996`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The expanded import check resolved 5,760 local sources. For every original order-67 four-clique-free graph with at most thirteen highs, a good two-colouring of its nonbare edges now suffices for both the safe fourteen and the transversal bound. Under safe cap thirteen at rank ten or eleven there is a noncolourable subgraph on at least fourteen original lows, with at least fifty-seven marked edges and an original low of marked degree at least nine. The original rank-twelve contradiction now follows from the universal seven-spoke bound. The active reduction needs only independence ten and eleven. The full clean source rebuild remains separate.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family5` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family5-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family5-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Further direct checks outside the 76-module freeze

The lead proved `G13.contacts_lower_original`. For an order-67 K4-free graph with safe cap thirteen and any vertex of ordinary degree at least eight, 12 times the degree is at most its eligible contact count plus 63. Adding a root edge to an undominated exterior vertex contributes at most twelve new contacts, and every old row can only shrink. The induction on 13 minus the degree preserves the original graph statement without a saturation hypothesis. `G14.original_counterexample_critical_marked_core` now produces the 57-edge lower bound, physical low support, the degree-nine witness, two triangle witnesses on each edge, and colourability of every strictly smaller edge subgraph on the same Q. Direct axiom reports are clean. Both results postdate the freeze and are queued for a subsequent aggregate.

### Independence twelve excluded, 22:16 NZDT

Pinned Lean checked `G13.exists_max_addable_pool_private_bound`, `G13.dominated_small_lower`, `G13.seven_low_spokes` and `G13.rank_twelve_original_impossible`. The direct transitive reports contain exactly `propext`, `Classical.choice` and `Quot.sound`. The first exclusion concerns every order-67 K4-free graph with safe cap thirteen. Every root has at most seven bare neighbours of bare degree at most five. For rank twelve, add only high count exactly thirteen and ordinary independence number twelve. The existing original support theorem forces eight such neighbours, a contradiction. All twelve-rank marks, grades and profiles are now closed, including the fourteen remaining supplied rows and any unsupplied rows. No profile completeness or solver assertion is used. The independent profile bank remains preserved.

The argument fixes eight physical spokes while inserting missing root edges until every outsider meets the neighbourhood. For a dominating root of degree d at least eight the addable pool, its maximum independent subset, the saturated private triangle argument and the missed single-contact groups prove 12d ≤ contacts + 63. The same eight low spokes imply contacts + 64 ≤ 12d. The rank-twelve caller uses the previously checked separate degree-thirteen contradiction and the lower bound for degrees eight to twelve.

At rank ten `RankTenJoint.rank_ten_original_eight_exterior_budget` checks B ≤ 25 and E ≤ 10 at every grade-ten pivot with eight high bare neighbours, under the original rank-ten counterexample hypotheses. `G14.two_triangles_of_minimal` checks the two distinct witnesses for every edge in a minimal noncolourable graph. The new two-rank consumers `safe_fourteen_of_thirteen_high_remaining_two_ranks` and `transversal_of_thirteen_high_remaining_two_ranks` passed pinned Lean and direct axiom reporting. Each takes an original-graph contradiction only at ranks ten and eleven with ordinary bounds, rank cuts and the marked core. The rank-ten input receives the additional exterior budget. The unconditional cutoff is still open at ranks ten and eleven.

### Private fibres and rank-ten charges

The direct pinned `safe_fourteen_of_thirteen_high_remaining_low_core` and `transversal_of_thirteen_high_remaining_low_core` reports pass. These consumers still take three rank premises. Luna's isolated proof of `G13.exists_max_addable_pool_private_bound` has now compiled. It constructs an independent dominating subset of the actual pool of safe additions, with total private multiplicity bounded by ordinary contact count plus the unsaturated slack. The source with an explicit axiom report is queued for canonical recompilation ahead of `G13.rank_twelve_original_impossible`.

Terra's `RankTenJoint.eight_exterior_pivot_full_ledger` passed its direct audit on the actual common endpoint. Fourteen supporting modules, objects and reports were compared byte for byte after import. The lead checked `LinkBounds.diameter_two_of_maximal`, `degree_two_link_edge_floor`, `degree_two_squared_floor`, `two_step_degree_bound`, `triangle_free_link_degrees`, `link_floor_of_minimum_degree` and Luna's unweighted `root_deleted_edge_balance`. These do not supply the pending G12 child floors.

### Original marked core and current proof frontier

`G14.original_counterexample_large_marked_core` passed pinned Lean and its direct transitive audit. For any K4-free graph of order 67, high count at most thirteen and safe cap thirteen, it produces the same physical noncolourable Q, contained in the nonbare graph, with at least 57 edges on at least fourteen original lows. Every supported vertex has core degree at least eight. One has degree at least nine and bare degree at most four. The clean dependency rebuild was resumed from the separate source-only directory with 2,232 objects already present. The integrated rebuild is incomplete.

Luna's labelled deletion edge balance passed its private check. Terra is completing the common-pivot charge ledger. Luna's G13 maximum private fibre proof is still under source check. The lead has drafted the two-rank consumer, a transport of the contact inequality back to undominated roots by decreasing induction on the degree deficit, and its consequence that grade nine with seven low spokes forces a grade-ten-or-higher bare neighbour. Their checks remain separate from the established results above.

### All ranks under a good colouring

Direct pinned Lean checks passed for `G14.rank_twelve_original_noncolourable`, `G14.safe_fourteen_of_colourable_at_most_thirteen_high` and `G14.transversal_of_colourable_at_most_thirteen_high`. The latter two need only the original order-67 K4-free graph, at most thirteen highs and a symmetric two-colouring of its nonbare edges without monochromatic triangles. The grade-eleven purity argument controls ordinary degree plus bare degree even at rank twelve. The two triangle-free colour extensions would require a combined degree sum of at least 1272 against the cap 1271. The direct checks for `G14.rank_ten_eleven_original_marked_core_size` put all 57 edges and the degree-nine witness in the same noncolourable core. The physical grade box transport now checks under its supplied box coverage assumption. The G13 private fibre comparison is being checked separately before removing that branch.

### Low marked core, closed pool census and child high-count budget

Published revision `8073834001a30cb70103f6dd3743312e3bc0eba3` was confirmed by remote readback. Its safe-set and transversal consumers have three rank-exclusion premises. The subsequent local results in this entry passed direct pinned Lean checks with the restricted transitive axiom list.

At independence ten or eleven, `G14.rank_ten_eleven_fourteen_low_ramsey_core` produces an actual noncolourable subgraph of the marked edges. At least fourteen of the original low vertices occur in its support, and every positive core degree is at least eight. The proof extends a colouring at a degree-seven vertex, then proves a core of order at most thirteen has a proper five-colouring from the neighbourhoods of one of its triangles. `G14.rank_ten_eleven_nine_marked_at_low` produces an actual vertex of marked degree at least nine and bare degree at most four. The degree-eight colouring theorem was reconstructed from the recorded source and checked with the pinned compiler.

`G13.contacts_lower_of_private_pool` closes the physical contact census. It takes four-clique freeness, safe cap thirteen, root degree at least eight, and a particular independent set A in the addable outsiders. A must dominate the rest of that pool. Its summed one-anchor private-fibre count must be at most the contacts from A to the root neighbourhood, with one extra unit per anchor permitted below saturation. Given exactly these hypotheses, the eligible incidence count plus 63 is at least twelve times the root degree. The theorem internally counts the one-contact outsiders against their actual repair vertices. Luna eleven is proving the last private-fibre inequality at a maximum independent A. This remains the open step to exclude rank twelve by G13.

`Generalisation12.Luna.root_deletion_high_budget` bounds the high count of the actual labelled child plus the number of high forbidden neighbours of the root plus the indicator that the root itself is high by the parent's high count. The retained root neighbours need only be marked. `Generalisation12.Luna.root_deletion_order` gives the exact original order minus one minus root degree plus the retained size. The G12 deletion identity still needs the edge corrections and the preceding-order floors.

The kernel checked all 142 supplied rooted grade transports in `RankTwelveProfile.all_142_rooted_grade_transports`. The original grade-box reduction still requires coverage of the physical grade assignments. On the independent rank-ten route, `EightExterior.has_terminal_of_physical_ledger` converts simultaneous crossing and charge inequalities on the same pivot witness to the finite histogram test. Terra has checked the separate actual-missed-edge charge and both selected-high incidence inequalities. The same-witness consumer is being compiled.


### Audited colourable exclusions and degree-thirteen exclusion

The pinned incremental aggregate passed 2,959 named transitive reports, and the changed-module audit passed 60,156 constants in 2,784 modules since `5b657996`. All use only `propext`, `Classical.choice` and `Quot.sound`. Resolved 5602 project source modules in acyclic order. The all-constant auditor now resolves all locally supplied import names, including the legacy comparison modules. Its expanded source pass reports 5,684 local modules. The three legacy comparison modules also compiled independently from their repository sources. The two physical consumers exclude a colourable nonbare graph at independence ten or eleven, and the degree-thirteen dominated root at independence twelve. The new physical supplied-profile exclusion is 108. The full source-only build and the three remaining rank contradictions are outstanding.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family4` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family4-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family4-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Contact groups and exterior rows

`G13.missed_group_count` now discharges the one-contact group estimate for the five remaining root degrees. For a safe root neighbourhood S, disjoint independent addable anchors A and M consisting of outsiders missing A, one bare contact repair per outsider implies |M| ≤ |S|(14−|S|−|A|). The proof groups by the actual repair vertex, constructs a safe union for the entire fibre and counts its vertices. `G13.seven_low_spokes_of_small_lower` transports a lower bound at dominated roots of degrees 8–12 to a seven-low-spoke bound at every original root. Both printed only the three permitted axioms. The new census combines the repair groups, degree capacities and eligible incidences. The remaining private-fibre estimate must refer to the same maximum independent A in the same addable pool.

`RankTenJoint.eight_exterior_physical_row` checks the numerical row inequalities at each original high neighbour with one through five high contacts, given the terminal-existence flags at the indicated grade-eight and grade-nine rows. Terra's `eight_exterior_selected_incidence` counts every crossing from the eight pivot neighbours exactly once. `eight_exterior_selected_high_crossing` proves the pointwise crossing bound at each of the selected highs. The two terminal inequalities and the alternate aggregate charge must still be combined to discharge the flags. These results have direct pinned-compiler reports. The displayed rank-ten bound remains grade surplus at most 26 and high-contact excess at most 11.


### Original-graph colourable exclusion at ranks ten and eleven

`G14.rank_ten_eleven_original_noncolourable` compiled and its transitive report contains only `propext`, `Classical.choice` and `Quot.sound`. In a four-clique-free graph on 67 vertices with exactly thirteen highs, safe cap thirteen and independence ten or eleven, the nonbare edges admit no symmetric two-colouring avoiding monochromatic triangles. The more general `G14.noncolourable_of_grade_at_most_ten` replaces the rank by an explicit bare-degree ceiling ten and allows at most thirteen highs. Each of the two comparison graphs is triangle-free with independence at most thirteen. The new elementary 318-edge bound requires ordinary plus bare degree sum at least 1,272. The original graph caps that sum at 1,271. Edge-minimal noncolourable cores are under investigation.

`G13.degree_thirteen_eight_low_impossible` proves that a degree-thirteen vertex cannot have eight bare neighbours of bare degree at most five in an order-67 four-clique-free graph of safe cap thirteen. The checked `G13.rank_twelve_dominated_degree_at_most_twelve` keeps the eight original low spokes, and restricts the dominated extension to degree 8 through 12. The two incidence estimates at degree thirteen give at least 93 and at most 92. Luna eleven is tackling the remaining five degrees using a maximum independent subset of the addable outsiders.

`RankTwelveProfile.rank_twelve_original_supplied_108_impossible` excludes physical profile 108 under exactly thirteen highs, safe cap thirteen and independence twelve. Its source and direct transitive report passed. Among the 134 supplied records, 120 now have original-graph exclusions. The fourteen outstanding supplied indices are 109, 116, 119–121 and 125–133. Exhaustiveness of the supplied list remains a separate obligation. Terra continues the rank-ten exterior incidence counts. Luna twelve checked `safe_root_insert_of_marked_independent_neighbors` and `root_deletion_child_safe_cap` in the independent G12 labelled model. The latter reduces the child safe cap by one when the selected root neighbours are independent and all their spokes marked. The weighted ledger and child graph inequalities remain open.

The last published all-constant count is 59,403 in 2,735 modules at `91d72445064d74c615ddb2bfb7a51ccdf0930628`. The new local exclusions above have direct pinned Lean checks and restricted axiom reports. The unconditional order-67 cutoff still requires contradictions for ranks ten, eleven and twelve.


### Full native replay, degree-thirteen lower count and elementary triangle density, 20:41 NZDT

The research branch now reads back at `91d72445064d74c615ddb2bfb7a51ccdf0930628`. Both the fresh layer checks and recursive outer `bash replay.sh --full` exited zero. The G15 table regenerated byte for byte. Its independent verifier accepted 6,189 rows and 23,517 slope witnesses. These are machine replays. The proposed cutoffs at 16, 17, 18, 19, 20, 21 and 23 depend on their respective graph inequalities and child inputs. The base G12 compact numerical proof also passed a clean two-source rebuild with only pinned Lean core on the search path.

Luna eleven checked `G13.degree_thirteen_dominating_contacts_lower`. For a dominating root with a safe thirteen-vertex neighbourhood, safe cap thirteen and 53 outsiders it proves at least 93 eligible incidences. The eight-low upper bound at this degree is 92. The lead's checked `G13.saturated_triangle_two_contacts` gives two distinct contacts at each vertex of a private triangle when all three vertices are individually safe additions to the same 12-set. `G13.lower_of_defect_accounts`, `pool_degree_defects`, `capacity_of_meeting_pool` and `contact_deficit_partition` now supply the pool and degree accounting for degrees 8–12.

The elementary G11 triangle-free edge recurrence passed finite checks for every predecessor degree at all thirteen independence caps. `TriangleFloor.physical_degree_deletion` proves the edge identity for the actual graph after deleting a closed neighbourhood. `TriangleFloor.elementary_triangle_floors` and `TriangleFloor.triangle_free_order_sixty_seven_edges_ge_318` passed the pinned Lean compiler with precisely the three allowed axioms. In particular, at order 67 ordinary triangle-freeness and independence at most 13 imply 318 edges with no tabulated Ramsey input. The two-colour comparison would then require total ordinary plus bare degree at least 1,272. The cap with thirteen highs and bare grade at most ten is at most 1,271. The original rank-ten and rank-eleven colourable exclusion is being compiled against both comparison graphs.

Terra's `RankTenJoint.eight_exterior_pivot_charge_budget` obtains the terminal and the missing high from the three physical probe rows. The two selected-high crossing inequalities remain to complete the exterior-histogram contradiction. Luna twelve has verified hereditary labelled safety, high count and the marked-degree bound on retained-set multiplicities. The original cutoff still requires rank-ten, rank-eleven and rank-twelve contradictions.


### Audited graph bounds and dominated rank-twelve reduction

The incremental aggregate passed 2,882 named reports. The full changed-module audit verified 59,403 constants in 2,735 modules since `5b657996`. Only `propext`, `Classical.choice` and `Quot.sound` occurred. Resolved 5553 project source modules in acyclic order. This freeze includes the physical G10 order and edge bounds, the complete ordinary residual atlas with graph caller, the G13 physical dominated root and upper bound, and the G12 population inequality. The original at-most-thirteen-high cutoff still requires contradictions at independence ten, eleven and twelve. The separate full source rebuild continues.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family3` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family3-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family3-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Physical root reduction and ordinary bounds, 20:27 NZDT

The research branch push and independent remote readback both returned `096069c434e8ac2951cd9e7cca851e31ecc9c7df`. The freeze included 90 new modules, 2,301 named transitive reports and all 50,528 constants in 2,331 changed modules from the inspected revision. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The incremental aggregate resolved 5,149 project sources. The separate source rebuild is still running. An initial staging check caught whitespace on the blank line before a G09 audit command. The source was corrected and recompiled, and both aggregate audits were run again before the push.

Further local original-graph results passed the pinned compiler and direct transitive audits. `Scalar.order_le_seventy_nine_of_safe_cap_thirteen` and `Scalar.order_sixty_seven_edges_at_least_three_hundred` assume only four-clique freeness and that every safe set has at most thirteen vertices. The former bounds the graph order by 79. The latter gives at least 300 edges at order 67. Luna's checked adapter supplies the physical graph, its safety cap and its exact retained-neighbourhood edge bound at every root. No high-count hypothesis is used. The full nine-level residual atlas also checked through its original caller `rank_twelve_original_ordinary_missed_bounds`: under the same safety and clique assumptions, order 67 and ordinary independence at most twelve, an independent set of size 5, 6, 7, 8, 9 or 10 has at most 37, 28, 21, 14, 9 or 6 vertices in a disjoint anticomplete set.

`G13.rank_twelve_dominated_eight_low` now takes the four original hypotheses (order 67, four-clique freeness, exactly thirteen highs, safe cap thirteen and independence twelve, with order in the graph type). It produces the actual pivot and eight original low bare neighbours. It also produces a graph on the same vertices retaining those very eight spokes and their low degrees, with safe cap thirteen, a dominating root of degree 8–13, and eligible incidence sum at most twelve times the root degree minus 64. Only the graph-level lower bound of twelve times the degree minus 63 is needed for this route to exclude rank twelve. `G13.rank_twelve_impossible_of_dominated_lower` proves that implication. The new consuming statements `safe_fourteen_of_thirteen_high_remaining_dominated_root` and `transversal_of_thirteen_high_remaining_dominated_root` compiled with the three permitted axioms. They still require contradictions at ranks ten, eleven and twelve.

The G12 aggregate `G12.no_nonnegative_population_of_main_stage` also passed. It takes legal physical-row scores, the actual high cap, and the nonnegative global sum as explicit hypotheses. Proving those hypotheses for the labelled graph remains separate work. Fresh default-mode full rational checks of G13, G14 and G15 all passed. The nested regeneration passed G11 and G12 after the binary-output repair, and G15's newly generated table agreed byte for byte with its supplied table. The last native G15 comparison is in progress. Luna eleven is constructing the lower contact count. Luna twelve moved to hereditary labelled deletion after the successful G10 adapter. Terra continues the two exterior cut counts, and checked the original raw endpoint inequality.


### Batches 13–15 and the seven-low-spoke implication, 20:11 NZDT

The standalone packages 11–15 match their nested copies in batch 15 byte for byte (31, 43, 54, 71 and 90 files respectively). All manifests passed. Fresh short rational replays for 13, 14 and 15 returned zero. The three batch-15 terminal maxima are −4,650, −44,664 and −1,744. During full regeneration the inherited G11 elementary certificate differed first at byte 315. The Windows C++ file stream inserted exactly 6,124 CR bytes, one before each newline. Removing those bytes reproduced the entire supplied 3,091,888-byte certificate. Full replay with binary file output is being prepared. The graph inputs to the later cutoffs remain open.

G13 identifies a local claim independent of the edge-floor tables. At order 67 and safe cap thirteen a vertex would have at most seven bare neighbours of bare degree at most five. The checked original rank-twelve theorem `RankTwelveSupport.rank_twelve_exists_eight_spoke_high` would then give a contradiction. The lead is checking root augmentation preserving the same eight low vertices and the upper sum of eligible incidences. Luna eleven owns the dominated-root lower bound, starting at degree thirteen, then the saturated private-neighbour exchange at smaller degrees. In the proposed integer proof any unsafe triangle accounts for two distinct eligible ordinary contacts. A remaining one-contact obstruction must have a unique bare contact. The shared double count `G13.contacts_by_neighbor` compiled with the three permitted axioms. The lower bound and original consumer remain open.

Luna twelve retains the G10 physical deletion adapter and owns the hereditary labelled G12 child. Terra compiled `RankTenJoint.eight_exterior_row_charge` under the explicit independent set, exterior decomposition and terminal hypotheses. The physical upper budget and rank-ten histogram consumer are in progress. All 169 proposed exterior histograms are covered by the compiled `EightExterior.all_eight_exterior_histograms`. G09's two-edge link bound is parked at its pair lemma. G12's stage modules compiled, including all three main maxima in Lean, without axioms for the numerical stage rows. The original G12 argument still needs fourteen inherited facts and the graph counting identities.


### Published pivot and profile checkpoint

The aggregate passed 2,301 named transitive reports. The full changed-module audit verified 50,528 constants across 2,331 modules since `5b657996`. Only `propext`, `Classical.choice` and `Quot.sound` occurred. Resolved 5149 project source modules in acyclic order. The pinned incremental project build imported the new physical cutoff consumer and its transversal corollary. The separate full source rebuild continues. The new original rank-ten conclusions are grade contribution at most 26 and high excess at most eleven for a grade-ten pivot with eight high neighbours. The rank-twelve caller excludes supplied profile 118, and the rooted-orbit theorem applies to the actual maximum-degree presentation under three marks. Residual rank-10, rank-11 and rank-12 contradiction hypotheses remain.

Commands used for this freeze were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family2` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family2-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family2-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.


### Intake of Generalisations 11 and 12, 19:57 NZDT

Both handoffs arrived at branch head `15f1485907bc6e456fe436a2ebccf0aeb9170b15`. All 31 standalone G11 files are byte-identical to G12's embedded G11 tree. The manifest comparison also covered all 43 files in G12. A fresh, separate copy at `generalisation12-lead/clean-native-g12` runs G11's full regeneration and G12's independent checks. The compact Python replay printed the expected main maxima of −38,820, −13,552 and −7,776 (units of 1/200), and the two weakened controls became positive. The comparison of all thirteen inherited input entries passed. The full native regeneration and kernel checks are separate.

G12 proposes an original-graph conditional cutoff through fourteen highs, then fifteen. Its input interface consists of an order cap of 52 at safe cap eleven, six lower bounds on `100e−31M` at orders 47–52 and seven more at safe cap twelve and orders 53–59. All are for labelled graphs with at most fifteen highs, forbidden edges lying in no triangle and marked edges allowed to lack witnesses. The order-60 exclusion at safe cap twelve must be derived from the first stage. The initial G12 Lean module `Order67Generalisation12CompactCheck.lean` has compiled; `score_bound_of_scan` and `global_bound_of_scan` both use only `propext` and `Quot.sound`. They transfer finite coverage to any legal tuple and actual high count. The numerical G12 stage tables, equations (1)–(4) on the graph, and the G11 mathematical inputs are tracked separately until the original consumer checks. The G11 published-input floors and the proposed G12 cutoffs are not established by the compact replay.

Luna rank 12 owns G12 hereditary labelled deletion and the weighted sum in (3) upon completing the G10 retained-root adapter. Luna rank 11 moves from the repaired G09 regular link edge count to G12 local contacts and both global sums (1)–(2). The G11 original degree-thirteen exchange is a shared intermediate target. Terra retains the stronger rank-ten terminal accounting and owns the independent G12 graph audit, including the combined estimate in (4), after it. The lead owns the signed G12 certificate, its consumer and the G11 input comparison. The worker contexts and existing finite rank branches remain active. Exact worker files are disjoint. The lead's unconditional rank-ten result and the original rank-twelve profile 118 remain eligible for the upcoming research-branch freeze.

### Excess twelve excluded and profile 118 verified, 19:51 NZDT

Under K₄-freeness on 67 vertices, exactly thirteen highs, safety cap thirteen and independence ten, let x have bare grade ten and eight bare high neighbours P. Lean verified both `RankTenJoint.rank_ten_original_eight_neighbour_grades_le_twenty_six` and `RankTenJoint.rank_ten_original_eight_neighbours_high_excess_le_eleven`. They assert that the sum of the positive grade contributions `bareDegree y - 5` over P is at most 26 and the high excess of the full bare row is at most eleven. Both potential low scores at excess twelve are thereby excluded. The proof uses the actual nine-vertex independent probe, four surviving highs in a common five-vertex complement and separate excess charges for the four-contact neighbours. Its generic graph lemma is `RankTenJoint.eight_excess_two_contact_probe`. The finite row inequalities are `eight_row_slack_ledger` and `eight_row_grade_ledger_impossible`. Direct reports for every declaration contain only `propext`, `Classical.choice` and `Quot.sound`.

`RankTwelveProfile.original_supplied_discard_118_impossible` passed on the original graph under the four rank-twelve hypotheses. There are now **119 of 134** supplied profiles excluded. The remaining 15 are 108, 109, 116, 119–121 and 125–133. Original graphs still require a coverage theorem. Terra's canonical `RankTwelveProfile.original_supplied_profiles_110_to_115_impossible` finished the direct build and transitive audit for all six earlier isolated exclusions. The canonical closure has 38 project modules and 44 named reports. The SHA-256 manifest is in `generalisation06-terra/two-mark-canonical-audit-manifest.json`. These six were already counted. `rank_twelve_original_maximum_root_orbit_survivor` and the conditional `rank_twelve_original_three_mark_maximum_degree_spectrum` passed on the actual physical graph. Completing all degree-four through degree-seven rooted intervals would force subcubic high degree for three marks.

The research branch at the previous audit is `15f1485907bc6e456fe436a2ebccf0aeb9170b15`. The new consumer is `safe_fourteen_of_thirteen_high_remaining_tight_pivot` with a corresponding transversal result. It is queued with the verified original callers. The next aggregate audit will include its remaining original-graph rank-10, rank-11 and rank-12 contradiction hypotheses. At rank ten, grades nine and ten remain. At rank eleven, grade ten and universal grade-nine high-shape coverage remain. At rank twelve, positive irregular cases remain for one, two and three marks. The latest published audit continues to cover 2,153 named reports and 49,411 constants from 2,241 changed modules. The separate full source rebuild is still in progress.

Luna verified the distinct-nonedge version of the G09 active-pair lemma and `neighborhood_no_simple_three_path`. The latter uses the four- and five-cycle exclusions inside an ordinary neighbourhood. The final link edge count remains pending. The G10 declarations `root_deletion_edge_identity`, `root_no_bare_on_retained` and `root_no_triangle_on_retained` passed. The final physical retained-root adapter and graph applications are in progress. For the ordinary residual atlas, `ResidualAtlas.witness_check_sound` passed all five branches, including actual ambient triangle witnesses for safe sets and the explicit induced graph isomorphism.

Terra now owns the next rank-ten terminal charge. The remaining three selected exterior highs must pay five bare high contacts each at grade ten and two each at grade nine. The unique unselected exterior high can supply some of those contacts, subject to disjoint bare neighbourhoods. An independent arithmetic enumeration tested all 169 histograms of eight rows of degrees one to five with degree sum at most 21. Three explicit choices of weights separate all 169 cases at total grade contribution 26 and low score at least 60, subject to the stronger terminal inequalities. Sources are in `generalisation10-lead/weighted-exterior-histograms.py` and `Order67ThirteenHighTenExteriorHistogramCheck.lean`. The lead is proving the complete finite certificate and the two kinds of starting probe; Terra is proving the terminal inequality. The next bounds of 25 and ten remain candidates.

### Terminal charges and Batch 9–10 graph adapters, 19:37 NZDT

The existing research branch is at `15f1485907bc6e456fe436a2ebccf0aeb9170b15`. The published conditional cutoff, its transitive audit and the 118 physical profile exclusions are detailed below. The full clean rebuild has 2,220 project object files and is continuing independently.

At independence ten, `RankTenJoint.two_contact_nine_start_terminal` checks for an actual independent nine-set in the ordinary neighbourhood of a high of bare grade at least seven. It must contain the full bare row and exactly two highs. A terminal has order ten, width four, retains both highs and has high grade sum at least the centre's bare grade plus 30. Before refactoring, `rank_ten_original_eight_neighbours_top_score_second_ten` also passed a direct source build and three-axiom audit. At a grade-ten pivot of bare high degree eight, high excess twelve and low score 61 it supplies a second grade-ten high outside the pivot and its eight high neighbours. The shared physical probe is being factored out for a stronger exclusion.

The new charge at that probe uses the actual eight neighbours P. All four selected terminal highs lie among the five highs outside P. Each omitted member of P with four bare high contacts has at least three of them in the terminal, hence adds at least one unit of excess. The initiating two-contact member already contributes at least five. For the score-61 case the three other charges require a raw score of at least 71, while its four selected highs and six lows allow at most 70. The score-60 variant uses the total row slack of at most two. The general physical caller, `rank_ten_original_eight_neighbours_high_excess_le_eleven`, is a draft awaiting compilation. The independent row arithmetic replay at `generalisation10-lead/rank-ten-sixty.py` found 54 candidate ledgers and none surviving the extra charges. Neither the native result nor the draft closes the branch.

For three marks at independence twelve, `RankTwelveSupport.max_mark_trace_survives_relabelling` compiled and printed only the three permitted axioms. It transports the physical embedding, marks and bare relation through the specified rooted permutation and reapplies the original grade enclosure. The original maximum-degree wrapper and 89 degree-seven representative checks are still in progress. Profiles 108, 109, 116, 118–121 and 125–133 remain on the current verified list.

Luna's Batch 9 `Erdos151.Generalisation09.edge_common_neighbor_card_le_two` checks under K₄-freeness, safe cap eight, ordinary degree seven or eight everywhere, low–low nonedge codegree at most one and all nonedge codegrees at most two. The nonedge hypotheses here quantify over distinct vertices. This gives maximum ordinary degree two inside each neighbourhood. The earlier active-pair lemma mistakenly permits equal endpoints in its nonedge premise, which would already imply degree at most two by setting the endpoints equal. It cannot supply the component step in a regular graph of larger degree. Luna is correcting that interface. The edge count of the neighbourhood and the unrestricted rank-eleven exclusion remain open. Luna is pursuing the component classification and preserving the finite rank-eleven contexts.

Terra's `simple_graph_scalar_sum`, `scalar_row_sum` and `symmetric_neighbor_degree_sum` passed the canonical source check. `Scalar.graph_order_and_edges_of_retained_root_deletion` also passed under the single `RetainedRootDeletion` premise, yielding order at most 79 and at least 300 edges at order 67 for graphs with clique cap three and safe cap thirteen. Luna's maximum-active-set core has a direct three-axiom audit. The induced-edge ledger and reindexing into the original graph still need completion. Terra's canonical two-mark chain has passed `TwoHubShapeCycleAllNine` and `TenRootGradeCapacity`. The last four sources in that chain, the ordinary-residual atlas, the independent G09 replay and clean builds remain live. Verified source reports since the push will enter the next aggregate audit.

### Remote readback and graph-level continuation, 19:17 NZDT

The branch readback is `15f1485907bc6e456fe436a2ebccf0aeb9170b15`. The incremental aggregate checked 2,153 named reports and every one of the 49,411 constants in all 2,241 changed modules. The compressed reports accompany the commit. On this revision the cutoff still requires contradictions for exactly thirteen highs at independence 10, 11 and 12. The Round 4 crossing succeeded in Lean on actual independent supports, and Batch 1's weighted caller closed the residual seven-A and nine-A branches. The reference and historical exclusions appear under Checked exclusions, Generalisation 01, and the successive integrated checkpoints below.

After the freeze, `RankTenJoint.rank_ten_original_top_score_two_contact_low_sets` and `RankTenJoint.rank_ten_original_two_contact_grade_seven_cycle_degrees` passed with the three permitted axioms. They assume the four original rank-ten hypotheses, a grade-ten pivot with eight bare high neighbours, high excess twelve in its bare row, and neighbour low score 61. Each of the five two-contact neighbours has one of three profiles. Grade seven gives an impure vertex and five nonbare low neighbours inducing a triangle-free graph with degree two at every vertex. Grade eight gives an impure vertex and two nonbare lows joined by an ordinary edge (the checked independence cap is one). Grade nine gives a pure vertex with zero nonbare low neighbours. The original graph still needs a contradiction at both possible maximum grades, nine and ten.

For the rank-twelve maximum-root route, the direct caller now recovers one of the 29,454 candidate presentations from a physical graph and forces each of its grade replays to survive. An independent rooted-isomorphism pass supplied permutations and decreased the numerical work to 16,040 representative replays, with 10,918, 4,289, 744 and 89 at degrees four through seven. The interval and finite record soundness declarations `orbit_record_sound` and `orbit_block_sound` compiled. The proof of transport through an arbitrary mark-preserving permutation and all 160 blocks for degree seven are in progress. The separate subcubic and supplied-profile work continues. Current physical exclusions cover 118 of the 134 supplied profiles. The survivors are 108, 109, 116, 118–121 and 125–133. Universal coverage of physical high graphs remains open.

The ordinary-residual atlas's final numerical layer `ResidualAtlas.residual_level_9_all` compiled, covering all 14,848 expansions of the 29 supplied parents of order nine. The induction theorem `ResidualAtlas.covers_step` also passed on physical graphs. Earlier numerical layers, the graph witness adapter and the final application still require completion. The native G07 replay completed. G08's order-25 theorem has a fresh canonical direct audit and still has its order-24 minimum-degree premise. Luna has checked G09's repeated adjacent rows obstruction and the local active-pair theorem, with the full neighbourhood classification still open. Luna's G10 maximum active support core passed, including `active_complement_edges_bound`; the exact deletion ledger is under construction. Terra's canonical path has passed `TwoHubShapeCyclePropagation` and continues the four-high paths to the six physical profile exclusions. The independent G09 full generation and the full clean order-67 rebuild are running.

### Integrated ordinary missed-set bounds and supplied profiles 122 through 124

The original rank-ten caller `rank_ten_original_eight_high_pivot_ordinary_coverage` forces the eight bare high neighbours of any such pivot to meet at least 46 distinct lows by ordinary edges, with one additional low for each missed exterior high. The rank-eleven caller `rank_eleven_original_ordinary_missed_bounds` bounds the ordinary missed set for every independent support of sizes 5, 6, 7, 8 and 9 by 35, 26, 19, 12 and 7 respectively. It assumes K₄-freeness, independence at most eleven and safe cap thirteen. The eight-vertex base case uses three explicit safe five-sets verified on the classified Ramsey residuals. `rank_twelve_original_certified_discard_cuts` adds supplied profiles 122 through 124 under the four original rank-twelve hypotheses. The consumers `safe_fourteen_of_thirteen_high_remaining_certified_discard` and `transversal_of_thirteen_high_remaining_certified_discard` still take original-graph contradiction constructors at independence ten, eleven and twelve.

The incremental aggregate checked 2,153 named transitive reports. The full changed-module audit checked 49,411 constants in 2,241 modules since `5b657996`. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. Resolved 5059 project source modules in acyclic order. The commands were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py family` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation10-lead/family-modules.txt --output-dir .local/order67-thirteen-high/generalisation10-lead/family-all-constants`. The first two paths are relative to `.local/order67-thirteen-high`. Independently, the five G10 scalar modules rebuilt in an empty directory using only Lean's bundled libraries. The full clean cutoff rebuild is tracked separately.

### Original cutoff consumer and new finite frontier, 19:01 NZDT

The original consumer `safe_fourteen_of_thirteen_high_remaining_certified_discard` and its transversal corollary compiled. The graph hypotheses are K₄-freeness and at most thirteen highs. Three contradiction hypotheses remain, one each for exactly thirteen highs, safe cap thirteen, and independence ten, eleven or twelve. The new rank-ten cut gives eight bare high neighbours at least 46 distinct ordinary low contacts plus the number of missed exterior highs. The rank-eleven cut bounds the number of ordinary missed vertices at independent widths 5 through 9 by 35, 26, 19, 12 and 7. The rank-twelve cut includes physical exclusions for profiles 122, 123 and 124. All 2,153 named transitive checks on the frozen aggregate passed. The module-wide audit is running over the 5,059-source import closure. The published branch before this freeze is `c9d7bed7`.

`RankTwelveSupport.rank_twelve_original_four_or_more_neighbours_need_survivor` passed the direct three-axiom audit. Under the four original rank-twelve hypotheses, exactly three marks and a high with at least four bare high neighbours force a genuine labelled core/mask pair on which every rooted grade replay survives. The caller `rank_twelve_original_three_marks_subcubic_of_maximum_interval` rules this out under the explicit finite hypothesis `highMaximumInterval 0 1897`. The native census found a rejecting replay at each of its 29,454 eligible pairs. The 238 Lean blocks still need completion. Supplied-profile certification and full atlas coverage are different obligations.

The G07 double regeneration completed with matching multiplicities. G08's original order-25 parity theorem also passed an independent canonical source rebuild. G09's `active_nonedge_has_neighbour_in_root_neighborhood` is verified for a regular K₄-free graph under the safe bound and the nonedge codegree cap of two. The star, five-cycle and other residual neighbourhood cases remain. G10's `active_complement_edges_bound` passed for the maximum active independent set. Its edge-deletion ledger and scalar summation caller are in progress. Files and direct logs are in the per-batch Luna, Terra and lead directories.

The small residual step `residual_cap_two_three_six` now checks, including the parity exclusion at seven. Hence every vertex of a hypothetical ten-vertex K₄-free graph of independence at most three and safety at most four has ordinary degree three or four. For this finite obstruction a second proof route enumerates all **79,802** one-vertex attachments to the lower-order ordinary representatives, without imposing a minimum-degree labelling. Every attachment carries a four-clique, independent four-set, safe five-set, degree obstruction, or explicit permutation onto a next representative. The order-ten layer has 14,848 attachments, including 13,701 degree witnesses, 1,008 independent sets, 138 safe sets and one four-clique. Lower levels through order six have kernel-certified extension tables. The higher layers and their physical application are pending. Sources and resumable hash stamps are in `generalisation10-lead/order10-atlas`; exact native counts are in `order10-atlas.log`. The 24 independent SAT traces remain available.

### Ordinary missed sets, original order-25 parity and scalar tables, 18:46 NZDT

Lean checked `eight_vertices_independence_two_safe_five` and `rank_eleven_nine_independent_missed_at_most_seven`. In an order-67 K₄-free graph with independence at most eleven and safe cap thirteen, any nine independent vertices have at most seven other vertices with no ordinary contact to them. The explicit safe fives in the three eight-vertex residual templates include actual common-neighbour witnesses for every internal edge. The two direct reports contain only the three permitted axioms. The recursions for smaller supports and the original cutoff consumer are compiling.

G08 Luna checked `Erdos151.Generalisation08.order25_impossible_of_project_profile` on original project safety under a universal order-24 minimum-degree premise. G09 Luna is checking the neighbourhood of an active pair under the explicit codegree-two cap. The complete scalar arithmetic in G10, including `Scalar.scalar_through_thirteen`, passed a clean five-source build. Its order-79 and 300-edge conclusions currently require numerical row hypotheses. The full native bounds replay completed successfully. Terra is checking the graph summation and the two-mark canonical import path. Luna is checking the retained-root graph and continues the independent labelled rank-eleven certificates. The G08 catalogue-only replay verified 700 supplied entries. The G07 and combined G08/G09 regenerations are running.

For rank twelve, the three-mark width bound removes the 19 maximum-degree-eight or -nine presentations. The remaining native degree-four through degree-seven census has 29,454 rows (20,104, 7,742, 1,425 and 183). An independent comparison visited all 971,264 candidate core and mask pairs before emitting 238 certificate blocks. The generic finite block soundness and interval joining lemmas passed. Complete Lean coverage and physical application are pending. Separately, all 24 normalized order-ten Ramsey residual SAT problems returned UNSAT for independence at most three and safe cap four. The graph encoding and kernel refutations are outstanding. No new cutoff claim follows from either native census. The published revision remains `c9d7bed7223eae1ec75f6002e944ace78fecb491`, with 2,087 named reports and 48,878 constants in 2,206 changed modules. The physical supplied-profile exclusions stand at 118 of 134.

### Three additional physical profile exclusions, 18:22 NZDT

The remote publication was read back at `c9d7bed7223eae1ec75f6002e944ace78fecb491`. The later original-graph declarations `RankTwelveProfile.original_supplied_discard_122_impossible`, `RankTwelveProfile.original_supplied_123_via_122_impossible` and `RankTwelveProfile.original_supplied_124_via_122_impossible` all passed individually. Each assumes K₄-freeness, exactly thirteen highs, safe cap thirteen and independence twelve, and excludes `Realizes` for the indicated supplied entry. The first uses the complete 8,192-word certificate. The others use its verified grade refinements. Each direct transitive audit lists only `propext`, `Classical.choice` and `Quot.sound`. This gives 118 exclusions. The remaining sixteen supplied indices are 108, 109, 116, 118–121 and 125–133. Universal coverage of original graphs is open. The direct reports are in `.local/order67-thirteen-high/generalisation10-lead`. The primary scans for 118, 125, 128 and 131 continue.

`ordinary_missed_set_of_residual_exclusion` now transfers any finite residual exclusion through genuine ordinary nonadjacency, preserving induced safety by the original common-neighbour witnesses. `ordinary_missed_set_le_eight_of_rank_gap_two` proves the eight-vertex bound whenever the selected independent set is within two of maximum. `low_ordinary_coverage_of_missed_bound` accounts for each missed exterior high in the distinct-low bound. All three passed their original source builds and three-axiom audits. The rank-ten theorem `RankTenJoint.rank_ten_original_top_score_four_contact_grades` also passed. In the extremal 61-score case each of the three four-contact highs is impure, has ordinary degree 13 at grade eight or ordinary degree 11 at grade nine, and every one of its ordinary high contacts is bare.

All thirteen G10 `Scalar.rank_1_verified` through `Scalar.rank_13_verified` finite declarations and `Scalar.final_lookup` passed a kernel check with `propext` alone. Raising the final intercept from 340 to 341 fails precisely at the eligible pair `(13,0)`, where the two sides are 522 and 523. The checker rejects that corruption. `Scalar.verified_row_bound` checks the rounding implication. The graph deletion and global summation remain separate proof obligations before accepting the order-79 and 300-edge claims. The G07 and G09 full replays and the G10 bounds replay are running. The verified 8-vertex Ramsey atlas provides three explicit five-vertex subsets for a new rank-eleven missed-set bound. Its original caller is under compilation.

### Integrated original-graph discarded-low and finite-row reductions

Under K₄-freeness, thirteen highs, safe sets of size at most thirteen and independence twelve, `RankTwelveProfile.original_discard_table_impossible` excludes a physical labelling whenever its finite discarded-low certificate is complete. The separately checked original-graph application for supplied profile 107 eliminates its three-mark labelling after all 8,192 support words pass the kernel. The rank-twelve consuming reduction includes this exclusion. The discard certificate gives an eight-spoke root, a set of highs that require its discarded lows, and pair conflicts measured in actual terminal sets. `AfterIsolation.rank_twelve_original_unmarked_width_budget` bounds the unmarked high part of every independent set plus all marks by ten. With three marks every high has at most seven bare high neighbours. At independence ten, `rank_ten_original_eight_neighbours_exact_columns` and `rank_ten_original_eight_neighbours_top_low_score` give the exact contact bounds and the degree-2/degree-4 split in the extremal row. At independence eleven, `rank_eleven_original_finite_rooted_row_cuts` obtains Luna's finite labelled witnesses for every grade-nine high at a grade-nine, seven-spoke root, using the seven-spoke bound derived from the original hypotheses.

The consuming declarations `safe_fourteen_of_thirteen_high_remaining_marked_discard` and `transversal_of_thirteen_high_remaining_marked_discard` require one contradiction constructor at each of ranks 10, 11 and 12. The named aggregate passed 2,087 transitive checks. The complete changed-module audit since `5b657996` passed for 48,878 constants in 2,206 modules, allowing only `propext`, `Classical.choice` and `Quot.sound`. Resolved 5024 project source modules in acyclic order. The commands were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py marked-discard` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/marked-discard-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/marked-discard-all-constants`. The two relative round4-lead paths start in `.local/order67-thirteen-high`. Both complete audit outputs are included alongside this checkpoint.

A separate clean build in an initially empty artifact directory rebuilt twelve project sources, including the discard-table static conditions for supplied profile 122, its first 256 support words and the numerical-to-physical row interface. Its SHA-256 manifest and log are in `generalisation06-lead/clean-marked-discard-components` and its sibling log. The full project-source rebuild continues separately.

### Original cutoff consumer and independent generalisation inputs, 18:10 NZDT

On branch `research/order67-ten-high` at `48bbb23582a5e6a81466e0e7b993d509d9f2ccac`, the pinned direct build checked `rank_ten_original_exact_column_cuts`, `rank_twelve_original_marked_discard_cuts`, `safe_fourteen_of_thirteen_high_remaining_marked_discard` and its transversal corollary. The original safe-set consumer takes the K₄-free and at-most-thirteen-high hypotheses together with three universally quantified contradictions. Each contradiction concerns exactly thirteen highs, safe cap thirteen and independence ten, eleven or twelve. The rank-ten cut retains the actual bare neighbourhoods and the parity shortage inequality. The rank-twelve cut retains genuine probe data, the unmarked width bound, profile 107 and the graph transfer for each certified discard table. The direct transitive report for each of the four declarations contains only `propext`, `Classical.choice` and `Quot.sound`. The aggregate freeze selected 103 additional source modules and 150 new named audit entries. The previous published audit covers 1,937 names and all 47,877 constants in its 2,103 changed modules. The fresh project rebuild is in progress.

The complete 8,192-row discard certificate for index 122 has passed. The four pairs of lower-grade transfer certificates, starting from indices 122, 125, 128 and 131, passed their finite and semantic checks. The direct original-graph callers for 122, 123 and 124 are queued. At this checkpoint 115 of the 134 supplied profiles have original exclusions. The nineteen remaining supplied indices are 108, 109, 116 and 118–133. An exhaustive physical labelling is still required. Rank ten retains the grade-nine and grade-ten branches. At rank eleven the 130 supplied labelled cases under a grade-nine ceiling have exclusions, with coverage and grade ten open. Luna retains the rank-eleven representative and crossing fibres. Terra's original two-mark endpoint chain is rebuilding canonically after its six exclusions passed in isolation.

The G07–G10 dispatches are independent inputs. G08's catalogue-only replay reproduced 15 blockers, 899,551 masks, and zero surviving five-mask families. Exhaustiveness of the 700-graph catalogue is a separate premise. G09's order-32 exclusion requires in particular a uniform nonedge codegree bound of two. G10's short Python checker reproduced 451 scalar rows and 12,224 local comparisons, including the proposed 300-edge floor at order 67 and the inconsistent bounds 524 and 520 at order 80. Neither is yet a Lean graph theorem. The supplied G09 and G10 SHA-256 manifests matched all 45 and 67 entries respectively. Native replay uses the installed Clang 22.1.4 and OpenMP from Git Bash with the original search sources. The `generalisation10-lead` directory under `.local/order67-thirteen-high` retains the logs. Luna is developing the retained-neighbour proof and the conditional order-25 hand argument alongside her original certificate work. Terra is developing the summed scalar implication alongside the canonical endpoint chain. The lead is checking the finite scalar data and the ordinary missed-set transfer on the actual graph.

### Profile 107 excluded by the original three-mark probe, 17:55 NZDT

The canonical theorem `RankTwelveProfile.rank_twelve_original_supplied_107_impossible` excludes the supplied index 107 on the four original rank-twelve hypotheses. `all_profile107_drop_rows` checks all 8,192 high-support words and uses only `propext` and `Quot.sound`. `original_matched_markdrop_impossible` derives mark membership and the true grades from `Realizes`, then uses the physical probe and the actual discarded-low contradiction. Its application to 107 reports `propext`, `Classical.choice` and `Quot.sound`. The per-source logs are in `round4-lead`; the independent join log is `generalisation06-lead/join-profile107-now.log`. Combining this exclusion with the 108 published degree exclusions and the six independently checked two-mark cases gives **115 of 134 supplied profiles excluded**. The remaining indices are 108, 109, 116 and 118–133. All nineteen have three marks. The supplied list still needs exhaustive coverage of original graphs, and the separate lower-rank contradictions remain open.

The twenty earlier three-mark survivors have twelve distinct bare graphs. In the four triples starting at 122, 125, 128 and 131, the two smaller grade records lower a single label that is absent from the first record's list of probes and low-pure highs. The candidate theorem `discard_interval_refines` transfers a complete scan down such a grade change; its finite correspondence and full theorem are under kernel check. This would reduce the additional discard scans needed beyond the independent seven-profile route to five. The prior table jobs and the independent checks are preserved.

In the subcubic nine-core route, `grade_box_split`, `grade_box_leaf`, `grade_box_reject`, `seven_mask_block_sound` and `subcubic_mask_block_sound` have separately passed. The latter two connect verified interval records to the actual finite index range; the full atlas interval and the sufficient list of 102 grade boxes await compilation. No whole independence rank has closed since the previous publication.

### General discarded-low implication proved in the original graph, 17:50 NZDT

`RankTwelveProfile.original_discard_table_impossible` passed the pinned Lean build, with transitive axioms `propext`, `Classical.choice`, and `Quot.sound`. Under K₄-freeness, thirteen highs, all safe sets of size at most thirteen and independence twelve, it proves that any profile with `DiscardStatic p t` and `DiscardInterval p t 0 8192` cannot satisfy `Realizes G H p` on the original high set. Its physical predecessor `discard_table_excludes_labeled_graph` passed independently. Actual row-zero grade eight and high degree zero identify a genuine mark. All forbidden shared triples refer to a single physical zero-excess terminal for their chosen column; the witnesses for different columns may differ. The capacity count therefore applies in the original graph without a high-shape assumption. The direct reports are in `round4-lead/Order67ThirteenHighTwelveDiscardGraph{Transfer,Original}.log` under `.local/order67-thirteen-high`. The kernel-wide census of all twenty finite tables is the remaining obligation on this route.

### Finite row and parity bounds, 17:47 NZDT

`rank_eleven_original_finite_rooted_row_cuts` now derives the rooted row tests under the four original independence-eleven hypotheses, deriving the seven-spoke ceiling internally. At independence ten `RankTenJoint.rank_ten_original_eight_neighbours_shortage_and_parity` passed its direct transitive audit. For a grade-ten root with eight high neighbours P, bare neighbourhood J and high excess twelve, the sum over highs outside J of the shortfall below two bare P-contacts, plus the number of members of P with odd high degree, plus twice the low score of P is at most 122. The earlier result restricts the low score to 60 or 61. Consequently the two defect counts total at most two, or both vanish respectively. Their canonical direct reports contain only the three permitted axioms.

For supplied three-mark profile 107, all 32 blocks of 256 support words have checked. The full physical application is being compiled. For the general discard route, the checked `discard_table_probe` includes both retained charge and low excess in the same real terminal; the final original caller and complete finite tables are needed for the separate twenty-profile conclusion. The independently minimized subcubic census has 8,657 single-step rejections, 511 two-step rejections, 278 three-step rejections, 88 four-step rejections and 25 five-step rejections. This leaves precisely the 102 grade trees in the external computation. The candidate list and concrete traces are at `generalisation06-lead/short-subcubic-true-traces.txt`; the 102 generated grade-box modules and 119 atlas-block certificates are at `generalisation06-lead/grade-root-certs` and `subcubic-root-bank`. These complete numerical counts await kernel certification. The generalized original-graph application is in `Order67ThirteenHighTwelveSubcubicCoverageOriginal.lean`.

The last full changed-module audit and remote readback remain at `48bbb2358`. The new twelve-source clean discard-component rebuild passed. The independent full source rebuild had 2,212 project artifacts in its output directory at 17:43; it is holding the next launch while the canonical graph builds share memory. The running leaf was preserved. Luna is splitting expensive rooted rank-eleven decisions; Terra is rebuilding the canonical import path for the independently verified six two-mark exclusions. They remain separate from the outstanding three-mark census and its twenty supplied profiles.

### Six two-mark profiles eliminated in the original graph, 17:30 NZDT

The remote research head verified at 17:04 was `48bbb23582a5e6a81466e0e7b993d509d9f2ccac`. Terra subsequently checked `RankTwelveProfile.original_supplied_profiles_110_to_115_impossible` under the four original hypotheses (order-67 K₄-free graph, thirteen highs, every safe set of size at most thirteen, independence twelve). For each supplied index from 110 through 115 inclusive, a physical `Realizes` witness would give a two-mark K₂,₅ plus a four-cycle, with grade ten at both hubs. The actual endpoint budget excludes that graph. The independently checked caller is `.local/order67-thirteen-high/generalisation06-terra/TwoMarkSupplied110To115OriginalIndependent.lean`, SHA-256 `31329A7A79444CF00109918C1B45543FF34D54C75443B394F90E63B4419C9392`. Its physical bridge and caller both report only the three permitted axioms. The canonical dependency chain is rebuilding. Combined with the published screen, 114 of 134 supplied profiles are excluded. The twenty surviving indices are 107–109, 116 and 118–133, all three-mark records. Exhaustive coverage of original graphs remains open.

At independence eleven Luna checked `original_rooted_grade_nines_have_finite_rows` on an actual grade-nine, seven-spoke pivot under the grade-nine and seven-spoke ceilings. It gives a single embedding onto the actual thirteen highs, exact bare adjacency and a passing finite row for each actual grade-nine high. The pinned canonical source hash is `2D1DFDB4526D32A8CA0DD2FF6D9E1DBD2F7EBB13C32F29B7500DF94816D18D82`. The grade-nine shortlist-to-graph transport and the grade-ten branch remain open. At independence ten, the direct declarations `rank_ten_original_eight_neighbours_exact_columns` and `rank_ten_original_eight_neighbours_top_low_score` check. A grade-ten pivot with eight high neighbours, excess twelve and top neighbour low score 61 must have three neighbours of high degree four and five of high degree two. The grade-nine and ten ranks of the pivot still require contradictions.

For three marks, `discard_table_probe`, `discard_table_low_pure`, `marked_discard_row_bound` and `labelled_drop_profile_impossible` have passed. The first two recover actual terminal sets and exact physical low purity; the third gives the eight-spoke capacity from pairwise incompatible discarded-low demands. The fourth supports the independent seven-profile route. A fresh twelve-source Leaf build completed in `generalisation06-lead/clean-marked-discard-components` with its sibling log and manifest. Full 8,192-word proof coverage of the twenty discard tables remains pending. For unlabelled three-mark coverage the separate diagnostic enumerates 29,473 maximum-degree-root presentations at degrees 4 through 9. The subcubic screen has 9,661 presentations, 102 possible roots after cap propagation, and an explicit grade search with 1,024 splits, 984 rejected leaves and 142 survivors. All 142 admit grade-preserving maps to the twenty profiles. The concrete records and node traces are in `generalisation06-lead/subcubic-tree-records.txt`; the complete exhaustiveness and soundness of the search are outstanding Lean obligations. The full source rebuild and prior certificate routes continue.

### Integrated physical degree screen for all 134 supplied profiles

Under the four original independence-twelve hypotheses, `RankTwelveProfile.rank_twelve_original_supplied_profile_degree_reduction` takes a physical labelling that realizes a record from the supplied list and restricts its index to 26 possibilities. Four one-mark, eight two-mark and 96 three-mark records are excluded. Six two-mark and twenty three-mark records remain on this list. Exhaustive coverage of the list by every original graph is open.

At independence eleven, `rooted_projected_grade_nine_rows_pass_finite_tests` turns the projected grade-nine rows of a physical rooted crossing into actual passing inputs to the Boolean row test. At independence ten, `rank_ten_original_eight_neighbours_exact_row` proves that a grade-ten pivot with eight high neighbours and bare high excess twelve has effective sum 63, raw sum 77, outside excess 14, and two selected lows of grade five. Both original applications of the screened degree cuts appear in `safe_fourteen_of_thirteen_high_remaining_positive_profiles` and its transversal form. Their three open contradiction hypotheses are `RankTenExactEightRowCuts`, `RankElevenSuppliedProfileCuts` and `RankTwelvePositiveProfileCuts` on the corresponding counterexample graphs.

The incremental aggregate passed 1,937 named transitive checks. The complete delta since `5b657996` passed for 47,877 constants in 2,103 changed modules, allowing only `propext`, `Classical.choice` and `Quot.sound`. Resolved 4921 project source modules in acyclic order. The compressed reports accompany this checkpoint. The aggregate command was `round4-lead/recheck-mod.ps1`, followed by `round4-lead/verify-aggregate.py supplied-degree` and `Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/supplied-degree-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/supplied-degree-all-constants`. The two round4-lead scripts live under `.local/order67-thirteen-high`.

A clean build in an initially empty project artifact directory rebuilt twelve project modules from their frozen source hashes. Its roots include the submitted profile labels, the generic row implications and the first 256 support words of profile 107. The log and digest manifest are at `.local/order67-thirteen-high/generalisation06-lead/clean-supplied-degree-components.log` and `clean-supplied-degree-components/sources.sha256` in the same directory. The clean full-project rebuild continues independently.

### Marked discarded-low count and original consumers, 16:48 NZDT

The pinned kernel checked `safe_fourteen_of_thirteen_high_remaining_positive_profiles` and `transversal_of_thirteen_high_remaining_positive_profiles`, including the application of the original 108-profile exclusion and exact independence-ten row. Both consuming theorems still take the three middle-rank contradictions as hypotheses. Luna's `rooted_projected_grade_nine_rows_pass_finite_tests` now supplies the Boolean test for each projected grade-nine row of an original rank-eleven probe. Its three direct axiom reports list only the permitted axioms. Luna is constructing the rooted completion/grade-label transport. Terra's original two-hub shape proof is checked in isolation and its canonical import chain is being rebuilt.

A separate computation found an elementary counting witness for each of the 286 possible mark-zero rows of the twenty remaining supplied three-mark profiles. For each possible terminal choose four or five low-pure highs. Each needs contact with a genuine low neighbour of the mark. No retained low can serve any of these highs, and each discarded low can serve at most one. The eight spokes have at least five retained members in 285 rows and at least four in the last. In each case the requested highs outnumber the discarded lows. The numerical files are `generalisation06-lead/mark-forced-discard.py`, `mark-discard-duals.py`, and `forced-row-units.json`. The new finite certificates still need to be connected to the physical graph and checked in Lean. The earlier signed and seven-profile markdrop routes remain available.

### Original-graph profile screen after affb42f8, 16:40 NZDT

The local and remote research branch were verified at `affb42f863736797119dc84c25afc6dbead0afce`. The release contains the grade-eleven gap, its consuming reductions and two compressed audit logs. The separate clean build rebuilt sixteen project sources.

`RankTwelveProfile.rank_twelve_original_supplied_profile_degree_reduction` now passes on the pinned kernel. Under the four original rank-twelve hypotheses it takes a supplied index and a physical matching of its rows and grade bounds to the thirteen highs. It proves the index belongs to the explicit list of 26. `Realizes` requires an embedding onto the actual highs preserving all bare adjacencies, the true mark count, upper bounds on every grade and equality for each recorded grade of at least eight. Thus 108 of the 134 supplied profiles are excluded from original counterexamples. Coverage of the supplied list is still open. The direct transitive report contains only the three permitted axioms.

Terra's isolated `AfterIsolation.two_hub_four_cycle_grade_ten_impossible` has passed, including its terminal-to-physical capacity calculation. It assumes the actual two-hub/five-common-neighbour/four-cycle/two-mark partition, the hub-to-five bare edges, both mark isolations, high degree two on the five common neighbours and the cycle, and the four bare cycle edges, and grade at most ten at the two hubs, one of grade ten. The independent source hash is `34A4630B520977CD05D0B9DEE4C3E97D4E7660B0A880E87001C63D6AEA7AA813`. The canonical prefixed file and six-label-bank callers are being rebuilt. The graph-to-replay implication for four arbitrary bare-isolates, `RankTwelveSupport.four_bare_isolates_require_first_mark_survivor`, has also passed. It uses the genuinely marked first label and the proved monotonicity under enlargement of the allowance set.

### Integrated grade-eleven spoke gap

At independence twelve a high of bare grade eleven is pure, has ordinary degree eleven, and has three or four low spokes when there is one mark. With two marks it has exactly four low spokes. The proof of `RankTwelveSupport.rank_twelve_original_grade_eleven_two_spoke_gap` uses all three-core menus on genuine grade-eleven rows. It assumes only K₄-freeness on 67 vertices, thirteen highs, safe sets of size at most thirteen, independence twelve and the given vertex's bare grade. At three marks, `HighCut.rank_twelve_original_three_marks_rooted_nine_core` gives an actual seven-spoke root with at most two high contacts in the subcubic branch, and gives an actual root with at least six spokes and at most three high contacts in general. The support is labelled inside the complete order-nine atlas and maps exactly to the pivot's high neighbours.

At independence ten, every grade-ten pivot with eight high neighbours satisfies the sharp grade budget in `RankTenJoint.rank_ten_original_eight_neighbours_grade_budget`. The consuming theorems are `safe_fourteen_of_thirteen_high_remaining_grade_eleven_gap` and `transversal_of_thirteen_high_remaining_grade_eleven_gap`. Both passed the pinned aggregate. The remaining contradiction hypotheses are `RankTenNeighbourGradeCuts`, `RankElevenSuppliedProfileCuts` and `RankTwelveGradeElevenGapCuts` in the corresponding original counterexample graphs.

The incremental aggregate passed 1,855 named transitive checks. The complete delta since `5b657996` passed for 46,572 constants in 2,044 changed modules, allowing only `propext`, `Classical.choice` and `Quot.sound`. Resolved 4862 project source modules in acyclic order. The compressed reports accompany this checkpoint. The whole-project source rebuild is separate and still incomplete. The audited new consumer was built with `round4-lead/recheck-mod.ps1`; the verification commands were `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py grade-gap` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/grade-gap-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/grade-gap-all-constants`.

A separate clean build of the floor-checking components rebuilt sixteen project sources, including a grade-eleven three-core certificate block and the first-mark atlas block for entries 24–47. The fresh directory contained no project artifacts at startup. The build log and per-source hashes are under `.local/order67-thirteen-high/generalisation06-lead/clean-grade-gap-components` and its sibling log.

### Supplied positive profiles and active builds, 16:23 NZDT

`RankTwelveSupport.rank_twelve_original_grade_eleven_two_spoke_gap` and its safe-set and transversal consumers passed their direct builds. The next aggregate has 91 newly frozen source modules relative to `5cd6da74`. The separate direct checks of `RankTenJoint.rank_ten_original_eight_neighbours_exact_row`, `RankTwelveSupport.four_bare_isolates_have_nine_core` and `RankTwelveSupport.positive_relaxed_caps_enclose_original` also passed. At rank ten and high excess twelve the actual ten-vertex row has effective sum 63, raw sum 77, outside excess 14, and both selected lows have grade five. The relaxed mark budget gives only an upper bound on the grades of extra labelled isolates. The remaining finite obligation at four isolates is to lower the genuine mark at label nine for every one of the 1,897 cores. Through core 95 this stronger test has passed.

The supplied 134 positive envelopes can be screened by the already proved one-, two- and three-mark degree restrictions. `RankTwelveProfile.supplied_degree_screen` passed the kernel. It leaves 26 supplied indices. Four one-mark and eight two-mark profiles have insufficient top grade; 93 three-mark profiles have maximum degree at most two, and another three fail the subcubic seven-spoke requirement. The original-graph transfer for this finite check is in preparation. This does not provide coverage of the 134 profiles. All 26 remaining profiles admit local rows under the raw and marked floor conditions.

Six surviving two-mark profiles share the two-hub graph. Terra checked `AfterIsolation.two_hub_ten_root_saturated_endpoint_impossible` on a physical twelve-vertex endpoint; the shape-to-endpoint caller is in elaboration. Of the twenty remaining three-mark profiles, seven supplied certificates use only markdrop and zero-excess rules. For each of these, native replay identifies zero-excess supports which all contain the three marks and whose union contains every high. The graph proof still needs to realize the supports and the discarded marked low from actual terminals. Luna continues on the complete rank-eleven row transfer and the 21-part second orbit chunk.

### Working proofs after 5cd6da74, 16:08 NZDT

The research branch and its remote matched at `5cd6da74e68d731e8529226a6a22741689e1cab4` after publication of the grade and neighbourhood cuts below. The regular three-mark result requested by Generalisation 06 is already integrated. The physical 17-set violates `safe_five_independent_four_reservoir_card_le_sixteen`, which gives `rank_twelve_original_regular_three_marks_impossible`. The published aggregate and changed-module audit counts below apply to this revision.

Two subsequent original-graph results passed direct pinned compilation. At independence ten, `RankTenJoint.rank_ten_original_eight_neighbours_grade_budget` gives total grade above five at most 27 on the eight high neighbours of a grade-ten pivot. At high excess twelve the total is exactly 27 and the adjusted low score is 60 or 61. At independence twelve, `HighCut.rank_twelve_original_three_marks_rooted_nine_core` labels the other nine unmarked highs around a genuine unmarked root. Its support maps exactly to the root's bare high neighbourhood. The root has at least six spokes and at most three high neighbours. If the unmarked graph is subcubic it has seven spokes and at most two high neighbours. `RankTwelveSupport.three_marks_any_unmarked_nine_core_cut` separately works around every chosen unmarked high, including a bare-isolated high.

An independent discovery run rejected all 1,897 nine-vertex cores for four high bare-isolates at each of one, two and three marks. Each shortened three-mark trace lowers the first marked label, 9. A stronger kernel checker validates that particular label. Its first 24 atlas entries passed; the complete finite certificate and the transfer allowing one or two additional eight-unit allowances remain outstanding. In the proposed transfer the additional bare-isolates need grade at most eight. Only the first genuine mark needs grade exactly eight. Four highs that are isolated for bare adjacency need not be independent for ordinary adjacency. The labelling proof therefore uses the auxiliary graph whose edges are exactly ambient bare edges.

Luna is reindexing the actual rank-eleven grade rows to finite support tests. A second Luna stream is compiling the exhaustive second orbit chunk in 21 parts, including its empty parts. Terra is proving the matched demand and capacity contradiction for the labelled two-mark two-hub shape. The older 216-orbit route and all prior numeric work remain available. The grade-eleven graph caller and the rank-ten exact effective row are awaiting direct compilation. The separate complete project-source rebuild continues. The unconditional cutoff still requires original-graph contradictions at all three middle ranks.

### Integrated grade and neighbourhood exclusions

The two-mark exclusion now holds under the four original graph assumptions and the mark count alone. `AfterIsolation.rank_twelve_original_two_marks_need_grade_ten` proves that some actual high has bare grade at least ten. A genuine (9,7) probe under a proposed ceiling of nine would select the two marks and six unmarked seven-spoke highs. At least four of the latter have grade nine. Probing these four forces at least four omitted highs to have two high contacts, seven spokes and four private lows each. The fifth omitted high also has at most two high contacts. The selected highs are pure towards the lows, unless a selected isolate would violate the independently proved second-exception condition. The sixteen private lows then miss an independent set of eight highs, exceeding its bound of fifteen.

At three marks, `AfterIsolation.rank_twelve_original_three_marks_unmarked_degree_at_least_three` excludes maximum unmarked high degree at most two. A maximum of three would require a seven-spoke high of degree at most two by `AfterIsolation.rank_twelve_original_three_mark_subcubic_needs_seven`. Together these exclude every regular unmarked high graph in the subcubic case. With one or two marks, at least one high simultaneously has grade at least ten and at least five high contacts.

At independence ten, `RankTenJoint.rank_ten_original_eight_neighbours_contact_bound` applies to each grade-ten pivot with eight bare high neighbours. The excess on its high columns is at most twelve. Its eight high neighbours send at most twenty-two bare contacts to all highs, including at most fourteen to the four other highs.

The integrated reductions are `safe_fourteen_of_thirteen_high_remaining_mark_degree_cuts` and `transversal_of_thirteen_high_remaining_mark_degree_cuts`. They retain one universal contradiction hypothesis at each of independence ten, eleven and twelve. The pinned incremental aggregate passed 1,764 named transitive checks. The full delta audit covered 44,286 constants across 1,953 changed modules since `5b657996`. Only `propext`, `Classical.choice` and `Quot.sound` occur. Resolved 4771 project source modules in acyclic order. The separate whole project-source rebuild continues. The two compressed audit reports accompany this checkpoint. A separate clean build rebuilt fifteen project source modules in a new empty artifact directory. It includes the isolated-edge deletion, two-mark column counts and lightweight floor evaluation. Only pinned external libraries were reused. The full aggregate build remains incremental.

Commands were `.local/order67-thirteen-high/round4-lead/recheck-mod.ps1`, `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py mark-degree` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/mark-degree-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/mark-degree-all-constants`. The aggregate and delta audit used the pinned search path from `round4-lead/compile-queue.ps1`.

### Independent work during the aggregate audit, 15:56 NZDT

Luna's `rooted_nine_seven_project_complete_grade_rows` now transports the complete rank-eleven grade-nine label set through the actual thirteen-label embedding and gives a physical feasible row at each grade-nine label. Its direct axiom report contains `Classical.choice` and `Quot.sound`. The selected supports and contact sums still need transport to the finite checker. The other Luna stream is proving the exhaustive orbit count in smaller chunks, including the empty subchunks. Terra has separately checked five globally private lows for an actual grade-nine, seven-spoke non-hub root, propagation of grade nine around the full four-cycle, and demand of at least 64 spokes, all under the stated two-hub shape and grade caps. The final same-shape capacity contradiction is being compiled. These isolated results postdate the frozen source set.

In the three-mark case a separate nine-vertex-atlas screen deleted an unmarked seven-spoke high from a subcubic graph and retained all labels of the other nine unmarked highs. The local-window screen leaves 0 of 423 presentations when the deleted high is isolated, 6 of 2,653 when it has one bare high neighbour, and 96 of 6,585 when it has two. A stronger independent test for an arbitrary unmarked isolate, with no degree ceiling on the nine-vertex core, rejected all 1,897 atlas graphs using the marked floor alone. The longest shortened trace is eight steps. The generic marked-first labelling and kernel certificates are in development. These native counts have not been used as proof premises.

### Original two-mark exclusion and wider floor replay, 15:40 NZDT

`AfterIsolation.rank_twelve_original_two_marks_need_grade_ten` passed its direct compilation and transitive audit. It assumes only the original K₄-free graph on 67 vertices, thirteen highs, safe-set cap thirteen, independence twelve and exactly two eight-spoke highs. The exclusion of a grade ceiling of nine uses a single physical probe together with fresh probes at its grade-nine neighbours and the fifteen-low bound. The independently verified three-mark exclusion is recorded below. At rank eleven the 122-array table membership caller still lacks a successful compiled object. The checked primitive graph projection, one importable chunk count and individual canonical/noncanonical row certificates are available. Completing the entire table and transporting the full grade assignment through the remaining 1,249 replay profiles are distinct open obligations.

A separate native screen found that all 26,928 labelled presentations of an independent ten-high set, across one, two and three marks, violate the marked floor. There are 14,157, 8,217 and 4,554 presentations respectively, including additional unmarked zero rows. Each leads to a mark falling below grade eight. A shortened trace uses at most ten steps, with 23,992 single-step traces. The same stronger floor-only screen rejects all 15,642 labelled two-mark four-column root presentations. These are discovery results. The isolated width-ten family has an original-graph caller draft and complete candidate witnesses. Its kernel replay has started, independently of the already running grade-eleven bank.

### Three-mark graph exclusion and two-mark probe, 15:31 NZDT

Direct compilation of `AfterIsolation.rank_twelve_original_three_marks_unmarked_degree_at_least_three` passed on the pinned Lean toolchain. Its only inputs are a K₄-free graph on 67 vertices, thirteen highs, the cap of thirteen on safe sets, independence twelve, and exactly three eight-spoke highs. Some unmarked high must have at least three bare contacts in the high set. Under a ceiling of two such contacts, the two leaves must be adjacent. The remaining eight highs form an actual two-regular set. Five retained spokes of a marked vertex miss this set. Each of its other three spokes can cover at most two of its eight vertices, contradicting marked-row domination. The direct transitive audit contains only `propext`, `Classical.choice` and `Quot.sound`. The previous published aggregate is `bb6995c4d33004d728e80e62b8cd38493eed4a31`.

Luna's `AfterIsolation.two_mark_grade_nine_root_row_profile`, `AfterIsolation.two_mark_grade_nine_root_four_selected_nines` and `AfterIsolation.rank_twelve_original_two_mark_grade_nine_root_row_profile` passed individually with the same three axioms. In the two-mark case of grade at most nine, an actual (9,7) root has a terminal of order twelve and width eight. Both marks and six unmarked highs are selected, at least four of the six have grade nine, and every other omitted high has at least two contacts with this same selected unmarked set. The full two-mark contradiction is still being compiled. Terra's isolated `AfterIsolation.five_two_two_selected_grade_spoke_demand` passed on the explicit two-hub shape and its selected 5+2+2 support. It yields at least 64 selected spokes. At rank eleven, the first insertion-sort count has a reusable kernel-checked object. The second and third counts checked within a diagnostic module that failed elsewhere. Luna is making separate importable certificates. The clean project-source rebuild continues.

### Published revision and new graph callers, 15:22 NZDT

Local HEAD and the remote research branch were read back at `bb6995c4d33004d728e80e62b8cd38493eed4a31`. The one-mark reduction and its two consumers passed 1,711 named reports and the independent scan of 43,643 constants in 1,912 changed modules.

The proposed two-mark grade-nine exclusion now has an end-to-end original-graph source, `AfterIsolation.rank_twelve_original_two_marks_need_grade_ten`. The fresh probe at a selected grade-nine neighbour gives the contacted high seven spokes. Four such selected roots therefore reach at least four of the five omitted vertices. The remaining vertex can have at most two bare neighbours as well. With the resulting degree ceiling, two leaves or one isolate are the only possible deficits on the six selected highs. The actual private-low pool argument uses the checked fifteen-low bound and the existing isolate exclusion. The two- and three-mark sources are under compilation. Collective elaboration identified finite-set rewriting errors. Acceptance requires the individual module builds and their original callers.

In the separate three-column grade-eleven replay, `RankTwelveSupport.light_eleven_three_m2_c0_u0_covered` has checked on the complete two-mark, empty-core, root-zero menu. This combines five existing blocks with six new lightweight blocks and the definitional equality with the graph predicate. Its direct audit contains `propext` and `Quot.sound`. The first four-column block also passed. At rank eleven, Luna obtained the counts 5, 17 and 0 with kernel proofs in the insertion-sort implementation. The reusable transfer of those count theorems to the original canonical sorter is being completed.

### Integrated one-mark grade exclusion

At independence twelve, `AfterIsolation.rank_twelve_original_one_mark_needs_grade_ten` excludes exactly one eight-spoke high together with a grade ceiling of nine. It requires the original graph on 67 vertices to be K₄-free, with thirteen highs, safe-set cap thirteen and independence twelve. Each of the six selected unmarked highs sends two bare contacts to the six omitted unmarked highs, and the actual probe bounds each omitted column by two. Equality and a further probe at a true neighbour force every unmarked high to have grade nine and seven spokes. The already checked two-regular exclusion gives the contradiction. The active consumers are `safe_fourteen_of_thirteen_high_remaining_one_mark_grade_cuts` and `transversal_of_thirteen_high_remaining_one_mark_grade_cuts`. Each retains one contradiction hypothesis at each of independence ten, eleven and twelve.

The release also checks the physical endpoint and packing deductions on the three-mark, maximum-unmarked-degree-two branch, and Terra's grade-nine terminal profile on the labelled two-hub graph. See the dated working entries for their hypotheses. A separate finite replay now has a symbolic definitional equality between the lightweight computation and the graph-side predicate. This permits independent kernel checking of individual grade-eleven rows.

The pinned incremental aggregate passed 1,711 named transitive checks. The all-constant audit covered 43,643 constants across 1,912 changed modules since `5b657996`. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. Resolved 4730 project source modules in acyclic order. The separate full project-source rebuild continues. The complete reports are stored in `Order67ThirteenHighRound4AxiomAudit.txt.gz` and `Order67ThirteenHighRound4ModuleAudit.txt.gz`.

Commands were `.local/order67-thirteen-high/round4-lead/recheck-mod.ps1`, `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py one-mark-grade` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/one-mark-grade-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/one-mark-grade-all-constants`. The first all-constant invocation lacked the project search path and could not import `Mod`. The accepted invocation used the pinned `LEAN_PATH` from `round4-lead/compile-queue.ps1`.

### Proposed extension to all two-mark graphs of grade at most nine, 15:13 NZDT

The degree ceiling in the two-mark argument may follow from the (9,7) probes themselves. At least four of the six selected unmarked highs have grade nine and seven spokes. Each sends its two bare high contacts to the five omitted highs. A fresh genuine probe at the sending high must select the receiving high and give it seven spokes. Under the grade-nine ceiling that receiver has at most two bare high neighbours. The first probe already requires at least two contacts from every omitted high into the six selected ones, so every receiver has used both contacts. Eight incidences with capacity two reach at least four of the five omitted highs. The remaining high can meet neither those receivers nor a selected grade-nine root if its own degree exceeds two. The marks are isolated, leaving at most two selected non-nines as possible neighbours. This would yield the unmarked degree ceiling required by the private-pool argument. The same-row count and original callers are in progress. No exclusion of the whole two-mark grade-nine case is claimed here.

### Two-mark degree bound under investigation, 15:09 NZDT

Both `safe_fourteen_of_thirteen_high_remaining_one_mark_grade_cuts` and `transversal_of_thirteen_high_remaining_one_mark_grade_cuts` passed their direct checks. The new aggregate has been frozen with nineteen more project modules. Its source resolver returned 4,730 modules in acyclic order. The release-wide axiom checks and separate clean build are pending.

At two marks, suppose all eleven unmarked highs have at most two bare high neighbours. Then every grade is at most nine. The proposed graph argument starts at a genuine (9,7) root. Two marks and six seven-spoke unmarked highs form the selected high part of an actual twelve-set. Each of the five omitted unmarked highs would have two bare contacts to the six, giving ten crossing incidences. The six selected high degrees must then be four twos and two ones, or five twos and a zero. The latter violates the existing isolated-vertex exclusion. In the former, probing each selected grade-nine neighbour should force at least four omitted grade-nine roots with four private lows each. For the reservoir argument, the two selected grade-eight leaves still need ordinary low purity. An ordinary independent set contains at most five grade nines by counting their two contacts against the eleven unmarked highs. That bound would exclude an extra ordinary nonbare low at a leaf by the local raw floor. The final original caller for this branch has not passed.

The lightweight grade-eleven numerical predicate and its symbolic equality `RankTwelveSupport.eleven_group_replay_eq_computation` have passed. For the next four-column, two-mark case the independent native search rejected all 15,642 sorted labelled rows across seven admissible rooted groups. The first numerical block's direct report is available. Exact kernel coverage of the full four-column table remains pending.

### One mark forces grade ten or higher, 14:56 NZDT

`AfterIsolation.rank_twelve_original_one_mark_needs_grade_ten` passed on the original graph. Its hypotheses are K₄-freeness on 67 vertices, exactly thirteen highs, safe-set cap thirteen, independence twelve and exactly one eight-spoke high. Some high then has bare grade at least ten. Under the contrary ceiling, an actual (9,7) probe selects six unmarked (9,7) highs. Each sends two bare contacts into the six other unmarked highs. Each of those six receives at most two, so each receives exactly two. Probing a selected neighbour then forces every unmarked high to have type (9,7), contradicting the checked two-regular exclusion. The pinned compiler reported only `propext`, `Classical.choice` and `Quot.sound` in the direct transitive audit. The safe-fourteen and transversal consumers with the stronger one-mark hypothesis are in the compile queue.

### Live continuation after 088072631, 14:54 NZDT

Local HEAD and the remote research branch were both read back at `088072631fcb910e4d4d17134a8d11d7eadcd816`. The last published aggregate and all-constant audit are recorded below. The full project-source rebuild has reached the rank-twelve eleven-three two-high modules.

At one mark and maximum grade nine, `AfterIsolation.one_mark_nine_seven_terminal` has checked. At a genuine (9,7) root it gives an order-eleven endpoint with six selected (9,7) highs, includes both old high neighbours, and bounds each omitted high by two contacts to the selected highs. The argument forcing a grade of at least ten from this profile is under compilation. At three marks and maximum unmarked high degree two, Luna's `leaf_core_low_column_cap_of_endpoint_supports` has checked. With a marked vertex in a physical low mask, a two-regular set of eight actual highs and zero-excess endpoint supports covering each true neighbour, the low meets at most two of the eight. The transfer producing those hypotheses at the marked probe remains in progress.

Terra's canonical `AfterIsolation.bare_nine_two_hub_shape_terminal_profile` and its five dependencies checked. In the two-mark labelled hub case, the grade-nine probe has order eleven and width six, selects both hubs and both marks, has raw score 79 and has zero low excess. The independent grade-ten endpoint chain is in progress. One Luna context is checking two-mark six-high row incidence. The other has measured the first three rank-eleven crossing prefix sizes as 5, 17 and 0, with the exact kernel count proofs under investigation.

The rank-twelve grade-eleven finite replay formerly imported 2,711 project modules for each block. A separate eight-module numerical definition now compiles. The first sixteen-row block that previously exhausted memory has kernel-checked using that definition. The symbolic equality with the graph-side replay and the other blocks are being checked. The mark and rank-ten graph callers above continue to use the original graph. No new whole-rank contradiction has passed since the published checkpoint.

### Integrated nine-neighbour and two-regular exclusions

At independence ten, `RankTenJoint.rank_ten_original_grade_ten_high_contacts_le_eight` eliminates all roots of bare grade ten with nine bare high neighbours. The original graph yields nine physical rows, three complementary column degrees, and a joint score valid at every positive integer weight. The non-independent complement contradicts the first two weights. In the independent case an actual two-contact column has grade at most eight, and an enlarged two-contact row of size nine pays the full grade sum of the three columns. Their finite histogram contradicts the physical payment at weight one, two or three. The theorem has no additional shape premise.

At independence twelve, `AfterIsolation.rank_twelve_original_three_marks_not_two_regular` eliminates every three-mark graph with exactly two bare high neighbours at every unmarked high. The mixed ten-cycle was already excluded. Luna's graph caller constructs the actual disjoint four- and six-cycle and bounds the number of unmarked grade eights by two. For each actual grade-nine root it supplies an eight-high support whose sum of low excess and number of selected six-spoke highs is at most one. The family is defined by this inequality on the actual 54 lows. Two members with the same six-cycle side have completely bare-adjacent differences, so no low can meet both differences. The private counts and spoke mass on their union exceed its physical capacity. The checked 209 viable labelled grade/family configurations have gaps from one to eleven. The finite theorem is `split_cycle_family_overpayment` and the original transfer passes through `split_cycle_private_family_impossible`.

Combining all three positive mark counts, `rank_twelve_original_unmarked_degree_ne_two` produces an actual unmarked high whose number of bare high neighbours is different from two. The consumer declarations are `safe_fourteen_of_thirteen_high_remaining_unmarked_degree_cuts` and `transversal_of_thirteen_high_remaining_unmarked_degree_cuts`. They still require one contradiction each at independence ten, eleven and twelve. At ten, maximum grades nine and ten remain. At eleven, the grade-nine certificate coverage and the grade-ten cases remain. At twelve, the surviving one-, two- and three-mark profiles all have an unmarked high of non-two bare high degree. None of these graph exclusions assumes the native atlas shortlist covers the remaining original graphs.

The pinned incremental aggregate passed 1,686 named transitive reports. The full changed-module audit checked 43,485 constants in 1,893 modules since `5b657996`, including 24 source modules added since `242184b48dae3d027214acd98791d43f502e4a39`. Every reported dependency belongs to `propext`, `Classical.choice` and `Quot.sound`. Resolved 4711 project source modules in acyclic order. The audit output is preserved in the two compressed reports. The separate project-source rebuild is still running.

Commands were `.local/order67-thirteen-high/round4-lead/recheck-mod.ps1`, `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py irregular-core` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/irregular-core-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/irregular-core-all-constants`. The standard module audit at this revision can omit the additional-module list.

The first aggregate run attempted to refer to the private helper `splitCycleClassCheck_all` by its compiler-generated name and failed to parse that name. Its defining module checks it directly. The successful aggregate names the exported theorems, and the separate module-wide audit checks the private helper as well.

### Further working results, 14:43 NZDT

The separate direct checks of `AfterIsolation.rank_twelve_original_three_marks_degree_two_leaves` and `AfterIsolation.rank_twelve_original_three_mark_internal_grade_nine` passed. Under the original rank-twelve assumptions, exactly three marks and a ceiling of two on the unmarked bare high degree, there are two leaves and eight degree-two highs. All eight have grade nine. Every (9,7) root gives an order-twelve, width-eight endpoint with zero spoke deficit and zero low excess. Its high part contains both old high neighbours and one of the leaves. These working files have their direct transitive audits in `.local/order67-thirteen-high/round4-lead`.

The next proposed exclusion charges an actual marked probe. Its five retained lows would miss a two-regular set of eight highs. Each of the three remaining marked spokes could meet at most two of those highs. The proof needs the physical marked-probe classification and a transfer from a low touching two marks and a third high to the isolated leaf edge. Both sources are in the compile queue. At one mark the independent argument `AfterIsolation.one_mark_nine_seven_terminal` already checks under a grade-nine ceiling. Its probe consists of six (9,7) highs, retains both old high neighbours, and gives each omitted high at most two bare contacts to these six. The original one-mark caller is staged. Neither proposed branch exclusion is being claimed from these intermediate declarations.

Terra's two-mark investigation has an independently checked terminal for the labelled two-hub shape. A (9,7) row ends at order eleven and width six with both hubs and both marks, raw sum 79 and zero low excess. The labelled partition, bare hub adjacencies, grade ceilings and independent-width bound on the cycle remain hypotheses. Its original grade-ten contradiction and canonical dependency checks continue. Luna's rank-eleven 122-profile orbit route still needs the kernel check of the orbit enumeration. The 216-row lower-rank route and the older certificate files remain available. The separate grade-eleven root replay had checked 14 blocks before an allocation failure. The remaining expensive blocks have been split into single-row kernel evaluations while keeping the verified blocks intact.

### Original three-mark two-regular exclusion, 14:20 NZDT

`AfterIsolation.rank_twelve_original_three_marks_not_two_regular` passed on the pinned toolchain with only `propext`, `Classical.choice` and `Quot.sound`. Its hypotheses are K₄-freeness on 67 vertices, thirteen highs, every safe set of size at most thirteen, independence twelve, and exactly three eight-spoke highs. It finds an unmarked high whose bare high degree differs from two. In the last split-cycle case Luna constructed each grade-nine root's actual eight-high support with a combined low-excess and six-spoke budget of one. The two-support capacity and the finite grade/family overpayment both transfer to these same physical lows. The integration base is `242184b48dae3d027214acd98791d43f502e4a39`. The rank-ten bound of eight bare high neighbours at a grade-ten root has also passed on the original graph.

The next three-mark calculation has a checked endpoint inequality. At a (9,7) root under the grade-nine ceiling the sum of missing high contacts at the five omitted highs, the spoke deficit and the low excess together is at most one. With an unmarked bare-high degree ceiling of two this suggests exactly two leaves, one on each side of every such probe. The actual leaf caller and subsequent grade propagation are being checked. Luna's rank-eleven rooted enumeration and Terra's independent two-mark exceptional-hub proof remain active. The order-67 unconditional cutoff remains open at independence ten, eleven and twelve.

### Integrated maximum-width and two-mark exceptions

On the original K₄-free graph on 67 vertices with thirteen highs, independence twelve and the safe-set cap of thirteen, `rank_twelve_original_maximum_width_cuts` proves that a grade-nine ceiling forces **every independent twelve-set to contain at least seven highs**. This applies at all surviving mark counts. In the one-mark equality case the ordinary-independent six selected highs each have two bare neighbours among the other six unmarked highs. The reverse crossing counts are also exactly two. Repeated actual grade-nine probes then give all twelve unmarked highs two bare high neighbours, contradicting the previously checked one-mark exclusion. The underlying declaration is `AfterIsolation.rank_twelve_original_positive_grade_nine_maximum_width_seven`.

At two marks, `AfterIsolation.rank_twelve_original_two_marks_isolate_needs_another_exception` forces a second unmarked exception to bare-high degree two whenever one unmarked high is isolated in the bare high graph. This and the previously excluded three-mark spanning ten-cycle are both included in the active reduction.

At independence ten, a hypothetical grade-ten root with nine bare high neighbours gives three complementary columns besides the pivot. If the four-high complement is ordinarily independent, `RankTenJoint.nine_neighbours_two_contact_column_grade` bounds any two-contact complementary column by grade eight. `RankTenJoint.nine_high_neighbourhood_weight` proves the physical row payment at every nonnegative integral weight. The component-level proofs of the non-independent complement contradiction and nine-neighbour histogram exclusion continue separately.

The consumers are `safe_fourteen_of_thirteen_high_remaining_maximum_width_cuts` and `transversal_of_thirteen_high_remaining_maximum_width_cuts`. Each retains one universal original-graph contradiction premise for each of independence ten, eleven and twelve. Rank ten still permits maximum grade nine or ten. Rank eleven needs remaining graph and grade coverage, including at grade ten. Rank twelve still permits one, two or three marks.

The pinned incremental aggregate passed 1,647 named transitive checks, including both consuming theorems. The changed-module audit checked 43,257 constants in 1,869 project modules since `5b657996`. Only `propext`, `Classical.choice` and `Quot.sound` occurred. Resolved 4687 project source modules in acyclic order. The separate clean project-source build continues. The first incremental aggregate import hit a transient unreadable cached mathlib object during concurrent compilation. The object was present. The accepted reports come from the successful retry.

Commands were `.local/order67-thirteen-high/round4-lead/recheck-mod.ps1`, `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py maximum-width`, and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/maximum-width-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/maximum-width-all-constants`. The complete outputs are preserved in the two compressed audit reports alongside this checkpoint.

### Grade-ten high-contact ceiling of eight, 14:02 NZDT

The full rank-ten original-graph transfer succeeded. `RankTenJoint.rank_ten_original_grade_ten_high_contacts_le_eight` assumes only K₄-freeness on 67 vertices, exactly thirteen highs, the safe-set cap of thirteen and independence ten. For every vertex of bare degree ten it proves at most eight bare high neighbours. `rank_ten_original_eight_contact_cuts`, `safe_fourteen_of_thirteen_high_remaining_eight_contact_cuts` and `transversal_of_thirteen_high_remaining_eight_contact_cuts` have also compiled, with the same three allowed axioms. Their universal middle-rank contradiction premises remain. This rules out the complete nine-neighbour bucket as well as the previously published ten-neighbour bucket; grade ten itself remains possible.

The separate incremental maximum-width aggregate passed 1,647 named checks; its all-constant audit is in progress. The rank-ten source, its physical three-column and nine-row transfers, and the two cutoff consumers have independent direct logs under `.local/order67-thirteen-high/generalisation06-lead/priority-graph-consumers` and `source-check`. The final standalone Lean caller uses the checked exhaustive table and the actual high-column totals. It has no finite-graph membership premise.

At rank twelve a direct two-support counting argument is under construction for the remaining mixed two-regular three-mark branch. Two realized five-high classes in the unmarked graph with the same six-cycle side differ only on the four-cycle. Its opposite sides are completely joined by bare edges; a low cannot meet both differences. For their union this gives at most 108 incidence slots plus the sum of the two realized excesses. The private fibres of all thirteen actual highs can be charged simultaneously. Exhaustion of the 209 viable labelled grade/family combinations with one or two grade eights gave a strictly positive gap, including a one-unit gap in the tightest case. The finite and physical Lean transfers are in progress. This is a candidate for excluding the entire two-regular branch independently of the supplied certificate trees.

### Working proof frontier, 13:55 NZDT

Lean checked `AfterIsolation.rank_twelve_original_positive_grade_nine_maximum_width_seven` and the consuming `rank_twelve_original_maximum_width_cuts`, `safe_fourteen_of_thirteen_high_remaining_maximum_width_cuts` and `transversal_of_thirteen_high_remaining_maximum_width_cuts`. Every independent twelve contains at least seven actual highs under the grade-nine ceiling. The one-mark equality case is eliminated by crossing in both directions between six selected and six omitted unmarked highs, then applying actual grade-nine probes. All four direct reports use only the three permitted axioms. The incremental aggregate and the independent project-source rebuild are separate jobs. The incremental aggregate is retrying a transient mathlib import failure.

At rank ten, `RankTenJoint.rank_ten_original_nine_neighbours_complement_independent` proves on the original graph that the four highs outside a nine-neighbour grade-ten row must be ordinarily independent. The non-independent case demands a combined score of at least 211 from nine rows whose proven bounds sum to at most 210. The two-contact column cap `nine_neighbours_two_contact_column_grade`, the actual enlarged-row payment `nine_neighbours_two_contact_extra_payment`, the graph-independent finite inequality `nine_histogram_weight` and the four-bin identity `nine_histogram_transfer` also passed. The full high-contact ceiling of eight still needs the last physical row score and its assembled caller.

Luna’s mixed-grade split-cycle labelling is under source check. For the four- and six-cycle split, a further finite calculation limits the grade-eight placement to a singleton on the four-cycle or one high on each component. The actual private-fibre transfer is in progress. A stronger trial using only private counts and terminal raw/retention bounds still admits both placements. Luna’s independent rank-eleven crossing-orbit enumeration is testing a weight-pruned recursion. Terra checked the two-hub, two-mark grade sum and an actual (9,7) row's grade propagation at an eleven-vertex, six-high endpoint. Deriving the endpoint and its selected hubs and marks from the actual rank-twelve shape remains open. The grade-eleven three-core traces are continuing from saved checked blocks.

### Original two-mark isolate exclusion and nine-column proof, 13:40 NZDT

Remote readback confirmed `13030c38e147c60e92c45cbaa8c963b05a142f15`. The 130-profile rank-eleven theorem, C₁₀ exclusion and two-mark width-seven result are published with 1,631 named axiom reports and all 43,143 constants from 1,857 changed modules.

In the working tree Lean has now proved `AfterIsolation.rank_twelve_original_two_marks_isolate_needs_another_exception`. In an original rank-twelve counterexample with two marks, if a third, unmarked high has no bare high neighbour, at least one of the remaining ten highs has a number of bare high neighbours different from two. Otherwise the grade-nine endpoint propagates grade nine and four private lows to each of the ten. Charging five selected and five omitted private fibres together with the selected low spokes exceeds the 108 available incidence slots. The original caller and the private-capacity intermediate both passed their direct transitive axiom checks. The width-six crossing geometry and bipartite-width lemma are also checked. The one-mark width-seven caller is under compilation.

For the proposed exclusion of all grade-ten roots with nine bare high neighbours at rank ten, the independent-complement branch now has a concrete arithmetic certificate. Its inputs are the nine row counts at levels 1–4 and three complementary column degrees. Computing the ordinary-low cap with the natural extra allowance and summing the raw-grade bonus at the original root yields a contradiction at each of the 168 sorted numerical tuples. One of the integer weights 1, 2 or 3 suffices. The extra graph implications requiring Lean checks are that a two-contact complementary column has grade at most eight and that an enlarged row of length nine with two high contacts pays the full grade sum of the three columns. The finite table, both physical transfers and the original caller are in the source queue. Luna is independently checking the four-bin histogram identities. No grade-ten nine-neighbour exclusion has been accepted from the numerical calculation.

### Published rank-eleven certificate catalogue and three-mark ten-cycle exclusion

At independence eleven, `RankElevenLowWord.rank_eleven_original_supplied_profiles_impossible` excludes all 130 supplied labelled profiles on the actual thirteen highs under a grade-nine ceiling. Lean checks the signed weights against the masks of the same 54 lows with natural free-slot subtraction. The input to each exclusion includes an embedding of the highs matching the specified bare graph and grade labels. The root caller `rank_eleven_original_supplied_profile_cuts` transfers the result to the original graph, and both `safe_fourteen_of_thirteen_high_remaining_supplied_profile_cuts` and `transversal_of_thirteen_high_remaining_supplied_profile_cuts` consume it. The remaining hypotheses are contradictions at independence ten, eleven and twelve, including a proof at rank eleven that each surviving assignment is covered or impossible by another argument.

At independence twelve, `AfterIsolation.rank_twelve_original_two_regular_cycle_ten_impossible` excludes an ordinary spanning ten-cycle on the ten unmarked highs when the three other highs each have eight low spokes and every unmarked high has two bare high neighbours. It treats all surviving mixed grade assignments. The accompanying width-six theorem `AfterIsolation.rank_twelve_original_two_marks_grade_nine_maximum_width` forces at least seven highs into every maximum twelve if there are at least two marks and all bare grades are at most nine. Both use the original counterexample hypotheses. The one-mark and split-cycle cases remain under investigation.

At independence ten, `RankTenJoint.rank_ten_original_nine_neighbours_nonindependent_complement` constrains a grade-ten root with nine high neighbours P when the other four highs contain an ordinary edge. At most one row of P has two bare high contacts, each has at most three, and each of the three other nonpivot highs has at most two bare contacts to P. A stronger possible contradiction is under source check.

The three rank-specific results and the common cutoff use a subset of `propext`, `Classical.choice` and `Quot.sound`. The pinned incremental aggregate passed all 1,631 named transitive checks. The full changed-module audit passed for 43,143 declarations in 1,857 modules since `5b657996`, including all 77 source modules added after `b426636b8b89ebfbeb20618b16d7d27484c936a5`. Resolved 4675 project source modules in acyclic order. The separate full project-source rebuild continues. Both compressed audit reports are retained in this commit.

The audit commands were `.local/order67-thirteen-high/round4-lead/recheck-mod.ps1`, `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py full-profiles` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/full-profiles-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/full-profiles-all-constants`. From this commit the module-wide audit can use its default revision and omit the extra module list.

### Rank-eleven catalogue and three-mark ten-cycle, 13:30 NZDT

The common original graph caller `RankElevenLowWord.rank_eleven_original_supplied_profiles_impossible` has now passed, along with `rank_eleven_original_supplied_profile_cuts` and both the safe-fourteen and transversal consumers. The catalogue contains 130 checked profiles. Its graph caller assumes independence eleven and a grade-nine ceiling, and applies to every embedding of the actual thirteen highs that matches a listed bare graph and its grade-nine labels. Global coverage of the surviving graphs by those profiles remains open.

Luna's `AfterIsolation.rank_twelve_original_two_regular_cycle_ten_impossible` has passed the compiler and direct axiom check. It assumes three marks, exactly two bare high neighbours at each unmarked high and an embedding of a spanning ordinary ten-cycle on the unmarked highs, in addition to the original rank-twelve counterexample hypotheses. Both the single-grade-eight and mixed-grade cases are excluded. The four-cycle plus six-cycle caller is in preparation. The new aggregate has frozen 77 additional source modules after `b426636b8`.

For a rank-ten grade-ten root with nine bare high neighbours P, the ordinary-edge case on the complementary four highs has a proposed contradiction using weight one plus weight two. It demands 211 units while its nine rows contribute at most 23 each, with at most three one-unit supplements. The pointwise bound is checked as `RankTenJoint.nine_complement_double_score`. The original caller is under compilation. With independent complement, a new numerical reduction uses only the histogram of the nine contact counts and the three complementary column degrees. Under the further candidate bound that every complementary high of two contacts has bare grade at most eight, one of the weights 1, 2, 3 rejects each of 168 candidate numerical tuples. This is discovery evidence. The graph proof needs the column grade bound, a retained nine-neighbour extension at every row where the strong low budget fails, and the transfer of the histogram and pointwise scores to the original graph.

### Working proofs after the zero-mark publication, 13:20 NZDT

The remote readback is `b426636b8b89ebfbeb20618b16d7d27484c936a5`. The 128 additional rank-eleven mask certificates and all eight constituent catalogue groups now pass kernel checking. The combined module's first compile reported a recursion-depth error on the length of its 130-entry list. The length proof has been changed to split the list at its eight append boundaries. The combined original-graph exclusion and its cutoff consumer are being rechecked. The remaining membership problem is to send every surviving actual high graph and assignment of grade-nine labels into the checked catalogue.

The rank-ten caller `RankTenJoint.rank_ten_original_nine_neighbours_nonindependent_complement` passed its direct transitive audit. In an original rank-ten counterexample let x have bare grade ten and nine high bare neighbours P. If the four other highs contain an ordinary edge, every vertex of P has at most three bare high neighbours, at most one has exactly two, and each of the three highs outside P and x has at most two bare contacts to P. The complementary independent case is under compilation.

The rank-twelve intermediate theorem `AfterIsolation.two_marks_ten_regular_nine_endpoint` passed. For ten unmarked vertices with bare degree two within this set and two among all highs, a grade-nine root forces an actual terminal with eight highs. Five are grade-nine members of this set, both original high neighbours are retained, and the root has at least four private lows. Its hypotheses include at most two marks, grade at most nine on these ten, and grade at most eight on the remainder. The original caller for two marks and one additional isolated high is pending. For a grade-eleven root, the existing graph-to-row proof also exposes a three-vertex omitted core. Replaying all labelled root positions found rejecting traces for 715 one-mark and 540 two-mark sorted presentations. Acceptance of this further spoke bound requires kernel checking both the 1,255 traces and coverage of the physical row menu.

Luna continues the mixed three-mark cycle proof and the independent rank-eleven (9,7) orbit proof. The latter has an executable Boolean classifier. An opaque membership decision in a row-mask operation blocked its first kernel reduction. Terra's `AfterIsolation.three_private_fives_and_extra_missed_low_impossible` passed with an independent, ordinary-low-pure support of eight highs, three omitted highs with five private lows each and one further missed low attached to a different high. Establishing the required purity or additional private lows for the selected (8,6) vertex on the two-mark shape remains open.

### Published zero-mark exclusion and its consuming reduction

The original-graph theorem `RankTwelveSupport.rank_twelve_exists_eight_spoke_high` forces a high with eight bare low neighbours. It assumes a K₄-free graph on 67 vertices, exactly thirteen highs, independence twelve, and at most thirteen vertices in every safe set. In the putative zero-mark branch, an actual maximum independent twelve omits four or five highs. The finite certificates cover all seven four-vertex and fourteen five-vertex triangle-free omitted cores, and the physical sorted rows meet the certificate hypotheses. The final contradiction is `RankTwelveSupport.rank_twelve_zero_marks_impossible`.

Under precisely the same original hypotheses, `rank_twelve_original_positive_mark_cases` obtains one to three eight-spoke highs, high width at most ten for every independent set, and the actual nine-core and extension rows. Every independent eight inside the highs has ordinary neighbours among at least 39 of the 54 lows. Terra's stronger `Reservoir.pool_bound_fifteen` applies to any subset D of a finite K₄-free graph if independent subsets of D have size at most four and ambient-safe subsets of D have size at most five.

The updated consumers `safe_fourteen_of_thirteen_high_remaining_positive_mark_cases` and `transversal_of_thirteen_high_remaining_positive_mark_cases` each retain three contradiction hypotheses. At independence ten the maximum bare grade is nine or ten, with at most nine bare high contacts at any vertex. At independence eleven the grade ceiling is ten and the low-spoke ceiling is seven. Actual mixed-grade pattern coverage remains incomplete. At independence twelve precisely the positive mark counts one through three remain under the above necessary conditions. The earlier Round 4 crossing and Batch 1 weighted transfers are proved on the original graph. The rank-by-rank table below records the exclusions since `5b657996`.

This publication adds 129 source modules to `ccc93c2496dd7843c2ba6e0d30f744094c2a48ac`. The pinned incremental aggregate passed 1,549 named transitive checks. The full changed-module audit passed for 34,213 declarations in 1,780 modules. Every check used a subset of `propext`, `Classical.choice` and `Quot.sound`. Resolved 4598 project source modules in acyclic order. The separate full project-source rebuild is still in progress. The reports are in `Order67ThirteenHighRound4AxiomAudit.txt.gz` and `Order67ThirteenHighRound4ModuleAudit.txt.gz`.

The audit commands were `.local/order67-thirteen-high/round4-lead/recheck-mod.ps1`, `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py zero-wave` and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/zero-wave-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/zero-wave-all-constants`. From this commit the module-wide audit can use its default revision and omit the extra module list.

### Rank-twelve zero marks excluded, 13:08 NZDT

The original graph transfer is complete. `RankTwelveSupport.rank_twelve_zero_marks_impossible` excludes the case where every high has at most seven bare low neighbours. `RankTwelveSupport.rank_twelve_exists_eight_spoke_high` produces an actual high with eight bare low neighbours. Both assume K₄-freeness on 67 vertices, exactly thirteen highs, independence twelve and that every safe set has at most thirteen vertices. Both passed the pinned compiler and direct transitive audit with only the three allowed axioms. The local branch frontier at independence twelve is now exactly the positive mark counts one, two and three, subject to the earlier reductions.

The graph proof sorts the rows of an actual maximum and covers its omitted core by the checked triangle-free atlas. All seven order-four cores and all fourteen order-five cores passed. The actual-row consumers are `RankTwelveSupport.four_core_actual_impossible` and `RankTwelveSupport.five_core_actual_impossible`. The separate intermediate theorem `RankTwelveSupport.rank_twelve_zero_mark_maximum_omits_five_highs` applies to every given independent twelve-set in a putative zero-mark graph. The zero-mark exclusion was built with the pinned compiler against cached dependencies. Its dedicated output is in `.local/order67-thirteen-high/generalisation06-lead/priority-graph-consumers`. The last pushed aggregate is `ccc93c2496dd7843c2ba6e0d30f744094c2a48ac`. The positive-mark consuming theorem, new aggregate and source rebuild are in progress.

### Integrated proof-catalogue audit, 12:58 NZDT

The pinned aggregate passed all 1,474 named transitive reports. The all-constant audit passed for 29,104 declarations across 1,651 project modules changed since `5b657996`. Resolved 4469 project source modules in acyclic order. The complete compiler and constant reports are in `Order67ThirteenHighRound4AxiomAudit.txt.gz` and `Order67ThirteenHighRound4ModuleAudit.txt.gz`. This was an incremental aggregate build. The separate rebuild from project sources continues. The first aggregate invocation used five incorrect fully qualified names for imported helpers. Using the names emitted by their source checks fixed the audit requests.

All seven four-core and fourteen five-core finite certificates for the zero-mark branch now pass, including `RankTwelveSupport.tally_5_6_covered`. The four-core consumer `RankTwelveSupport.four_core_actual_impossible` checks for the actual monotone rows. The five-core and original-graph consumers are being checked separately. The rank-ten safe-set and transversal consumers `safe_fourteen_of_thirteen_high_remaining_star_cuts` and `transversal_of_thirteen_high_remaining_star_cuts` have also passed their direct reports in the working tree. Their three middle-rank contradiction hypotheses remain.

Terra's canonical original-graph `Reservoir.thirteen_high_eight_support_missed_lows_at_most_fifteen` now proves that an independent eight-set inside any thirteen-set H has ordinary contacts to at least 39 vertices outside H. It assumes a K₄-free order-67 graph, independence twelve and the safe-set cap of thirteen. The standalone pool proof and this caller have direct transitive reports. Luna's spanning-ten-cycle argument now has both its single-eight and paired-support lemmas checked. The other Luna context is certifying the 122 sorted rank-eleven (9,7) orbit representatives. The unconditional cutoff remains open.

### Live proof frontier, 12:47 NZDT

The remote branch was verified at `cc88ee4b1d6d224d7817cee54dcdafb66a93afb3`. The repaired rank-twelve caller and the combined consuming theorems `safe_fourteen_of_thirteen_high_remaining_proof_catalogue_cuts` and `transversal_of_thirteen_high_remaining_proof_catalogue_cuts` have passed the pinned compiler. Each consumer still requires contradictions for the three middle ranks. The aggregate and all-constant recheck is running on a frozen set of 124 source modules since `e31bf3cb1`.

Terra's isolated source and direct audits now establish `Reservoir.pool_bound_fifteen` for every subset D of a finite K₄-free graph whose independent subsets have cardinality at most four and whose ambient-safe subsets have cardinality at most five. Then D has at most fifteen vertices. Its width-eight caller `Reservoir.anticomplete_eight_pool_bound_fifteen` requires an independent eight-set, actual ordinary anticompleteness, disjointness, independence number at most twelve, and the safe-set cap of thirteen. Terra is rebuilding the four proofs under canonical names and deriving that eight independent highs ordinarily hit at least 39 of the 54 lows. Applying this to a mixed three-mark endpoint still requires ordinary anticompleteness for its selected highs.

All seven four-core finite roots and thirteen of the fourteen five-core roots for zero marks have checked in Lean. The remaining root is five-core index 6. Both core-level consumers and `RankTwelveSupport.rank_twelve_zero_marks_impossible` are queued. Luna has checked `AfterIsolation.exists_regular_cycle_support`, including the private-low capacity for a selected six-spoke high. The original spanning-ten-cycle exclusion depends on the remaining single-eight and mixed callers. The independent Luna context is repairing kernel evaluation of the 122 proposed rank-eleven normal forms. The signed low-mask bank has passed more than ninety of its 128 new per-record modules. Physical high-shape coverage of the full bank is open.

The lead is checking two more original-graph reductions. At rank ten the nine-neighbour case splits according to ordinary independence of the four remaining highs. At rank twelve, with two marks and a third high isolated in the bare high graph, the proposed proof excludes two-regularity on the remaining ten. A grade-nine root would force an eight-high terminal with zero deficit, four private lows and all five selected regular highs of grade nine. Propagating along their bare contacts would require more than the low-side incidence capacity. These reductions are awaiting compilation.

### Checked original rank-ten exclusion and nine-core repair, 12:37 NZDT

Lean has excluded every ten-bare-high-neighbour root. In `RankTenJoint.rank_ten_original_bare_high_contacts_le_nine`, the only inputs are a graph on 67 vertices, K₄-freeness, exactly thirteen vertices of bare degree at least six, independence number ten, and the assumption that every safe set has at most thirteen vertices. Every vertex has at most nine bare neighbours among the highs. This closes all 352 enumerated high patterns with a ten-contact root, independently of their enumeration. The proof uses the actual ten neighbours, the weight-two inequality, the retained-pivot width bound, equality of all ten local scores and the ordinary-degree obstruction at the two other highs.

For a vertex of bare degree ten with exactly nine bare high neighbours P, `RankTenJoint.rank_ten_original_nine_neighbours_contact_counts` also passes. Among P, the number with exactly two bare high contacts plus four times the number with at least three is at most thirteen. The same five original-graph hypotheses suffice. Maximum grade nine and maximum grade ten with fewer than ten high neighbours remain open.

The repaired six-module rank-twelve chain has now compiled in full in a fresh output directory, using the pinned compiler and cached upstream modules. The rebuilt original caller `HighCut.rank_twelve_original_positive_nine_core` requires the same graph, safe-set and high-count assumptions, independence twelve and at least one eight-spoke high. It supplies the actual nine-core labelling, the extension vertices and all their bare incidences. The recomputed archive records the direct transitive reports of the restored foundation, the renamed caller, the four intermediate modules and the new rank-ten declarations. All use only the three allowed axioms. The project-wide source rebuild and the new combined cutoff audit continue.

The reproducible commands for each of these sources are `open-math-agents/.oma/toolchain/bin/lean.exe -j1 -s65536 --root=. -o <output>/<module>.olean <module>.lean` with the dependency directories on `LEAN_PATH`. For the six-module rebuild the fresh output comes first and the order is Original, Extension, Rows, RowConstraints, Covered, Presentation, all under `Order67ThirteenHighTwelvePositiveNineCore`. Every source contains its named `#print axioms` requests. The archive records the source digests as well as the compiler reports.

### Nine-core source repair at 12:29 NZDT

At `e0d51706762d25a14a1507d7f14ce893404d5d5f`, the foundation `positive_marks_nine_core_original` and the later caller `rank_twelve_original_positive_nine_core` had both been built under the module name `Order67ThirteenHighTwelvePositiveNineCoreOriginal`. Their direct transitive reports used different cached versions. The five-module import cycle accounts for the stack overflow and prevents reproducing the positive nine-core transfer from that revision alone.

The foundation source has been restored from Terra's isolated proof and has compiled again on the pinned toolchain. The later declaration retains its theorem name in the separate module `Order67ThirteenHighTwelvePositiveNineCorePresentation`. A source import check over 3,846 reachable root-level modules found no cycle after the repair. A separate six-module rebuild in dependency order is running with a fresh output directory and the pinned upstream dependencies. The audited three-mark minimum-row caller has its own imports through `PositiveThreeMarksMinimumCore`. It does not depend on the five-module cycle. The rank-ten, rank-eleven and three-mark shared-spoke proofs in the preceding checkpoint also have separate dependency chains.

At independence ten, the retained-pivot step `RankTenJoint.pivot_two_high_nonbare_low_extra_budget` has now passed the pinned compiler and its direct transitive audit. If a high x of grade at least six sees a ten-high-contact pivot by a bare edge and x has at most two bare high contacts, then b(x) + |T| ≤ 8 for every independent family T of ordinary nonbare low neighbours of x. Losing that pivot limits the width of a terminal ten to three. Retaining it forbids all ten highs in the pivot's bare neighbourhood, giving the same width bound. The equality argument on the ten neighbour scores is being checked.

### Checked source checkpoint at 12:20 NZDT

This checkpoint adds 60 source modules to `e31bf3cb1`. The archive `Order67ThirteenHighRound4DirectCheckpointAudit.txt.gz` records the source SHA-256 values and all 91 transitive axiom reports requested in these modules. Every report passed with a subset of `propext`, `Classical.choice` and `Quot.sound`. The pinned project compiler used the existing dependency objects. The previous aggregate audit of 19,439 constants remains the most recent completed module-wide audit. The combined caller encountered a Windows stack overflow during its first build. The three rank-specific callers are being compiled separately to locate it, alongside the separate project-source rebuild.

At independence ten, `RankTenJoint.rank_ten_original_ten_neighbours_omitted_contacts_le_eight` now strengthens the earlier bound of sixteen. Write P for the ten bare high neighbours of x, Q for the two remaining highs, and t for the number of y in P with three bare high neighbours. Then the number of bare P-to-Q edges plus 2t is at most eight. The only graph assumptions are order 67, K₄-freeness, exactly thirteen highs, independence ten and the absence of a safe fourteen. Under these hypotheses `thin_nonbare_low_extra_budget` also proves b + |T| ≤ 9 for a vertex of bare grade b ≥ 6 with at most three high bare neighbours and any independent set T of its ordinary nonbare low neighbours. For a high vertex with at most one high bare neighbour, `one_high_nonbare_low_extra_budget` sharpens the bound to eight. The prior 352 rooted degree-ten candidates satisfy increasingly restrictive tests. The proposed proof excluding all 352 still awaits compilation of its saturation and original-graph steps.

At independence twelve, `AfterIsolation.few_marks_grade_nine_private_low` proves that every marked high owns at least one private low under the grade-nine ceiling and at most three marks, using the established post-isolation conclusions from the original graph. Its counting lemma charges twice the retained-low count against the private fibre plus the number of high incidences into the selected lows. Luna is now checking the full mixed-grade spanning-ten-cycle argument with this input, while the separate rank-eleven row queue continues. The three-mark small-row certificate, mixed rank-eleven callers and six-spoke contradiction below are included in this source checkpoint. The unconditional at-most-thirteen-high theorem remains open.

### Original graph and finite coverage at 12:08 NZDT

The last published revision is `e31bf3cb1e6e55cdda6c5a6ccb49cc467328afd7` on `research/order67-ten-high`. The Round 4 rank-twelve crossing and Batch 1 weighted transfer to the original graph both passed. Their exclusions and subsequent rank reductions since `5b657996285b5811cb51332d53d73f34ed164f16` are tabulated below. The order-67 at-most-thirteen-high cutoff still requires contradictions at independence ten, eleven and twelve.

* At independence ten the largest grade is nine or ten. For a putative root with ten bare high neighbours, the current analytic proof uses the actual ten independent neighbours and the two other highs. Terra checked `ten_rooted_impure_spokes_impossible`. If each neighbour either sees both outside highs by bare edges or has an impure ordinary neighbourhood with every adjacent low bare, both outside highs see all ten neighbours. An outside high with at most two bare contacts into the ten would then exceed ordinary degree thirteen. The new weight-two and pivot-width proof aims to deduce those hypotheses. Its final original-graph caller is still under compilation.
* At independence eleven the grade ceiling is ten and the spoke ceiling is seven. Luna checked `RankElevenLastShape.LabelledGradeTen20793605.labelled_20793605_actual_grade_ten_exclusion` on the actual labelled high graph. It requires a six-spoke ceiling, grade at least nine at every high, a grade-ten centre and grade at most nine elsewhere. Ordinary locality forces six pure grade-nine highs in one terminal ten, contradicting its purity bound. The lower grade and six-spoke assumptions remain essential inputs to this theorem. Mixed grades and the global coverage of the finite shortlist remain open. The 216-row crossing calculation and the independent (9,7) orbit enumeration continue.
* At independence twelve the zero-mark branch has omitted cores of order four or five. The positive branch has one to three marks. The mixed two-regular subcases and the grade-nine six-spoke exclusion are recorded below. Terra's `HighCut.original_three_marks_in_nine_small_row_catalogue` passed the pinned compiler and its direct transitive audit. With the original graph assumptions, independence twelve and three marks, the actual minimum-degree unmarked root has a nine-vertex core indexed in the complete 1,897-entry atlas. Its extension row belongs to the explicit 130 masks of size at most three and satisfies the independence and minimum-degree tests. The numerical total 29,862 after applying those tests still awaits exact kernel enumeration.

The six-spoke original exclusion, the grade-eight floor on the two-regular face, the minimum-degree upper bound of three and the rank-eleven graph-65 and graph-43 mixed callers have passed their respective project-source checks. The aggregate on the published revision passed 1,321 named audits and all 19,439 constants across 1,527 changed modules. The next consumer is `safe_fourteen_of_thirteen_high_remaining_proof_catalogue_cuts`, with a corresponding transversal theorem. Their build and the full new aggregate audit are in progress. A separate source rebuild continues against the pinned Mathlib installation.

### Further original-graph checks at 11:52 NZDT

`AfterIsolation.rank_twelve_original_three_marks_small_unmarked_degree` now checks under the original counterexample hypotheses and exactly three marks. It produces an unmarked high with at least six low spokes and at most three bare high neighbours. A grade-ten bare row cannot satisfy the terminal floors if every unmarked high has at most five spokes. Without grade ten the same assumption fails the marked row. The search at a minimum-degree unmarked high can therefore discard degrees four and five. Terra's independent numerical count places 17 presentations at degree four and one at degree five. The numerical population counts are still pending kernel enumeration.

`HighCut.rank_twelve_original_positive_nine_core` and `HighCut.original_three_marks_edgeless_minimum_core_impossible` both passed. The first supplies the atlas label, actual rows and edges for any positive number of marks. The second excludes the empty nine-core on a minimum-root presentation with three marks. The checked degree test at each core label is `HighCut.minimum_root_row_degree_test`: the size of the extension row is at most that core degree plus one when the core label belongs to the row. A row of size at most three and the degree test are being combined in a single original caller.

The rank-eleven original caller `RankElevenLowWord.rank_eleven_original_first_sixteen_impossible` applies to all sixteen members of the first finite certificate bank. Both the degree-nine membership and the bare adjacency are tested on a labelling of the actual highs. The second sixteen-member bank has also checked numerically in Lean. The rank-ten weight-five proof compiled in its initial form and gives at most sixteen bare contacts from the ten bare high neighbours of a root into the other two highs. The shared arithmetic lemma and its sharper nonbare-low version are in progress. The three-mark shared-spoke proof now has compiled private-fibre, capacity, two terminal orders and low-purity lemmas. The original exclusion subsequently passed the pinned compiler and its direct transitive audit. The new aggregate is being built.

For the mixed two-regular case the next proof uses the checked uniqueness of an eight-high support on a spanning ten-cycle. If there is a single unmarked (8,6) high, an endpoint containing it has zero low excess. Each of the five opposite roots has the same high support and must retain four exclusive lows. On the selected side, the spoke sum is 58 and the other four unmarked roots own at least twelve exclusive lows. The per-low bound would give at most 108 for a total of at least 110, from 58 + 12 + 2 × 20. The sources `TwelvePrivateCapacitySplit`, `TwelveSelectedEightFourPrivate` and `TwelveCycleTenSingleEight` (all prefixed `Order67ThirteenHigh`) are under kernel checking.

### Working checkpoint at 11:30 NZDT

The remote research branch was read back at `e31bf3cb1e6e55cdda6c5a6ccb49cc467328afd7`. Both published audit files include clean transitive entries for `centre_local_and_three_nines` and `spoke_forces_nine_nonneighbour`. An earlier failed compiler log still contains the temporary error constant `sorryAx`. The successfully promoted spoke object and its isolated source-check object are byte-identical. The full project-source dependency rebuild is still running.

Two further original rank-eleven exclusions have passed the pinned kernel. Under the order-67 counterexample hypotheses, independence eleven and grade ceiling nine, `RankElevenLowWord.rank_eleven_original_graph43_mixed_impossible` excludes graph 43 with all labels except zero of grade nine. Its score is 60 against 54. `RankElevenLowWord.rank_eleven_original_graph65_mixed_impossible` excludes graph 65 whenever labels 3 through 12 have grade nine, allowing all eight choices of grade-nine membership on labels 0, 1 and 2. In both statements the labelling is onto the actual high vertices and reflects bare adjacency. The three standard axioms suffice for both. Sixteen additional 8,192-word certificate computations have now passed, including the eight used for graph 65. The bank is checking the remaining supplied records.

At rank twelve, `AfterIsolation.rank_twelve_original_two_regular_grades_eight_nine` assumes the original counterexample at independence twelve, three eight-spoke highs and exactly two bare high contacts at every other high. It proves grade eight or nine at every high and produces an actual (8,6) high. The grade ceiling follows from the graph hypotheses. The checked `three_marks_six_spokes_mark_endpoint` puts every marked probe at order eleven with six selected highs, two marks, five retained lows, zero low-side excess and raw degree sum 77, under maximum grade nine and at most six spokes off the marks. Under the same caps the (9,6) probe has only the order-ten and order-eleven alternatives in `three_marks_six_spokes_nine_endpoint`. The final shared-low capacity contradiction is in elaboration.

Luna checked `rooted_nine_seven_orbit_profile` on the original rank-eleven graph, including the least code under the full root-pair stabilizer. Coverage of the proposed 122 normal forms and the grade-ten propagation caller are being checked separately. Terra checked the three-mark minimum-degree insertion on an actual unmarked root and its nine-vertex core, and proved an empty row is equivalent to a bare-isolated root. The numerical census has 29,880 presentations after the minimum-degree test. This census still requires kernel coverage. The lead is formalizing a separate original-graph bound that would restrict the minimum degree to three. The unconditional safe-fourteen theorem remains open at ranks ten, eleven and twelve.

### Working results after the published revision 58ea0a839, 10:44 NZDT

At independence twelve, `RankTwelveSupport.rank_twelve_original_positive_high_width_le_ten` has passed Lean. Assume the original order-67 graph is K₄-free, has thirteen highs, has no safe fourteen and has independence twelve. If at least one high has eight bare low neighbours, every ordinary independent set contains at most ten highs. The actual-graph projection and both two-column crossing tables have passed. No grade ceiling or catalogue premise occurs in the theorem. The remaining zero-mark crossing has omitted cores of order four or five. The regular three-mark face is already excluded.

At independence eleven, the corrected graph-101 sparse payments, score and sparse-cost distinctness have passed. The graph projection now includes `original_row_geometry`, `outside_labels_map` and `projected_words_disjoint`. These transport the actual omitted highs, retained-low demand and row allowance to the thirteen labels. The universal certificate caller and the 8,192-word graph-101 coverage are still being checked. At independence twelve, `RankTwelveMask.nonbare_low_probe` passed on the actual independent start formed by adjoining a nonbare ordinary low neighbour. It accounts for one fewer enlargement and for the centre's residual charge. These local results each have a direct transitive axiom report with only the three permitted axioms.

Luna's rank-eleven workers retain the grade-ten propagation and six-hub array work, and the normalized six-by-seven (9,7) presentation. Terra is compiling the alternative original-graph caller for the 42-edge reservoir exclusion and checking minimum-degree atlas coverage. The full clean cutoff build has reached the rank-twelve grade-eleven dependencies. The published aggregate at `58ea0a839dacb8573f3fe6ffb138b2867684c642` is incremental. The proposed sixty-low contradiction for one or two marks on a two-regular unmarked set is awaiting its original caller.

At 10:56 NZDT, Terra had compiled the seven canonical 42-edge modules and both consumers, `safe_five_independent_four_reservoir_card_le_sixteen` and `rank_twelve_original_regular_three_marks_impossible`. Each reported only the permitted axioms. Luna's `rooted_nine_seven_normalized_profile` passed on the actual graph, sending the two root neighbours to positions zero and one while preserving every crossing incidence and all six column counts. The link to a representative of the 122-array table remains open. All 64 graph-101 mask blocks have passed and the arithmetic layer passed a clean seven-source rebuild. The finite aggregate and original-graph caller are being checked. At three marks and maximum grade nine, `nine_seven_neighbour_forces_four_private` proves that a grade-at-most-eight old neighbour of a (9,7) root has grade exactly eight and the root has at least four private physical lows, assuming each unmarked high has two bare high neighbours.

The three-mark six-spoke proof in the Batch 6 extras now has its two integer terminal lemmas. At an eight-spoke root the only admissible terminal has order eleven, six highs, two marks, five retained lows and zero low excess. For a grade-nine six-spoke root the arithmetic leaves orders ten and eleven. Establishing these inequalities in the original graph and excluding both orders are separate steps. The proposed graph proof uses the isolated-mark balance to show five of each mark's spokes are private. It then bounds how many selected low-pure highs can meet the three shared spokes. This proof assumes all unmarked highs have at most six spokes, every grade-nine high has six, and all high grades are at most nine. The native positive shortlist has fourteen two-mark grade records: six on two shapes with two unmarked high degrees one, two on shapes with one additional isolated high, and six with two grade-ten candidates. None of these record counts supplies atlas coverage.

At 11:05 NZDT the kernel had verified `RankElevenLowWord.from_checked_words_valid` and `original_strict_word_certificate_impossible`, including the natural free-slot payment, disjointness and both physical score transfers. `graph101_all_masks` passed on the full 8,192-word domain with axioms `propext` and `Quot.sound`. The specific graph-101 caller is queued. `AfterIsolation.few_regular_nine_endpoint` passed with the usual three axioms: it forces only one mark, a local eleven-set, six selected unmarked grade-nine highs, both old high neighbours, exactly two selected neighbours at every opposite unmarked high and at least five retained lows exclusive to the root among unmarked highs. The family count using this endpoint is in progress. `RankTwelveMask.physical_markdrop` passed on the physical graph. Its hypotheses are a zero-low-excess marked terminal, a second selected mark, a selected low-pure high family of size twice the available discarded-low bound, and the actual retained-low lower bound. Its conclusion is a low joined by bare edges to the root, another mark and at least one further high.

Terra checked `HighCut.positive_marks_nine_core_actual_rows` in isolation. Selecting nine unmarked actual highs leaves exactly one, two or three unmarked extension vertices at mark counts three, two or one. The extension keeps edges within the unmarked remainder and uses the previously verified ordinary isolation at the marks. Catalogue exhaustion for those extensions remains open. On the zero-mark branch a separate numerical check of 245 two-vertex-cover presentations found no surviving grade ceiling. This computation has no role in a Lean exclusion.

At 11:11 NZDT, both new original-graph exclusions had passed. `RankElevenLowWord.rank_eleven_original_all_nine_graph101_impossible` excludes the actual labelled shape at independence eleven when all high grades are nine. The proof checks the score of 379 against the physical cap of 378 and exhausts all 8,192 masks. `AfterIsolation.rank_twelve_original_few_marks_not_two_regular` proves that if one or two highs are eight-spoke marks at independence twelve, at least one unmarked high has a number of bare high neighbours different from two. With two marks the saturated half is too small. With one mark the actual twelve grade-nine roots require sixty distinct lows. Both statements have only the original graph hypotheses in addition to the stated branch conditions and have passed their direct transitive axiom audits. This eliminates every one of the four two-regular one-mark records from Batch 6. Proving that every actual one-mark graph reaches one of those records remains necessary to close the branch.

The full Batch 5 and Batch 6 native replays completed. In Batch 5 the true natural free slots change 687 row upper bounds across 76 profiles and change 81 root minima when compared with signed free slots. The supplied weights have strict exact scores on all 130 profiles across 79 graphs. They use 6,571 probe rows and 60,507 possible low masks summed across profiles. Graph 101 now has a Lean original caller. The second selected numerical profile is graph 43 with twelve grade-nine highs. It requires 60 against 54 and has twelve admissible root rows. Batch 6 independently recovered 134 positive profiles, 159 leaves and 25 splits; the native results remain computational evidence.

The unconditional cutoff is open. At most twelve highs and independence nine and thirteen are resolved. The remaining cases concern a K₄-free graph on 67 vertices with exactly thirteen highs, independence ten, eleven or twelve, and every safe set of size at most thirteen. The detailed entries below give the successive exclusions since `5b657996285b5811cb51332d53d73f34ed164f16`. Published revision `2d6e7a69010325eafe3ff881f93842cec60cd49a` passed 835 named reports. The subsequent audit of every constant from the 1,168 changed Lean modules passed for all 14,531. The current aggregate passed 3,589 of 3,589 named transitive reports. Its module-wide audit passed for all 63,491 constants in 3,112 changed project modules. This was an incremental build on pinned Lean 4.33.1. The separate source rebuild is still running.

**Current proof frontier.** At independence ten, the maximum bare grade is nine or ten. Every grade-ten high has at most eight bare high neighbours. At eleven, every high has grade at most ten and at most seven spokes. The checked 130-profile catalogue applies to labelled high graphs under the grade-nine ceiling. At twelve, the number of eight-spoke highs is one, two or three. At each count some unmarked high has bare high degree different from two. Independent sets contain at most ten highs. With three marks, a grade-ten high has four or five spokes. Under the grade-nine ceiling, every independent twelve-set contains at least seven highs.

| Independence | Current original-graph conclusion | Remaining proof obligation |
| --- | --- | --- |
| 10 | The grade-eight ceiling, grade ten on each of 445363, 477713 and 481670, and every grade-ten root with at least nine bare high neighbours are excluded. | Exclude maximum grade nine. At grade ten, establish coverage by excluded shapes or handle the remaining graphs with the eight-neighbour bound. |
| 11 | Every high has grade at most ten and at most seven spokes. At grade nine throughout, at most ten highs have seven spokes. Under the grade-nine and six-spoke caps the matched cut forces an exceptional neighbour. `rank_eleven_original_grade_ten_neighbours` proves each (10,5) high is pure and either meets another grade-ten high by a bare edge or there are at least two (9,7) highs. Every ordinary low neighbour at (10,4) is bare. | All 130 supplied labelled profiles are excluded under the grade-nine ceiling. Prove they cover the remaining high graphs and grade assignments, and exclude the grade-ten case under the original hypotheses. |
| 12 | The original independent-support crossing and the weighted Batch 1 caller passed. All zero-mark graphs and all positive-mark two-regular unmarked graphs are excluded. An independent eight-high support has ordinary neighbours among at least 39 lows. With three marks no high has grade eleven. | Exclude the remaining one-, two- and three-mark graphs with irregular unmarked degrees. |

At the earlier rank-ten checkpoint, write b, c, ℓ, d and p for bare degree, low bare spokes, ordinary low contacts, ordinary degree and the purity indicator. The remaining inequalities under the grade-eight ceiling are `6b + c + 2ℓ ≤ 61 + 2p` and `5b + d ≤ 47 + p` at each high. Luna’s `grade_eight_six_impossible` rules out a genuine (8,6) bare row when every grade-eight high has ordinary degree at most ten. Its private fibers contain at most 16 vertices, while domination forces at least 20. The ordinary-degree cap was subsequently proved from the original ceiling, as detailed below. The other Luna context checked shape 481670 and is treating the two remaining grade-ten shapes 445363 and 477713. The no-A and older certificate sources have been preserved.

At rank eleven, `rank_eleven_maximum_a_contact_bound` applies to **every** independent eleven-set (J) and high (u) outside it. If (r) counts all bare contacts from (u) into (J), (q) counts its bare contacts into the selected lows, (t) counts selected highs and (a) counts selected (9,7) highs, it proves `10 + r + q ≤ 3t + a`. Thus a nonbare high neighbour at (10,4) requires at least three (9,7) highs in the actual eleven formed from the bare row and that neighbour. A nonbare low neighbour at (10,3) requires at least two.

At rank twelve, `LocalEndpoint.Endpoint.mark_free_eleven_terminal` shows that a mark-free independent eleven in the presence of at least four marks forces exactly four marks, one enlargement to twelve, exactly two selected marks, zero selected deficit and zero outside-low excess. The effective floor at order twelve is 84. The two new marks cannot replace a high, since restoring that high would produce an independent thirteen. Thus `AfterIsolation.four_marks_eleven_old_highs_survive` gives seven spokes on every originally selected high. `AfterIsolation.four_marks_original_grade_ten_pure` derives the grade-ten ceiling and complete purity of each grade-ten neighbourhood from the original graph hypotheses and at least four marks. Complete purity is the additional restriction beyond the previous grade cap.

Terra independently replayed the full Batch 4 native catalogue. It agreed on 20,797,002 triangle-free thirteen-vertex shapes, 992 candidates entering the last pass, 930 surviving the mixed-only pass, and zero surviving the mixed and private pass. The ten-vertex control contained 12,172 shapes. `RankTenJoint.original_grade_le_eight_of_atlas_joint_replay` proves the Lean implication from an atlas cover and accepted step sequences for **all** its entries. It checks updates of the grade, ordinary degree and low degree, the pure-nine private step and the maximum-ten test. The native census has no logical role in this declaration.

The two grade-ten rows have now been checked against the residual (9,7) high at the four-mark terminal. The main isolated source build has passed the earlier rank-thirteen caller repair and is rebuilding five-mark dependencies. A second project-source build is rebuilding the rank-ten rows and positive-mark consumer. The aggregate audit uses pinned Lean 4.33.1. The rank-ten analytic, rank-eleven neighbour and rank-twelve purity declarations have each passed their direct transitive axiom checks. The pinned cached aggregate passed all 408 requested transitive reports with only `propext`, `Classical.choice` and `Quot.sound`. The four row aggregation lemmas were moved after their dependencies and recompiled before this audit. The retained log is `.local/order67-thirteen-high/generalisation04-lead/grade-ten-purity-408-axioms.log`. Verification commands were `round4-lead/compile-queue.ps1 -Modules ...`, `round4-lead/recheck-mod.ps1` and `python .local/order67-thirteen-high/round4-lead/verify-aggregate.py grade-ten-purity`. The native replay log is `.local/order67-thirteen-high/generalisation04-terra/native-joint9-resume.log`. The historical entries below record the hypotheses and status at successive revisions.

## Four and five marks excluded, three-mark grade-eleven branch closed

The preceding published revision was `0f6f809d941ba666b6e3e7bc0fc08c21f5935328`. The original graph at independence twelve has **at most three eight-spoke highs**. Both `thirteen_high_rank_twelve_eight_spoke_count_le_four` and `thirteen_high_rank_twelve_eight_spoke_count_le_three` take only K₄-freeness on 67 vertices, exactly thirteen highs, no safe fourteen, and independence twelve. The actual high set is the vertices of bare degree at least six.

The five-mark and four-mark arguments reuse the private-holder and terminal counting proofs at independence thirteen. Their rank-dependent inputs were reproved for independence twelve, including the crossing shortage sum, the grade and purity bounds, and high isolation. The new shared statements in `FiveMarkedRanks` and `FourMarkedRanks` explicitly allow independence twelve or thirteen. A step conditional on the existence of an independent thirteen uses the actual independence bound at twelve. `FiveMarkedRanks.five_isolated_impossible` and `FourMarkedRanks.four_no_mixed_impossible` close the two transfers. Terra independently proved `AfterIsolation.original_graph_five_marks_grade_tens_at_most_two` via an actual row giving incompatible raw bounds of 96 and 93 in the three-ten subcase.

For a grade-eleven high with c low spokes and m positive marks, `AfterIsolation.grade_eleven_spokes_and_purity` proves `2m+c≤9` and complete purity if `2m+c>2`. At three marks only (11,2) and (11,3) initially remain. In (11,3), the eight high bare neighbours leave only one further unmarked high. A grade-nine leaf has to meet both the root and that high. `AfterIsolation.ElevenThreeFrame.no_nine_leaf` excludes every endpoint of its bare nine, while the root's own eleven must grow to a twelve with two new marks, forcing a grade-nine leaf. This gives `AfterIsolation.three_marks_no_eleven_three`. In (11,2), all nine other unmarked highs are bare leaves. Terra's `AfterIsolation.three_marks_no_eleven_two` obtains an (8,7) leaf whose local nine retains the root and two pure marks. The ordinary degree ledger requires at least 106 against an upper bound of 105. The marked low-neighbour purity required here follows from the original empty (10,8) theorem.

`rank_twelve_original_mark_cases` consumes both exclusions and both mark-count transfers. Its zero-mark alternative includes a grade-ten high, no (9,7) high, and four or more selected (8,7) highs on every maximum twelve. The positive alternative has one to three marks, the checked isolation, pointwise grade bound, the grade-eleven restrictions and a grade-ten ceiling at count three. `safe_fourteen_of_thirteen_high_remaining_profiles` and `transversal_of_thirteen_high_remaining_profiles` consume this theorem and the verified rank-ten existence of a grade of at least eight and rank-eleven universal grade-ten ceiling. The conclusions still depend on excluding those three original-graph profiles.

Luna's analytic rank-ten worker has checked the private upper bound of 22 on the actual (8,6) bare row, the matching domination-based lower bound, and the resulting lower bound of 24 on the sum of its two old high anchors' ordinary degrees. The bound d≤10 at grade eight from the first retained-eight step is sufficient to force both old high grades at most seven. The other Luna context has checked the finite support pools and excess witnesses for 445363 and 477713 and is proving the propagation on the actual graph. For the alternative labelled support IJKLM at root A in 445363, the three omitted witnesses are B, C and D. They give a required selected grade sum of 47 against capacity 46. Earlier shape 481670 already has its original-graph caller. Terra has moved from the closed three-mark grade-eleven case to the all-nine cycle configurations.

The lead's independent diagnostic over 12,172 possible unmarked ten-vertex shapes at three marks retains 22 after grade-ceiling propagation and 3 after exact grade branching. The three indices are 2, 3 and 8810. Each admits the test assignment with all unmarked highs of grade nine. These are untrusted searches for proof directions. At zero marks a separate route removes four independent (8,7) leaves of a genuine maximum twelve. The remaining nine vertices are covered by the existing Lean atlas of 1,897 triangle-free graphs. A diagnostic for their possible leaf attachments is running. Neither numerical search supplies a theorem premise.

The pinned cached aggregate passed all **517 transitive axiom reports**, with only `propext`, `Classical.choice` and `Quot.sound`, including both consuming cutoff declarations. Commands were `round4-lead/compile-queue.ps1 -Modules ...`, `round4-lead/recheck-mod.ps1` and `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py three-mark-cutoff`. Full output is retained in `.local/order67-thirteen-high/generalisation04-lead/three-mark-cutoff-517-axioms.log`. The separate source runs continue through the rank-thirteen mixed five-mark proof and the rank-ten mixed checker. This checkpoint has no completed clean aggregate rebuild.

## Four-mark order-ten exclusion and Batch 4 contact transport

The previous published revision was `46cdaf3a861307be32525831a1c734b958133b75`. In `AfterIsolation.four_marks_ten_tight_profile_impossible`, the order-ten endpoint has four selected highs, one selected mark, six retained low spokes of an omitted mark, deficit at most four and raw degree 67. Its two grade-ten highs both have five low spokes. The residual (9,7) high has its own genuine independent bare nine. Its maximum twelve has width eight and retains all four marks. Its root already spends the raw excess, allowing any other omitted high at most two contacts. One of the two grade-ten highs is omitted and has at least three contacts. The contradiction checks on the original adjacency relation.

`AfterIsolation.four_marks_original_near_width_two_reaches_eleven` assumes a K₄-free graph on 67 vertices, thirteen highs, no safe fourteen and independence twelve. Given exactly four marks, a marked high and an actual independent nine with at most two highs retaining at least seven of its low bare contacts, an ordinary-local enlargement endpoint has order eleven or twelve. At least sixteen minus its order of the low contacts survive. The width is at most two plus twice the number of enlargements. This leaves the two larger endpoints. `AfterIsolation.many_marks_nine_high_spokes_pure` also proves all (9,7) highs pure with at least four marks and all (9,6) highs pure with five, using the verified isolation and pointwise grade bound.

At independence ten, `RankTenJoint.weighted_mixed_probe_with_impure_subset` retains the actual selected impure highs in its endpoint. `mixed_raw_of_selected_extras` bounds raw degree using those same labels. The mixed checker and its consuming shape reduction have been recompiled. `shape481670_no_grade_ten_in_H` gives the vertex conclusion for every high under that exact shape isomorphism. The native whole-catalogue computation is complete. Full Lean catalogue coverage and certified evaluation remain open. Luna has independently checked the private upper bound of 22 at (8,6). Its matching lower bound and the subsequent swap are in progress. The second Luna context is checking propagation for 445363 and 477713. Terra is testing the five-mark saturated terminal independently.

Pinned cached build commands were `round4-lead/compile-queue.ps1 -Modules ...`, `round4-lead/recheck-mod.ps1` and `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py four-mark-order-ten`. The aggregate passed all 442 transitive reports, restricted to `propext`, `Classical.choice` and `Quot.sound`. Output is retained at `.local/order67-thirteen-high/generalisation04-lead/four-mark-order-ten-442-axioms.log`. The isolated source runs are still in progress. The original cutoff continues to require all three middle-rank implications.

## Round 4 starting point, 12 December 2026

This checkpoint compares the research with revision `5b657996285b5811cb51332d53d73f34ed164f16` on `research/order67-ten-high`. The objective is to find a safe fourteen-set, equivalently a transversal of size at most 53, in every (K_4)-free graph on 67 vertices with at most thirteen highs. The checked reduction still requires ruling out independence numbers 10, 11 and 12 when the graph has exactly thirteen highs and every safe set has size at most thirteen.

Write (b) for bare degree, (c) for the number of low bare neighbors, (A) for the ((9,7)) highs, and (P) for the ((10,8)) highs. In the no-(A), `c ≤ 7` case, (z) counts the selected ((8,7)) highs in a maximum independent set. The high width of a set counts its high vertices.

## Checked exclusions

| Independence number | Verified exclusion since the reference revision |
| --- | --- |
| 10 | The exactly-two-mark rooted probe with no selected seven-spoke high cannot reach its terminal in a single enlargement. In the selected-mate case, an actual `δ = 5` private two-high swap in the deficient-mate, root-missing row profile cannot insert the old root or insert a pair from the excluded full-column configurations. The deficient mate cannot be one of the two replacement highs, so the surviving successor inserts a seven-spoke mark. |
| 11 | All bare-degree-eleven highs are excluded, covering both the unique and multiple hub cases. The verified earlier eight-spoke exclusion has been recovered and included in the current consumer audit. |
| 12, `c ≤ 7` | The Round 4 crossing argument excludes coexistence of a grade-ten high and a ((9,7)) high, covering (|A|=7,8,9). If (A) is empty, it is impossible for all grades to be at most nine. If (A) is nonempty, all thirteen grades are nine. (|A|=6,8,10,11) and the one-lower-grade profile are excluded by the new reductions. At (|A|=7) and 9 the mixed exterior profiles are excluded, including the four-spoke star at (|A|=7). All surviving exterior highs have six spokes. |
| 12, no (A) | The actual graph is impossible if a chosen maximum set has `z ≤ 3`. At `z ≤ 4`, width twelve is impossible with grade ten. Width ten with a two-spoke grade-ten hub and width eleven with a three-spoke grade-ten hub are excluded. At widths ten and eleven, five selected crossings at an omitted grade-ten hub are impossible if that hub has an omitted bare neighbor. |
| 12, eight-spoke case | A high of type ((11,7)) is impossible. The nonempty (P) range is six or seven. Exactly nine hubs are excluded by the original three-path, common-exterior-neighbor and retained-low argument. Exactly eight hubs are excluded by the (C_4+4I), (P_5+3I), and (2P_3+2I) contradictions, with both exterior-pair cases checked in the final shape. At seven hubs, (P_2+5I) is excluded. |

## Strongest checked declarations

All graph declarations below concern simple graphs on `Fin 67`. The common graph hypotheses are (K_4)-freeness, thirteen highs, no safe fourteen-set and the specified independence number. A declaration taking `ManyHigh.Context` also has the low-degree cutoff and the high-spoke bound supplied by that record.

| Source and declaration | Additional hypotheses and consequence |
| --- | --- |
| [Order67ThirteenHighElevenBareDegreeTenRound4.lean](Order67ThirteenHighElevenBareDegreeTenRound4.lean), `thirteen_high_rank_eleven_bare_degree_le_ten_round4` | With independence eleven and the common graph hypotheses, every vertex has bare degree at most ten. |
| [Order67ThirteenHighTwelveNoEightCrossingFinish.lean](Order67ThirteenHighTwelveNoEightCrossingFinish.lean), `rank_twelve_no_eight_a_grade_ten_impossible` | With independence twelve, `c ≤ 7` on (H), and actual high vertices of grade ten and type ((9,7)), derives `False`. [Order67ThirteenHighTwelveCrossingOriginal.lean](Order67ThirteenHighTwelveCrossingOriginal.lean) supplies the original-graph ambient caller. |
| [Order67ThirteenHighTwelveSevenAExterior.lean](Order67ThirteenHighTwelveSevenAExterior.lean), `rank_twelve_no_eight_all_nine_exterior_six` | With independence twelve, `c ≤ 7`, and all thirteen high grades nine, obtains (|A|=7) or 9 and (c=6) on every exterior high. |
| [Order67ThirteenHighTwelveNoEightNoAGradeTenAmbient.lean](Order67ThirteenHighTwelveNoEightNoAGradeTenAmbient.lean), `rank_twelve_no_eight_noA_small_z_impossible` | With the original rank-twelve hypotheses, `c ≤ 7`, no ((9,7)) high and a maximum independent support having `z ≤ 3`, derives `False`. |
| [Order67ThirteenHighTwelveNoEightNoAGradeTenLargeZ.lean](Order67ThirteenHighTwelveNoEightNoAGradeTenLargeZ.lean), `rank_twelve_no_eight_noA_z_le_four_full_width_excludes_grade_ten` | With the no-eight, no-(A) hypotheses and a maximum independent support of width twelve having `z ≤ 4`, excludes grade ten. |
| [Order67ThirteenHighTwelveEightTenNineImpossible.lean](Order67ThirteenHighTwelveEightTenNineImpossible.lean), `rank_twelve_eight_ten_nine_impossible` | With thirteen highs and independence twelve, rules out (|P|=9). |
| [Order67ThirteenHighTwelveEightTenEightImpossible.lean](Order67ThirteenHighTwelveEightTenEightImpossible.lean), `rank_twelve_eight_ten_eight_impossible` and `thirteen_high_rank_twelve_eight_ten_range_six_or_seven` | With thirteen highs and independence twelve, derives a contradiction for (|P|=8). The original-graph caller leaves `|P| ∈ {0,6,7}`. |
| [Order67ThirteenHighTwelveSevenSpokeNoP2.lean](Order67ThirteenHighTwelveSevenSpokeNoP2.lean), `rank_twelve_seven_ten_component_classification_no_p2` | At (|P|=7), gives the actual labeling and seven surviving component shapes. An isolate terminal pairs each of the five isolates in the eliminated shape with exactly one other isolate, contradicting parity. |
| [Order67ThirteenHighTwelveEightTenSixProfiles.lean](Order67ThirteenHighTwelveEightTenSixProfiles.lean), `rank_twelve_six_ten_eight_component_classification` | At (|P|=6), gives an actual labeling of six isolates, (P_2+4I), or (P_3+3I). This uses the indexed graph width bound and a kernel-checked component enumeration. |
| [Order67ThirteenHighTenMAtMostTwoNoSelectedRootAmbientCallerRound4.lean](Order67ThirteenHighTenMAtMostTwoNoSelectedRootAmbientCallerRound4.lean), `thirteen_ten_mle2_no_selected_rooted_pinned_ambient_round4` | With independence ten, grade at most nine, `c ≤ 7`, exactly two seven-spoke highs, neither selected by the width-five root set, and the stated ((9,6)) root retention and grade-sum bounds, produces a genuine local two-step terminal. It has width five, four new high anchors of grade sum at least 34, and at least four low anchors outside the root set. The pinned mark misses the root ordinarily, and its mate has at least three nonbare ordinary neighbors outside both sets. |
| [Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorMustInsertMarkRound4.lean](Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorMustInsertMarkRound4.lean), `thirteen_ten_delta_five_deficient_mate_successor_must_insert_mark_round4` | In the actual `δ = 5` case with one selected mate contact, root missing the ((9,5)) high, mate ordinary degree at least eleven, and the indicated row-grade bounds, constructs a local width-six ten-set with four high and four low bare contacts to the ((9,5)) high. It inserts a pure grade-eight seven-spoke mark and excludes the old root, the ((9,5)) high, and the deficient mate. |
| [Order67ThirteenHighTenSelectedMateFiveSpokeMarkSwapSaturationRound4.lean](Order67ThirteenHighTenSelectedMateFiveSpokeMarkSwapSaturationRound4.lean), `thirteen_ten_nine_five_mark_swap_grade_saturation_round4` | For the actual ((9,5)) low-drop private swap with one grade-eight insertion and retained high-row sum at most 32, obtains raw grade 69, effective count 63, four retained lows of grade five, inserted grades eight and nine, and at most two bare contacts at every off-center column. |

The Round 4 crossing argument succeeded at the original-graph level. Lean constructs the genuine independent supports and proves the crossing bounds, including retention, purity and available crossing columns. The independent Z3 replay returned SAT for the six controls and UNSAT for the six strengthened finite problems. The Lean crossing theorem uses its graph proof and has no Z3 dependency.

## Active proof frontier

- **Independence 10.** Terra is handling the two-mark actual root/mate branches and the other mark counts and grade profiles. The no-selected-mark two-step successor survives the checked constraints. In the selected-mate `δ = 5` row above, the remaining width-six successor selects a mark and has an exact off-center budget. The next step is to use that budget together with the three original selected ((9,6)) columns. At `δ = 6` the four-spoke root-missing saturated four-cycle is checked, with the global low crossing obstruction still open. Exact-bare local diagnostic models satisfy the local constraints and have independent sets of sizes 23 and 24. Global separator runs stopped at bounded work limits with UNKNOWN.
- **Independence 11.** Every surviving high has `b ≤ 10` and `c ≤ 7`. The all-old ((9,6)) outcome has exactly six holders, a checked matched cut, three mixed private-gain slots and reciprocity between the actual supporting rows. The local incidence model realizes these features without satisfying the global assumptions. Rank eleven with all grades nine and exactly eleven (A) has genuine local ten and maximum eleven alternatives with widths six and seven. Excluding those alternatives and the remaining grade-ten and grade-nine profiles still requires an additional graph argument. Luna's rank-eleven context is preserved while the seven-hub rank-twelve cases are pursued.
- **Independence 12, no eight spokes.** Luna is resolving width ten and eleven at `z = 4` in the no-(A) branch. Width at most nine with four exceptions, and `z ≥ 5`, require further work. In the all-grade-nine cases with seven or nine (A), finite replays found three and eighteen surviving high-side shapes, respectively, and each incidence diagnostic was UNSAT. Lean verifies the actual A and six-spoke probes and the conditional (35+18+4) low-row contradiction for seven (A). The exhaustive high-shape bridge and the remaining incidence certificates are open.
- **Independence 12, eight spokes.** The lead is pursuing the three six-hub shapes. Luna is handling the seven-hub shapes, starting with (P_3+4I) after the single-edge exclusion. The generic two-pair-cycle crossover contradiction is checked and available for both investigations. When `P = ∅`, the graph can still have eight-spoke highs of smaller grade. The checked low-independence, purity and clique constraints leave this branch open.

## Verification

The audited Lean toolchain is 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Checked declarations print only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. The full cached consumer is `Mod.lean`. Its cutoff endpoints remain conditional on all three middle-rank exclusions.

An isolated project-source rebuild is in progress. Its import discovery now finds the tracked replay source roots, the restored residual-sixteen and eighteen-vertex RUP sources, and the verified far-26 archive source groups. Two private declarations duplicating available Ramsey lemmas were removed from `Order67ElevenAnchorLinkCaps.lean`. That module and the complete eleven-anchor floor have rebuilt from source. The current run has reached the nine-high cutoff dependencies. The live local checkpoint records tool sessions and log paths.

## Progress after the first Round 4 publication

- At independence twelve, `rank_twelve_eight_ten_six_impossible` excludes all three six-hub shapes. The original-graph caller `thirteen_high_rank_twelve_eight_ten_range_zero_or_seven` leaves zero or seven hubs. At seven hubs the five-vertex path, the two three-vertex paths, two edges, the four-vertex path, the four-cycle, and the three-vertex path with four isolates have also been excluded with their accompanying isolates. Together with the earlier single-edge exclusion, only a three-vertex path, an edge and two isolates survive. `rank_twelve_seven_ten_p3_p2_only` gives the actual labeled frame for this shape.
- With no `(10,8)` hub, `rank_twelve_no_p_degree_twelve_spokes_le_four` restricts every grade-twelve high to at most four low spokes. `rank_twelve_no_p_eleven_eight_spokes_impossible` excludes eleven or more eight-spoke highs. `rank_twelve_no_p_large_no_mixed_eight_spokes_impossible` excludes eight or more when there is no ordinary edge between the eight-spoke highs and the other highs. At exactly ten eight-spoke highs each such edge is bare, all ten eight-spoke vertices are pure of grade nine and have one bare high neighbor, and each mixed terminal has raw sum 88 with no excess outside its named high.
- The width-ten, four-spoke, no-eight, no-A profile at independence twelve now excludes both local successor orders nine and ten, whether the original hub persists or is dropped. Each proof applies the original crossing profile and bounds the raw bare-degree sum below the effective floor plus the forced excess.
- At independence ten, the original deficient-mate `delta=5` profile yields a maximum independent successor with seven highs and raw grade sum 73. The named column receives seven bare contacts, three old columns receive three each, and the remaining excess is at most two. If it selects the second mark, the successor forces a nonbare ordinary edge between a retained row low and an original low. The common neighbor lies outside both sets and misses the named highs. If it belongs to the high set, it is the omitted mark or the original mate. The full original-data result is `thirteen_ten_delta_five_original_w_selected_common_class_round4`.

The cached consumer compiled with these declarations and printed only `propext`, `Classical.choice` and `Quot.sound`. The isolated project-source rebuild has reached the eleven-high rank-eleven constraints. The unconditional cutoff still requires settling the active branches at independence ten, eleven and twelve.

## Further rank-twelve exclusions

- `thirteen_high_rank_twelve_eight_ten_empty` rules out every `(10,8)` high on the original graph. The last seven-hub case, a three-vertex path with an edge and two isolates, fails because the two isolate terminals give opposite exterior edge mates. The path-end terminal avoids both isolate pairs and leaves an edge endpoint short of its two required bare high contacts.
- `thirteen_high_rank_twelve_eight_spoke_count_le_eight` gives the original-graph bound of eight eight-spoke highs. At exactly nine, the mixed triangle exclusions and the exact pair and leaf selection rules leave five configurations. All five have checked contradictions. At exactly ten, the matched-endpoint terminal forces distinct discarded lows for each of four selected leaves when it discards only three.
- At exactly eight eight-spoke highs, `rank_twelve_no_p_eight_mark_grade_le_ten` gives grade at most ten, and `rank_twelve_no_p_eight_has_bare_mixed_edge` gives a genuine bare edge to an exterior high. Each mixed terminal delivers at least six bare crossings into omitted exterior highs.
- `rank_twelve_no_eight_noA_z_four_width_ten_four_spoke_V_successor_impossible` closes the width-ten, four-spoke branch with no `(9,7)` high and at most four selected `(8,7)` highs. It constructs the actual leaf and its enlargement chain, then excludes every local order from nine through twelve. The new width-eleven four-spoke theorem gives six selected bare neighbors, two selected deficit vertices, four selected `(8,7)` vertices, and no bare edge to the other omitted high.

At independence twelve the unresolved eight-spoke cases have counts one through eight. The no-eight, no-A branch still needs the remaining width-eleven and lower-width four-exception profiles, and the cases with at least five exceptions. The all-grade-nine branch still needs the seven-A and nine-A high-shape arguments and their low incidences. The independence-ten and independence-eleven endpoints remain conditional.

The cached `Mod.lean` build for these results passed. All 104 transitive axiom reports list `propext`, `Classical.choice` and `Quot.sound` only. The isolated project-source rebuild is still in progress in the twelve-high dependencies.

## Eight-spoke isolate and pair exclusions

- With independence twelve, thirteen highs, no `(10,8)` high and exactly eight eight-spoke highs, `rank_twelve_no_p_eight_at_most_one_isolate_round4` gives at most one eight-spoke high without a bare neighbor in the high set. If there is one such isolate, `no_p_eight_one_isolate_one_pair_impossible_round4` rules out exactly one bare pair of eight-spoke highs. The mixed terminals at the five single-leaf centers force four other leaves to meet just three discarded lows, each of which can meet at most one of those leaves.
- Under the same common hypotheses, `rank_twelve_no_p_eight_two_pairs_impossible` excludes two bare pairs when there are no isolates. Every mixed terminal must choose five marked highs and use the unique inactive center as its second exterior anchor. This makes the inactive center nonadjacent to every other center, contradicting its bare high degree of two.
- In the no-eight, no-A profile at width eleven and a four-spoke grade-ten hub, the selected crossing count is five or six for any `z`. Each selected `(8,7)` high has a unique bare high neighbor. The other omitted high receives the crossings from those `(8,7)` highs that have the other omitted high as their neighbor. In particular the bound `z ≤ 6 + bareContacts G Z q` follows from `rank_twelve_no_eight_noA_width_eleven_four_spoke_V_crossing_transfer`, where `Z` is the selected `(8,7)` set and `q` is the other omitted high. This leaves the branch open.
- At independence eleven, `rank_eleven_all_old_t_terminal_support_shape` gives an actual ordinary-local independent ten-set for each of the three old high spokes in the matched all-old profile. Its five selected highs include the original center, both retained neighbors from the matched cut and at least one holder. It excludes all three old high spokes. The new support still needs to be used to exclude the parent profile.

The audited cached `Mod.lean` build passed with 110 transitive axiom reports, all using only `propext`, `Classical.choice` and `Quot.sound`. The source-only run has entered the twelve-high support-screen replays. The remaining eight-spoke count-eight work includes the two one-isolate profiles with no bare pair and the no-isolate profiles with zero or one bare pair.

## Completion of the count-eight isolate branch

- `rank_twelve_no_p_eight_no_isolates_round4` proves that every eight-spoke high has a bare high neighbor when there are exactly eight eight-spoke highs, independence twelve, thirteen highs, and no `(10,8)` high. Its last two branches are the one-isolate, zero-pair profiles. With an inactive center, the three double centers force a single center to have more bare high neighbors than its grade allows. With all centers active, two double centers each need two bare contacts to the three single centers, each of which can supply only one.
- `rank_twelve_no_p_eight_pair_count_of_no_isolate` restricts the surviving eight-spoke pair-member count to zero or two. The no-isolate proof still needs those two possibilities.
- `rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_other_omitted_grade_le_eight` gives bare degree at most eight on the other omitted high in the no-A width-eleven exact four-spoke case with `z ≤ 4`. Only the two selected deficient vertices can send it bare high contacts. The grade-ten hub and all four selected `(8,7)` highs miss it in the bare graph.
- `rank_eleven_all_old_any_two_cut_vertices_have_grade_nine` places a grade-nine vertex in each pair of the three matched cut vertices. Each pair shares an old high spoke and the result applies the genuine local-ten support at that spoke. Rank ten work continues on the omitted mark and old low contacts in the selected-mate chain.

The cached `Mod.lean` build passed with 114 transitive axiom reports, all using only `propext`, `Classical.choice` and `Quot.sound`. The isolated source rebuild has completed support-screen replay A and continues with replay B in the twelve-high dependencies.

## Completion of the count-eight pair branch

- `rank_twelve_no_p_eight_no_pairs` rules out every bare pair among the eight eight-spoke highs. The final one-pair profile had two doubles, two singles and one inactive center. Four actual mixed probes constrain which of eight required highs each discarded low can meet. The kernel-checked finite mask bound shows that three discarded lows cannot cover the eight highs.
- `rank_twelve_no_p_eight_four_stars_impossible` rules out the four-double-star profile at zero pairs. The only remaining count-eight leaf sizes are `2,2,2,1,1`. A subsequent local check rules out that profile when the two single centers lack a bare edge. The bare-edge case is in progress.
- With independence twelve, no eight-spoke high, no `(9,7)` high and the exact width-eleven four-spoke support with `z ≤ 4`, `rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_nine_impossible` excludes an ordinary-local nine-set retaining six low bare neighbors of a selected `(8,7)` vertex. The raw sum is too small whether the original grade-ten hub is retained or omitted.
- With independence eleven and the all-old pure `(9,6)` row, `rank_eleven_all_old_grade_nine_cut_vertex_contacts_holder` requires a bare contact from each grade-nine matched cut vertex to one of the six private holders.
- With independence ten, `thirteen_ten_deficient_mate_mark_one_low_swap_profile_round4` constructs an actual width-six maximum independent successor from the deficient-mate row when the omitted pure `(8,7)` mark has exactly one old-low contact. The successor has raw grade sum 72 and exactly seven root contacts. If the mark's unique bare high neighbor is different from the old mate, it becomes a three-contact omitted high and the remaining excess outside it and the root is at most three.

The cached `Mod.lean` build passed with 119 transitive axiom reports, all using only `propext`, `Classical.choice` and `Quot.sound`. The source-only rebuild has entered support-screen replay E.

## Exclusion of every count-eight profile

- `thirteen_high_rank_twelve_eight_spoke_count_le_seven` now gives the original-graph bound of seven eight-spoke highs at independence twelve. The finished bare-single-edge profile forces the single terminals to choose five marked highs. All thirteen highs are then pure of grade nine. The discarded lows at a double leaf force the same single terminal to choose an incompatible double companion. The graph argument and its kernel-checked low masks use only the three standard axioms.
- In the exact no-A width-eleven four-spoke branch with `z ≤ 4`, `rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_ten_impossible` excludes the local ten-vertex successor retaining the grade-ten hub and five low bare neighbors of the selected `(8,7)` vertex. The upper raw count is 64 against the lower count of 67. The higher successors and the `z ≥ 5` branches remain under investigation.
- At independence eleven, `rank_eleven_all_old_at_least_two_grade_nine_cut_vertices` gives two grade-nine vertices in the matched cut. For each such vertex, `rank_eleven_all_old_grade_nine_cut_holder_spoke_identity` makes its bare holder contact count plus its spoke count equal seven.
- At independence ten, the one-old-low width-six successor either repairs the old mate to exactly two or three contacts, or gives the other mate a full column while the old mate retains at most two total contacts. With two old-low contacts the checked width-six nine-row has raw grade 67 and exactly six root contacts. Its original ten-set is a certified reversing enlargement, so that enlargement leaves the original obstruction in place.

The cached `Mod.lean` build passed with 127 transitive axiom reports using only `propext`, `Classical.choice` and `Quot.sound`. The source-only run has passed the twelve-high support screens and is building the twelve-high rank-twelve dependencies. The final cutoff still depends on the remaining cases at independence ten, eleven and twelve.

## Seven-mark topology and six-mark cone

- With thirteen highs, ordinary independence twelve, no (10,8) high
  and exactly seven eight-spoke highs, Lean bounds every bare grade by
  ten and excludes (10,7) and inactive (10,6) highs. It constructs a
  genuine order-twelve, width-seven probe for a bare mixed edge and shows
  that some such edge exists. Every internal bare pair of eight-spoke
  highs is impossible. The probe retains five low spokes and selects
  five or six marked highs. The unresolved count-seven profiles have
  at most one marked high without a bare high neighbor. If all
  marked highs have a bare high neighbor, the leaf profile with one
  double center and five single centers is impossible.
- At exactly six eight-spoke highs under the same original hypotheses,
  the (11,6) high is impossible. Starting from the eight low spokes
  and a high that misses them, an actual enlargement chain stops either
  at order eleven and width five or at order twelve and width seven.
  A bare mixed edge forces the order-twelve terminal with five retained
  low spokes. The grade-twelve exclusion uses that same terminal.
- In the all-grade-nine branch with low spoke cap seven, a six-high
  independent support with selected spoke deficit two and at most two
  bare contacts per omitted high gives exactly two such contacts at
  each omitted high. The omitted high-only degree at each vertex equals
  its deficiency relative to seven low spokes. The seven-A and nine-A
  incidence exclusions still require high-shape coverage.
- With ordinary independence eleven in the matched all-old (9,6)
  profile, some grade-nine cut vertex has at least five spokes. If its
  spoke count is six, it admits an actual ordinary-local ten-set with its
  unique holder, both old high contacts and exactly five of its six
  original low contacts. All three cut vertices ordinarily miss the six
  original low spokes of the parent center. The composition of those
  supports remains open.
- At ordinary independence ten, the actual two-old-low deficient-mate
  branch with selected mark and raw sum 73 now forces an additional
  entrant meeting an old low and missing the root and the mark. A bare
  crossing requires a grade-five low entrant bare to the original row
  vertex and leaves at most one additional excess unit. A nonbare crossing
  requires a common ordinary neighbor outside both anchor sets that misses
  the root and the mark. Both alternatives still need an exclusion.
- In the no-A width-eleven four-spoke branch at ordinary independence
  twelve and at most four selected (8,7) highs, both local-ten and both
  local-eleven successors are impossible. At order twelve, retaining
  the original hub is impossible. Dropping it and retaining at least
  five low contacts would require nine grade-eight high anchors, but
  there are at most seven available. The remaining case keeps exactly
  four low contacts in the dropped-hub terminal.

The cached `Mod.lean` build passed with 148 transitive axiom reports,
all limited to `propext`, `Classical.choice` and `Quot.sound`.
The isolated project-source rebuild has reached the thirteen-high
rank-nine dependencies. The unconditional cutoff remains open.

## Exclusion of every count-seven profile

- thirteen_high_rank_twelve_eight_spoke_count_le_six gives the original
  graph bound of six eight-spoke highs at independence twelve. For
  exactly seven marks, the selected mixed probes exclude every
  internal bare pair. With no exceptional vertex, the two-double
  profile forces incompatible singleton omissions. With one exceptional
  vertex, the one-, two-, and three-double profiles are impossible by
  the selected center and exterior crossing constraints. The final
  all-single-center branch uses genuine terminals and the kernel-checked
  six-center graph obstruction.
- rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_successor_impossible
  excludes the exact no-A width-eleven, four-spoke branch with at most
  four selected (8,7) highs. The original profile yields an actual
  enlarged ordinary-local V-leaf set at order nine through twelve.
  Dropping the old hub uses one removal in the chain, so at order
  twelve at least four of the original low spokes remain. The sharp
  raw bound excludes this final case.
- At exactly six eight-spoke highs, every high has bare degree at most
  ten. A (10,7) high with one marked bare leaf has a unique bare
  (10,7) neighbor with one marked leaf. The actual saturated terminal
  also contains a (10,6) high with zero bare contacts to the six
  marked highs. The count-six branch remains under investigation.
- At independence eleven in the all-old (9,6) profile, the genuine
  ten-vertex probe at a six-spoke matched cut vertex must dominate
  at least three of the original center's low spokes through selected
  low anchors. Those three cannot be private anchors of any selected
  holder. The matched-cut profile remains open.

The cached `Mod.lean` build passed with 156 transitive axiom reports,
all limited to `propext`, `Classical.choice` and `Quot.sound`.
The isolated project-source rebuild passed the six-center kernel
obstruction and is building its independence-thirteen consumers.

## Six-mark degree and terminal exclusions

- `rank_twelve_no_p_six_excludes_ten_seven_round4` excludes a bare
  degree-ten, seven-spoke high at independence twelve with thirteen
  highs, exactly six eight-spoke highs, and no two-high-spoke hub.
  The genuine terminal constraints force two inactive, bare-adjacent
  degree-ten, six-spoke highs. Their disjoint sets of three additional
  bare neighbors would need six vertices among the five other unmarked
  highs. Every missed-high enlargement in this regime now reaches a
  maximum independent set of width seven with five retained low spokes.
- In the same six-mark regime, an actual bare mixed terminal with four
  selected marks has deficit zero and raw bare sum 88, and all six marks
  have one high bare neighbor. The absence of a bare mixed edge forces
  every mark to be ordinarily isolated among the highs and excludes
  every bare degree-ten high. The remaining count-six profiles still
  require an exclusion.
- At ordinary independence twelve with no eight-spoke or (9,7) high,
  the width-eleven four-spoke probe gives an exact split of the high bare
  neighbors of the selected (8,7) highs between the two omitted highs.
  With at most five such selected highs, the two omitted highs cannot
  both have bare degree ten and be bare adjacent.
- At ordinary independence eleven in the matched all-old (9,6) cut,
  distinct cut vertices have no bare edge. A six-spoke, grade-nine cut
  probe needs two distinct low dominators. A five-spoke, grade-nine cut
  vertex has two bare contacts in each high side and two one-anchor
  private holders. The low contacts between these probes remain open.

The cached `Mod.lean` build passed with 169 transitive axiom reports,
all limited to `propext`, `Classical.choice` and `Quot.sound`. The
isolated project-source rebuild continues through the independence-thirteen
dependencies. The seven-A graph reduction has been checked conditional
on its finite certificates, which are still being checked. The
unconditional cutoff remains open.

## Bare mixed edges and exceptional marks at count six

- `rank_twelve_no_p_six_has_bare_mixed_edge` proves that a counterexample
  with thirteen highs, ordinary independence twelve, exactly six
  eight-spoke highs and no two-high-spoke hub has a bare edge from a
  marked to an unmarked high. Its proof excludes the ordinarily isolated
  grade-nine branch by counting one-anchor private holders at a genuine
  eight-spoke row and crossing through a saturated swap.
- `rank_twelve_no_p_six_two_isolates_mixed_impossible_round4` excludes
  exactly two exceptional marks, meaning marks with zero high bare
  neighbors, in that same setup with a bare mixed edge. The actual
  width-seven terminals force two unmarked anchors in the first terminal
  to be selected with a different active high in the second. The second
  terminal has only two unmarked slots. The one- and zero-exception
  profiles remain in progress.
- At independence twelve, the no-eight and no-(9,7) width-eleven probe
  with at most five selected (8,7) highs forces every degree-ten high to
  have at most four low spokes. If there are exactly five selected (8,7)
  highs and a four-spoke hub, the other omitted high has bare degree at
  most nine.
- At independence eleven in the matched all-old (9,6) cut, a grade-nine
  five-spoke cut row either is ordinary-local with effective sum from 52
  through 54 or grows to an actual local ten-set. The successor retains
  at least four low spokes and at least three of its four high contacts.

The cached aggregate passed 177 transitive axiom reports, limited to
`propext`, `Classical.choice` and `Quot.sound`. The isolated
project-source rebuild has reached the independence-thirteen mixed
count-seven profiles. The unconditional cutoff remains open.

## Generalisation 01

- `rank_twelve_no_eight_weighted_grade_ten_no_nine_seven` closes both
  the seven-A and nine-A all-grade-nine branches in the original graph.
  Its hypotheses are `K4`-freeness, thirteen highs, no safe set of
  cardinality fourteen, ordinary independence twelve and high spokes at
  most seven. It uses actual incidence probes and the actual maximum
  twelve-set. The existing checked exterior theorem supplies the two
  high types, and the weighted proof replaces the outstanding residual
  high-graph shape checks. With `a` seven-spoke highs and total
  selected deficit `D`, the maximum-set crossing and shared low pool
  give `72a + 5D ≤ 534`. At `a = 7` a genuine zero-deficit probe
  then forces `D ≥ 10`. At `a = 9` the bound fails directly.
- `rank_twelve_no_eight_original_maximum_four_eight_seven` consumes
  that caller and the checked small-`z` exclusion. Every independent
  twelve-set in the no-eight-spoke branch contains at least four
  selected `(8,7)` highs. At width eleven with exactly five selected
  `(8,7)` highs, an omitted degree-ten high has two through four spokes
  and the other omitted high has bare degree at most nine.
- `rank_eleven_all_old_nine_six_matched_cut_impossible` closes the
  all-old matched profile with all three old high neighbors pure and
  `(9,6)`. Under high grade at most nine and high spokes at most six,
  `rank_eleven_original_nine_six_has_exceptional_high_neighbour` gives
  each `(9,6)` high a bare high neighbor of grade at most eight or with
  at most four spokes. The proof uses a genuine private pair swap,
  distinct omitted vertices with eight and three bare contacts, and
  effective floor 63. The caps remain hypotheses of the consumer.
- `rank_twelve_no_p_six_mixed_no_isolates_round4` combines the one- and
  two-exception contradictions. A counterexample in the six-mark
  regime must have a bare mixed edge, and every marked high has one
  high bare neighbor. The remaining zero-exception leaf profiles are
  being checked separately.

The independent bundle replay passed with `python -B lab/replay.py
--check`. The prefixed weighted modules, the two original-graph
consumers and the cached aggregate were checked with Lean 4.33.1 at
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The cached aggregate has
200 transitive axiom reports, all within `propext`, `Classical.choice`
and `Quot.sound`. The isolated project-source rebuild is ongoing.
The independent pinned normalization certificate also passed, and its
remaining numeric screens are outside the weighted proof. The
unconditional cutoff remains open.

## Generalisation 02 and the five-mark bound

`thirteen_high_rank_twelve_eight_spoke_count_le_five` proves the count
bound for a `K4`-free graph on `Fin 67` with exactly thirteen high
vertices, no safe fourteen-set and ordinary independence twelve. The
marks are precisely the highs with eight low bare neighbors. This
original-graph theorem applies `SixReduction.at_most_five_of_zero_one`
to the checked exclusions `rank_twelve_no_p_six_exclude_zero` and
`rank_twelve_no_p_six_exclude_one`. The earlier count-six argument
supplies the bare mixed edge and excludes two exceptional marks.

With no exceptional marks, the marks are bare-independent and each
has one unmarked bare neighbor. The checked leaf classification has
four possibilities. Each is excluded by its original-graph theorem.

- `rank_twelve_no_p_six_zero_no_six_single_leaf_centers`
- `rank_twelve_no_p_six_zero_one_double_centers_impossible`
- `rank_twelve_no_p_six_zero_two_double_centers_impossible`
- `rank_twelve_no_p_six_zero_three_double_centers_impossible`

Independently, the supplied discarded-spoke argument checks for two
distinct double centers under the high grade-nine cap. Its two actual
double terminals give seven pure selected highs in the second, bare
contacts only to the original two leaves from the five retained lows,
and zero excess at the three discarded lows. The checked profile
arguments establish the grade caps required in the two-double and
three-double cases. The one-double profile uses its separate proof.

At exactly five marks, `rank_twelve_no_p_five_excludes_grade_twelve`
excludes a high of bare degree twelve. The next two checked
declarations, `rank_twelve_no_p_five_eleven_six_terminal` and
`rank_twelve_no_p_five_excludes_eleven_six`, force a saturated actual
maximum twelve-set at any `(11,6)` high and then exclude that type by
counting distinct marked leaves across the three required hubs. These
statements use the ordinary independence-twelve, thirteen-high setup,
the absence of a two-high-spoke hub, and exactly five marks.

`rank_twelve_no_p_five_global_grade_cap` proves a global bare-degree
cap of ten under those hypotheses. The charged raw bound eliminates
each possible terminal at a marked bare leaf of a degree-eleven high.
With no such leaf, the actual bare eleven-set and its possible
twelve-set successor both fail the marked effective budget.

`thirteen_high_rank_twelve_grade_ten_or_isolated_marked_rows` consumes
the five-mark bound. Under the same original-graph hypotheses, there
is a high of bare degree at least ten, or every mark is ordinarily
isolated among the highs and its eight low bare neighbors meet every
high. With the global grade-nine cap, the proof uses two actual
width-seven, order-twelve terminals. Mutual selection of their roots
would force each probe's deficit to be strictly greater than the
other's. The width-free terminal incidence identity and the
discarded-low capacity bound handle arbitrary selected and discarded
low sets.

The rank-twelve no-eight-spoke branch still has the no-A width-eleven
two-, three- and four-spoke cases at five selected `(8,7)` highs, as
well as larger selected counts and narrower widths. With one through
five eight-spoke marks, the higher grades and the isolated families
remain. Rank eleven still has the eleven-A width-seven crossing and
other grade-nine and grade-ten profiles. Rank ten still has the
width-five no-selected-mark two-step case and width-seven successor
profiles. The independent weighted proof has superseded the numerical
seven-A screens, which are preserved as a separate certificate route.

`rank_twelve_no_eight_noA_width_eleven_z_five_two_spoke_low_fiber`
sharpens the two-spoke case. The omitted degree-ten high contacts all
five selected `(8,7)` highs and has seven selected high bare neighbors.
Its omitted counterpart has exactly one high bare neighbor, namely that
degree-ten high. The low-fiber successor still requires an exclusion.

The bundle's 18 inputs match their SHA256 manifest, and
`python -B lab/replay.py --check` passes its identity, high projection,
two-anchor, double and transfer checks. The rank-eleven matched-cut
bridge has also passed a project-source rebuild. The cached `Mod.lean`
aggregate passed 235 transitive axiom reports, all within `propext`,
`Classical.choice` and `Quot.sound`. The remaining isolated source
targets and the full cutoff build are in progress. Ordinary independence
ten, eleven and twelve retain open cases.

## Generalisation 03 graph reductions

- `LocalEndpoint.Endpoint` records the actual ordinary local independent
  endpoint and its adjacency-preserving enlargement chain. The checked
  bounds retain the low row, total contacts and high width. The exact
  incidence identity separately accounts for omitted-low excess and
  each omitted high's contact shortage. Tightness identifies two bare
  high contacts at each other omitted high and at most one high bare
  neighbor at each selected low.
- `ordinary_enlargement_full_high_gain_new_has_lost_low` proves from the
  actual history that a newly selected high has an ordinary edge to an
  original discarded low. `AfterIsolation.common_mark_capacity` bounds
  shared marked highs through those lows using marked low purity.
- `AfterIsolation.ten_six_endpoint` forces all marks and all old high
  neighbors into the actual endpoint of a `(10,6)` high, with zero low
  excess. `AfterIsolation.ten_six_remaining_counts` leaves only the
  two- or three-mark, width-eight twelve-set branch when there are at
  least two marks. `AfterIsolation.three_marks_no_ten_six` and
  `AfterIsolation.four_or_more_marks_no_ten_six` exclude their respective
  profiles under bare isolation and the pointwise grade and equality
  bounds from Generalisation 03. The three-mark argument derives its
  own grade-ten cap and at most two grade-ten highs before applying
  `AfterIsolation.nine_seven_endpoint` to an actual old spoke.
- `AfterIsolation.one_mark_ten_six_support` gives an ordinarily
  independent five-vertex support on the unmarked highs, with three
  grade-ten and two grade-nine anchors. Every other omitted unmarked
  high has exactly two bare contacts into the support. The complementary
  support contradiction and the two-mark private-low count remain open.
- `AfterIsolation.original_graph_future_probe_bound_of_goal` is the
  original-graph consumer at an explicit one through five marks. Its
  `AfterIsolation.Goal` premise remains open.
- At rank ten, the rooted two-step branch forces second ordinary
  anchors in each of its two maximum rows. When the omitted mark has no
  ordinary neighbor in the old low row, every nonbare neighbor of its
  mate needs another ordinary anchor in that row. The checked original
  caller is `thirteen_ten_mle2_no_selected_private_nonbare_caller_round4`.
- At rank eleven, the separate eleven-A worker has checked the cap lift
  to exactly six spokes at both exception highs and a genuine local
  width-seven eleven-set with contacts at least six and three to those
  exceptions. Its low crossing is still being investigated.

All 14 inputs matched the Generalisation 03 manifest and
`python -B lab/replay.py --check` passed. The cached aggregate checked
262 transitive axiom reports, limited to `propext`, `Classical.choice`
and `Quot.sound`. The project-source rebuilds and the unconditional
cutoff remain open.

## One-mark crossing and Generalisation 04 replay

The actual `AfterIsolation.one_mark_no_ten_six` theorem now closes the
one-mark complementary-supported branch under bare isolation and the
Section 2 and Section 4 grade bounds. `AfterIsolation.several_marks_conclusion`
supplies the grade tradeoff at three or more marks once the pointwise
bound, bare isolation and row domination are available. Its weighted
near-marked consequence forces three marks for any actual enlargement
from a narrow near-marked independent set. For a different count, every
independent low eight retaining seven marked spokes dominates all
highs. `Endpoint.low_capacity_with_private_sets` gives the exact low
pool budget used in the separate two-mark route.

`rank_eleven_eleven_a_exception_spokes_eq_six` and
`rank_eleven_eleven_a_width_seven_crossing` are integrated. Given eleven
grade-nine seven-spoke highs and two grade-nine exceptions whose spoke
counts are at most six, both exceptions have exactly six spokes and
have no bare edge to each other. There is an actual ordinary-local
eleven-set with seven highs and bare contact counts at least six and
three at those exceptions. The contradiction from that set is open.

Generalisation 04 proposes a separate rank-ten exclusion. All 37
manifest entries passed. The low-degree arithmetic replay and the
three named grade-ten diagnostics passed. The independent GNU MinGW
terminal replay reproduced 992 supplied joint candidates, 930 mixed
survivors and zero final survivors. A fresh native catalogue regeneration
matched both reference hashes at orders ten and thirteen. The
relabelling coverage, sound cap-lowering rules and graph-level
consumers remain proof obligations.

This cached aggregate passed 272 transitive axiom reports, limited to
`propext`, `Classical.choice` and `Quot.sound`. The full project-source
rebuild and unconditional cutoff remain open.

## Joint rank-ten graph bounds and the rank-twelve assembly

`RankTenJoint.raw_joint_root`, `ordinary_joint_root` and
`low_cost_bound_root` verify the three simultaneous charges on an
actual ordinary-local independent set. They distinguish the root's
retained bare contacts, retained ordinary contacts, and ordinary
contacts to selected lows. The high-excess charge pays the baseline
root contribution once. `rooted_weighted_scores` then combines the
terms using a common grade at each selected high. It takes pointwise
upper scores and the three root contact lower bounds. The ordinary
degree and low-contact caps are proved from the ambient graph.

`RankTenJoint.actual_mixed_probe` starts with a real bare row and an
independent set of actual nonbare neighbours, with at least seven
starting vertices in total. At independence ten it builds a genuine
ordinary enlargement chain ending at order nine or ten. It identifies
the retained high extras and proves their impurity, ordinary degree
at least their bare grade plus two, and the high-width and retained
contact bounds. `excluded_grade_of_no_bare_window` transfers a sound
rejection of every actual bare-row window to exclusion of that grade.
It takes that rejection as a premise. `exists_admissible_extension`
checks the minimum-degree deletion rule for an actual triangle-free
graph. The existing `triangle_free_atlas_coverage_step_of_minimum_degree`
provides the outer cover induction once the per-insertion
isomorphism checks are proved. The thirteen-vertex cover, iteration
of the finite cap checks and complete rejection remain open.

`RankTenJoint.nine_six_private_pair_geometry` checks that a nonadjacent
pair of genuine ordinary private vertices at a bare `(9,6)` row must
consist of two high vertices and replace a low anchor. The three
retained highs and the pair have total grade at least 44, under the
grade-nine upper bound at independence ten. The fibre caps and final
private-count test are a separate graph proof in progress.

At independence twelve, `gen03_marks_ordinary_isolated_and_rows_dominate`
checks ordinary isolation and row domination from the explicit
pointwise cap, with no `(10,8)` high. Under the same cap, four or five
marks force every high to have grade at most ten.
`AfterIsolation.goal_of_pointwise_and_two_marks` builds the actual
consumer from the pointwise cap and a two-mark boundary exclusion.
It applies the checked one-mark and three-or-more-mark arguments.
Both input declarations are still under construction. Luna has
checked the adjacent inactive `(10,7)` pair contradiction for two
genuine order-twelve, width-seven endpoints. Terra has checked
that the four retained old highs in the two-mark branch each
have at least three private lows. The remaining outside probe
contribution is being derived from the real graph.

The cached aggregate `Mod.lean` passed 289 transitive axiom reports,
with only `propext`, `Classical.choice` and `Quot.sound`. This run
uses the pinned toolchain and the local project caches. The full
isolated source rebuild and the unconditional cutoff remain open.

## Five-mark terminal crossing and grade-ten caps

`SevenSpokes.no_adjacent_inactive_ten_seven_roots` constructs the
genuine local order-twelve, width-seven endpoint of each adjacent
inactive `(10,7)` root and proves those roots incompatible by a
common-mark count. It takes thirteen highs, independence twelve,
the ambient context and emptiness of the `(10,8)` population.
`SevenSpokes.ten_seven_no_full_five_mark_endpoint` rules out a
`(10,7)` endpoint selecting all five marks. It uses an actual bare
edge to a marked high and the exclusion of `(11,6)`. The proof
constructs the marked companion endpoint, retains the original root
there, and bounds the common marks on the two discarded spokes.
The global upper-grade argument is still being connected to these
local contradictions.

At independence ten, `RankTenJoint.initial_high_caps` gives the
high-grade ceiling used at the beginning of the search. An actual
grade-ten bare row is a maximum independent ten-set. Its effective
floor and eight units of root excess force at least five high
neighbours. `RankTenJoint.degree_refinement` updates the ordinary
degree and low-contact ceilings by checked triangle-free Ramsey
bounds on the nonbare link and its low part. Those independent-set
upper bounds need proof at each accepted lowering.

`RankTenJoint.mixed_probe_root_inputs` derives all three rooted
inequalities for a genuine mixed start, using a bound on the
retained high extras. `RankTenJoint.maximum_ten_probe` constructs
the mandatory weighted order-ten support. `RankTenJoint.nine_six_requires_old_eight_with_degree_eleven`
checks the pure-nine private-count restriction on the actual bare
row. With thirteen highs, independence ten, all high grades at
most nine and every grade-nine high pure, a `(9,6)` high needs a
bare high neighbour of grade eight and ordinary degree at least
eleven. `IndependentIntervalAudit.sound_interval_grade_lowering`
verifies that a cap reduction checks every removed grade. Its
completeness premise is specific to the local test. The verified
catalogue cover and full joint iteration are still required.

The pinned cached `Mod.lean` build passed 299 transitive axiom
reports. Each report uses only `propext`, `Classical.choice` and
`Quot.sound`. The isolated source rebuild and the final cutoff are
still open.

## Eleven-A exclusion and verified bare-window lowering

`rank_eleven_eleven_a_impossible` excludes the all-grade-nine,
eleven-seven-spoke profile. The genuine width-seven eleven-set has
at least six bare contacts to one six-spoke exception, and at most
three are high contacts. At least three selected low spokes therefore
contribute at least four bare incidences each to omitted highs. The
effective floor is 74, and the low-degree, spoke and omitted-high
allowances total only 81. The twelve incidences exceed the remaining
seven. The original-graph caller
`thirteen_high_rank_eleven_all_grade_nine_a_count_le_ten` uses the
previous eight-spoke exclusion and rules out eleven and all larger
counts when all thirteen high grades equal nine.

At independence ten, `RankTenJoint.bare_window_of_actual_grade`
projects a genuine bare probe to a labelled high shape, preserving
the exact high excess. `anyBareWindow_complete` verifies that the
Boolean check accepts such a witness. `lowerBareIfRejected_sound`
eliminates all rejected grades in an interval, and
`replayBareLowerings_sound` composes verified lowerings. For the
three-leaf star test, Lean's `decide` confirms the stated grade-nine
window and the absence of any grade-ten window. This checks the
nonmonotone grade behaviour without importing a solver result.
Whole-catalogue coverage and the full mixed and weighted computation
remain open.

The pinned cached aggregate passed 312 transitive axiom reports,
with only `propext`, `Classical.choice` and `Quot.sound`.

## Original rank-twelve consumer and a checked mixed degree step

`SevenSpokes.original_graph_pointwise_grade_spoke_cap` checks
`b ≤ 9 + (7 − c)` at every high in the original rank-twelve graph.
The hypotheses are `K₄`-freeness, exactly thirteen highs, no safe
fourteen-set and independence twelve. The proof derives emptiness
of the `(10,8)` population and the five-mark bound, then excludes
the `(11,6)` and `(10,7)` equality cases on genuine endpoints.

`AfterIsolation.two_marks_original_no_ten_six` closes the two-mark
boundary with the explicit pointwise grade cap. Its proof derives
the mark isolation and equality properties, constructs the actual
old and outside probes and counts the disjoint private lows.
`AfterIsolation.verified_goal`, `original_graph_after_isolation`
and `original_graph_future_probe_bound` supply the pointwise cap
and apply the boundary exclusions for all positive mark counts.
The original graph then has ordinary isolated marks, each marked
low row meets every high, and each high has `b ≤ 11`, with
`b + c ≤ 15` whenever `b ≥ 10`. These structural restrictions are
available for the remaining positive-mark contradiction. The
zero-mark no-A grade-ten branches remain open.

At rank ten, `RankTenJoint.mixed_window_of_actual_start` transfers
weighted bounds of an actual mixed probe to a labelled high
graph. It checks the eligibility of every retained high extra
against grade-dependent degree caps.
`degree_refinement_of_checked_mixed_interval` turns rejection of
every longer mixed start in a finite interval into a new ordinary
degree cap via checked triangle-free Ramsey bounds. The proof
retains each actual grade and independent extra set until the
test has rejected its entire interval. The mixed cap composition,
full labelled catalogue cover and rejection of all relevant shapes
remain separate proof obligations.

The pinned cached aggregate passed 328 transitive axiom reports,
with only `propext`, `Classical.choice` and `Quot.sound`. Revision
`720ff2fa1eb04f4e9c9a06ce48620728b50979ca` was pushed to the
research branch.

The isolated source rebuild surfaced an older caller mismatch in
`Order67PEmptyFourActiveElevenFinish.lean`. The exclusion it calls
accepts an inactive-set cardinality at most five. The caller now
passes the inequality from its exact cardinality. The resumed source
rebuild checked `noP_four_no_active_eleven` with the three allowed
axioms and continued through the dependent rank-thirteen modules.

Under a grade-seven ceiling at rank ten, the checked
`nine_width_le_three_impossible_of_grade_seven` rules out a narrow
nine. Its local case violates the effective floor and its nonlocal
case gives a width-at-most-five maximum ten with insufficient raw
degree. Hence a width-at-most-one eight is local. Such an eight
cannot retain five root spokes. With four retained spokes, the root
spends the full ordinary excess and every anchor has exactly two
adjacent private vertices. In
`low_eight_four_spokes_of_six_impossible`, a fifth root spoke can
replace one or two anchors, using those private pairs and
`K₄`-freeness. The replacement eight still has width at most one.
All these statements concern actual independent sets.

`low_seven_five_spokes_of_six_impossible` derives a contradiction
from a low seven retaining five spokes of a six-spoke root. It
needs at least 80 ordinary incidences into the low set and at least
14 into the highs. The total degree of the seven is at most 91.
`grade_seven_spokes_le_five` then tests a root's actual six spokes.
Their low incidence bound is 96 against a maximum of 90, including
the private-fibre allowance. Finally,
`RankTenJoint.original_grade_seven_impossible` closes the
original rank-ten graph under the explicit high grade-seven
ceiling. The derivation of that ceiling from the grade-eight
population remains open.

`grade_seven_cap_of_retained_root_exclusions` applies the two
remaining endpoint exclusions to the actual bare row of a grade-eight
high. Its hypotheses rule out a local nine retaining seven neighbours
and a ten retaining six. The pinned cached aggregate checked all ten
new rank-ten declarations and their imports, with 338 transitive
reports restricted to `propext`, `Classical.choice` and `Quot.sound`.
The isolated project-source build also checked the four-mark
rank-thirteen exclusion after the older caller repair and has proceeded
to the top-rank count assembly.

## Zero-mark four-leaf atlas and original endpoint budgets

At independence twelve, `rank_twelve_no_mark_four_leaf_graph` applies to the thirteen actual highs under K₄-freeness, no safe fourteen, the seven-spoke cap and an actual maximum twelve-set I. It exhibits four (8,7) leaves in I, a member of the checked 1,897-graph triangle-free nine-vertex atlas on the remaining highs and a parent in that core for each leaf. Every bare edge of the original high graph is represented in both directions. Parents may coincide. The selected leaves have their parent outside I. `rank_twelve_original_mark_cases` and both safe-set and transversal consumers now carry this condition in the zero-mark alternative.

`LocalEndpoint.Endpoint.bare_row_support_bounds` applies to any genuine bare row rooted at a high of grade at least seven, with exactly thirteen highs and independence twelve. For an ordinary-local endpoint of size n after u steps, the order is 9, 10, 11 or 12, with effective floors 52, 63, 74 and 84. With t selected high bare contacts of the root, the high width is at most t+2u. The theorem charges the root’s retained low contacts and each other omitted high’s shortage in the same inequality. `RankTwelveSupport.projected_shortages`, `projected_costs` and `projected_maximum_leaves` transport these bounds to the thirteen original labels. `RankTwelveSupport.bare_window_of_original` supplies a labelled support for each original root under any valid pointwise grade ceiling.

Two independent native runs on the pinned nine-atlas rows found zero survivors among 939,015 sorted leaf attachments. A third simplified run also found zero without the ordinary bounds, mixed probes, raw bound or grade-ten mate test. The simplified run uses only the maximum twelve, the existence of grade ten, the initial grade caps and bare probes at grades eight through ten. It eliminated 305,761 attachments before the maximum check, then 594,245 by the designated maximum, 32,893 by the grade-ten probe, 6,115 in the first grade-lowering pass and one in the second. This is a diagnostic result. The campaign still requires a kernel-checked exhaustion of the labelled windows. A weaker test using the four designated leaf probes in place of the full grade propagation retained 825 attachments.

In the positive three-mark branch, Terra proved `three_marks_all_nine_seven_unmarked_pure` for the case in which every unmarked high is (9,7). At each unmarked root the bare row has an actual maximum-twelve endpoint. It selects eight highs and four lows. The five omitted highs are ordinary-independent, and at least three of the four other omitted highs have no ordinary contact with those four lows. Terra’s independent low-reservoir proof further obtains ten low vertices missing all eight selected highs ordinarily, with independence number at most four on that set. The two regular-cycle cases and the nonregular candidate remain open.

The cached aggregate `Mod.lean` build passed on Lean 4.33.1 with **558 of 558** requested axiom reports, including both cutoff consumers. All dependencies were contained in `propext`, `Classical.choice` and `Quot.sound`. The isolated project-source rebuild is still in progress. The numerical replay has been reconstructed directly from the committed atlas source. From the repository root run `g++ -std=c++20 -O3 Order67ThirteenHighTwelveFourLeafCensus.cpp -o four-leaf-census` and `./four-leaf-census Order67TriangleFreeAtlasNineLevel9.lean`. The verified command for the audit log was `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py four-leaf-windows` after `recheck-mod.ps1`. Its output is `generalisation04-lead/four-leaf-windows-558-axioms.log` under the local campaign folder.

## Maximum-cut reduction and independent grade-eight degree proof

`rank_twelve_no_mark_no_selected_ten` excludes a grade-ten high from **every** maximum twelve in the zero-mark, no-(9,7) branch. A selected grade-ten x uses both available units of seven-spoke deficit. The omitted highs each need at least two selected bare contacts. Every other selected high has at most one high neighbour. The grade-ten mate of x forces more edges across this cut than the selected highs can supply. `rank_twelve_no_mark_maximum_core` gives at least eight selected highs, at most five omitted highs, at most two selected highs with two or more high neighbours, and at most four high neighbours at every selected high. Its total deficit-plus-shortage bound is two. Batch 1 supplies the required no-(9,7) hypothesis in the original zero-mark case.

`RankTwelveSupport.four_leaf_feasible_of_original` proves the actual original zero-mark graph has a member of the sorted four-leaf atlas family meeting every labelled support requirement, under just K₄-freeness, exactly thirteen highs, no safe fourteen, and independence twelve. `RankTwelveSupport.infeasible_of_replay` justifies sequential grade reductions using such windows. `RankTwelveSupport.small_cut_of_original` independently places the actual maximum into the complete atlas of its two to five omitted highs, with its selected rows sorted by their actual adjacency masks. It preserves the exact maximum and every subsequent bare probe. The transport, counting and completeness in these declarations are kernel checked. The numerical rejection of the entire family still needs a corresponding kernel proof.

The smaller diagnostic family has 11,109 labelled maximum presentations after its initial degree, leaf and shortage tests. There are 3,355 orbits under relabelling the omitted graph. Neither count is used as a premise. A direct Finset-based kernel calculation on a single nine-core attachment used more than 18 GB, interfering with concurrent imports. The lead stopped that isolated calculation and reran the affected imports. The replacement word calculation for that attachment has passed `decide +kernel`; its source rows and the general graph-to-word transport require independent verification before the attachment is formally excluded.

For independence ten, Luna’s `grade_eight_six_all_neighbors_bare` removes the previous apparent circle. Adding any nonbare neighbour to an actual (8,6) root produces a forbidden independent nine of high width at most three. `actual_initial_profile` proves the whole first vertex table from high grades between six and eight. `grade_eight_ordinary_degree_le_ten` then bounds the ordinary degree of each grade-eight high by ten. Thus `no_high_grade_eight_six` excludes the row under the original grade-eight ceiling alone. Luna is checking the one-step (8,5) and (8,4) extra-neighbour bounds needed for the next two vertex inequalities. The independent rank-ten atlas worker has checked the actual bare-nine to local-ten support lift and is instantiating the finite data for 445363 and 477713.

At three marks and all unmarked rows (9,7), `three_marks_all_nine_seven_ordinary_twelve_low_reservoir` produces, for each unmarked root, an actual maximum-twelve endpoint with eight selected highs, and at least twelve low vertices missing all eight ordinarily. Every independent subset of those lows has size at most four. Terra’s stronger 18-low result requires an explicit unique alternating half and its shared support across five roots. The ten-cycle alternating-half classification is checked on labels. The separate C4+C6 and bridged cases lack that common-half implication.

## Two to five omitted highs and the consuming cutoff

`rank_twelve_no_mark_maximum_omits_two_highs` rules out width twelve of any actual independent twelve under the graph hypotheses above and at most seven low bare spokes per high. A one-vertex cover of the bare graph on the highs is impossible by `rank_twelve_no_mark_no_one_vertex_cover`. Combined with the verified maximum deficit bounds, every maximum now selects eight to eleven highs. It selects at least four (8,7) highs, no grade-ten high, and at most two highs with two or more bare high neighbours. The actual original graph has an omitted grade-ten high. `RankTwelveSupport.small_cut_of_original` retains a triangle-free labelled graph, an actual maximum, actual grades and root windows under every valid grade ceiling. The omitted graph has order two through five and the high incidence masks are sorted. The independently repeated native screen rejects 11,101 candidate maximum presentations in this range, including 209 with two omitted highs. Complete Lean coverage and rejection of these presentations remain outstanding.

`rank_twelve_original_mark_cases` and `rank_ten_original_maximum_cases` feed `safe_fourteen_of_thirteen_high_remaining_maximum_profiles` and `transversal_of_thirteen_high_remaining_maximum_profiles`. The latter yields transversal number at most 53 under three hypotheses excluding `RankTenMaximumCases`, the independence-eleven grade-ten ceiling, and `RankTwelveMarkCases` on actual counterexample graphs. At three marks, when every unmarked high is (9,7), the original case now includes the twelve-low reservoir. The stronger eighteen-low result needs the explicit alternating cycle and common support.

Luna's low-degree lane has checked `grade_eight_five_pure` and `grade_eight_four_low_contacts_eq_four`. The other Luna lane has checked the finite grade-nine endpoint data and the generic original-graph lift for 445363 and 477713, and is constructing their shape callers. Terra is proving the two-core coverage and retaining the three-mark cycle investigation. The lead is proving soundness of the numeric root rejection. The earlier four-leaf path, old no-A proofs and positive-mark cases remain available.

The pinned cached aggregate passed **678 of 678 transitive axiom reports**. Every reported axiom belongs to `propext`, `Classical.choice` or `Quot.sound`, including both consuming theorems. The independent project-source rebuild is in progress. Commands were `round4-lead/compile-queue.ps1 -Modules ...`, `round4-lead/recheck-mod.ps1` and `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py maximum-core-cutoff`. The complete output is preserved in [the compressed Lean audit](Order67ThirteenHighRound4AxiomAudit.txt.gz).

## The original grade-nine threshold and the two-core certificates

`RankTenLowDegreeLuna.thirteen_high_rank_ten_has_grade_at_least_nine` assumes K₄-freeness on 67 vertices, exactly thirteen highs, every safe set of size at most thirteen, and independence ten. It concludes that some vertex has bare degree at least nine. The proof first excludes (8,6). The (8,5) and (8,4) neighbour restrictions give the bound that no independent ten can retain seven bare neighbours of a high. For any grade-eight high an extra ordinary neighbour would produce an independent nine retaining all eight bare neighbours. Its local floor contradicts the third vertex row, while any enlargement gives a ten retaining seven. Thus every grade-eight high is pure under the proposed ceiling. The fourth-row inequalities apply at every high and contradict the ceiling. The transitive proof uses no shape enumeration or external solver.

`rank_eleven_original_remaining_profiles` retains an actual high of bare grade at least nine, the universal grade-ten ceiling, the seven-spoke ceiling, the all-nine count bound, and the grade-ten contact restrictions. If all grades are at most nine and all spoke counts are at most six, it also retains at least four (9,6) highs and an exceptional bare high neighbour at each such high. When every high has grade exactly nine, each such root has exactly one bare high neighbour with at most four spokes. That neighbour has three or four spokes. Each other bare high neighbour has at least five. Luna is investigating how many such roots one exceptional neighbour can serve.

`RankTwelveSupport.four_leaf_avoids_first_of_original` excludes nine-atlas index 5 with parents [0,5,5,5] in the actual zero-mark reduction. `rank_twelve_grade_ten_cut_balance` sharpens the crossing budget at every omitted grade-ten high x. With S the selected highs, O the omitted highs, and T the selected highs with at least three bare high contacts, it proves 2|O|+3 ≤ |S|+2+|T|+d_O(x). At width eight, x must have a bare neighbour in O. If every selected high has at most two high contacts, x has at least three in O.

`RankTwelveSupport.two_core_all_replays` checks the root traces on the entire 209-code domain using kernel reduction. `RankTwelveSupport.two_core_impossible_of_valid` turns this into an exclusion under precisely the arithmetic admission predicate, the two labelled core adjacency rows, and the equality of each actual selected row mask to its sorted count block. The two-core graph-to-code coverage proof is in progress. The proof of numeric replay preserves the real grade at every lowering, accounts for all excluded support intervals, and checks the final permitted degree range, the remaining grade-ten witness, and the designated maximum with its eligible leaves. On larger omitted cores, all 40 listed presentations of five-core index 3 have a checked rejection theorem. Full coverage for omitted orders three, four and five is open.

Luna's two independent lanes now own the rank-eleven exceptional-fibre analysis and rank-ten reverse support forcing. Terra owns the original cut-to-catalogue implications, while the lead owns the kernel replays, sorted enumeration and consuming cutoff. The three-mark low reservoirs and older no-A route are preserved. The independent source rebuild is still running.

The pinned cached aggregate passed **733 of 733 transitive axiom reports**. Both `safe_fourteen_of_thirteen_high_remaining_nine_threshold` and `transversal_of_thirteen_high_remaining_nine_threshold` consume the new original-graph grade-nine threshold, the complete rank-eleven profile stated above, and the latest rank-twelve mark reduction. Their remaining assumptions are exactly one exclusion at each of ranks ten, eleven and twelve. The archived reports contain only `propext`, `Classical.choice` and `Quot.sound`. The full log is in [the compressed audit](Order67ThirteenHighRound4AxiomAudit.txt.gz).

The aggregate was rebuilt with `round4-lead/recheck-mod-snapshot.ps1` and verified with `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py grade-nine-threshold`. The lead individually rebuilt the two atlas source files in an isolated directory with that directory first on LEAN_PATH. The audited source SHA-256s are 9443235C25C0EB1F7CAA8C1714B89075CD4A4D345572925339186658395B7D57 for the generic lift and B1F3DF62650AC447E58963FC272E35B42CA2AC9A67B9F320731963841FC719B2 for its forward callers. Luna's additional reverse support results are in a separate working module. The isolated project-source build has yet to finish.

## Width eleven eliminated in the zero-mark branch

The last published aggregate at `3cbc17df672bfeb525f2e1e3dc73ecc1573c30d9` checked 733 declarations. Since that commit, Terra's `RankTwelveSupport.two_core_actual_impossible` has checked for every graph on two omitted vertices and every bounded monotone list of eleven selected incidence rows. It assumes only the genuine `CutPossible` conditions on that presentation. The argument derives the correct two column sums, rules out any row touching both endpoints of a core edge, and accounts for missing contacts and special rows in a single budget of two. An actual omitted grade-ten root supplies the required core vertex of total high degree at least five. The sorted multiplicities therefore fall in the independently checked 209-code replay domain. Both core graphs are covered.

`RankTwelveSupport.small_cut_of_given_maximum` preserves the supplied maximum twelve-set and its exact numbers of selected and omitted highs. Combined with the two-core theorem, `RankTwelveSupport.rank_twelve_zero_mark_maximum_omits_three_highs` proves that **every** independent twelve selects at most ten highs. It assumes K₄-freeness, exactly thirteen highs, no safe fourteen, independence twelve, and at most seven spokes at every high. The earlier lower bound gives widths eight, nine or ten. These original-graph declarations have checked in an isolated import of Terra's source. The rebuild under canonical module names and the update of both cutoff consumers are in progress.

At width eight, `rank_twelve_width_eight_sparse_core_has_triple` supplies an actual bare edge inside the five omitted highs, incident to a grade-ten root. If all five have internal bare degree at most two, three of them form an ordinary-independent set. In particular neither an empty bare core nor a spanning bare five-cycle can occur. At width ten, the checked finite coverage/rejection theorems `packed_3_1_candidate_rejected` and `packed_3_2_candidate_rejected` cover all 592 and 385 admissible incidence lists respectively. The edgeless three-core group has 1,272 proposed rejections. Its monolithic kernel replay exceeded the process memory limit. The replay is being rebuilt in smaller proof modules. The graph-to-admission proof for general core size has checked the actual degree, triangle, leaf and shortage conditions. Its grade-ten condition is in progress. No count from the native screen supplies coverage.

At independence eleven, Luna's `rank_eleven_exception_served_hub_old_neighbor_profile` assumes the all-grade-nine, at-most-six-spoke case. If a (9,6) high's exceptional neighbour has three spokes then its two other bare high neighbours both have six. If the exception has four spokes then both other neighbours have at least five and at least one has six. The other Luna lane has checked all four reverse support lifts on the two remaining labelled grade-ten shapes at independence ten. The reverse lifts use the terminal inequality `44 + excess ≤ capSum`; the weaker excess bound alone does not force the stated supports. The final shape contradictions are in progress. At rank twelve with three marks and every other high (9,7), the 22 sorted two-regular five-by-five incidence patterns have checked cycle traversals. Transport of those finite labels to the original graph is in progress.

The unconditional cutoff remains open at independence ten (grades nine and ten), eleven (grades nine and ten under the profile restrictions), and twelve (zero through three marks). The older certificate proofs and the positive-mark low-reservoir investigation remain available. The full independent source build is still running. The current verified aggregate and the individually checked working proofs are distinguished above.

## Three grade-ten shapes and the regular three-mark case

Luna completed `RankTenJoint.shape445_no_grade_ten_in_H` and `RankTenJoint.shape477_no_grade_ten_in_H`. Each assumes a genuine original graph context, thirteen highs, independence ten, the high lower degree bound, a labelling of exactly those thirteen vertices, and equivalence between labelled adjacency and the original bare edges. A grade-ten row at the hub requires a grade-nine spoke. The forward and reverse equality cases then force all six spokes to have grade nine. Their ordinary low score is exactly 30, below the necessary 32. With the previous `shape481670_no_grade_ten_in_H`, all three proposed residual shapes exclude grade ten. `rank_ten_original_remaining_shapes` has only the original four counterexample hypotheses. Its conclusion is either maximum grade nine or maximum grade ten with no labelling by any of these three graphs. The numerical screen's assertion that every grade-ten graph reaches the three shapes still needs a proof. A rooted alternative uses its at least five independent high neighbours, leaving at most seven other highs beyond the root.

Terra's `RankTwelveSupport.actual_cut_candidate_rows` has checked in its canonical import closure. From `CutPossible`, `r+w=13`, monotonicity, bounded masks and the exact core-word adjacency equivalence it proves every `CandidateRows` condition. No enumeration count is a hypothesis. The two-core exclusion, `three_to_five_cut_of_original`, the strengthened mark reduction and its nine-threshold safe-set and transversal consumers have all passed independently. `labelled_small_cut_of_given_maximum` also gives the injection mapping the omitted atlas graph onto exactly the original omitted highs with both adjacency directions. Among larger cores the complete four-core index-5 coverage and rejection checks 452 lists. The five-core index-9 admission predicate has no solutions. The extended certificate calculations use a prechecked menu of admissible rows and five running column counts.

At three marks with every other high (9,7), `AfterIsolation.three_marks_all_nine_seven_actual_cycle_labels` constructs a labelling of the ten original unmarked highs as a spanning ten-cycle or as disjoint four- and six-cycles. Both sides of its five-by-five incidence cut are the actual high vertices with two opposite-side bare contacts. Terra's `three_marks_actual_cycle_ten_eighteen_low_full_constraints` applies to a supplied ten-cycle labelling and every independent eight-high set containing the marks. It gives eighteen lows, a four-low row for each of the five omitted highs, and bounds four and five on independent and safe subsets of those lows. Separately, `regular_root_three_private_lows` gives each of the ten unmarked highs at least three lows for which it is the only high bare neighbour. Terra's isolated `three_marks_universal_fifteen_low_reservoir` therefore gives fifteen ordinarily missed lows for **every** set of eight highs containing the three marks, including sets with internal edges. The four-support and common-root strengthening is being assembled. A local twelve-low SAT model included too few of these original high incidences to settle this branch.

At rank eleven, the tightened `rank_eleven_original_remaining_profiles` includes the six-spoke hub's other-neighbour profile in the all-nine case. A three-spoke exception forces at least five (9,6) highs globally, by `rank_eleven_exception_global_hub_population_lower`. Luna is testing the exact four- and five-hub populations using independent supports that omit each hub in turn.

The main source rebuild and the aggregate audit have separate output trees. A supplemental source-build job exhausted virtual memory while importing an older module. It resumed from its source-built products with smaller concurrency and a temporary output file per compile. The lead also serialised new certificate launches during imports. A previous failed import or failed monolithic calculation contributes no proof or clean-build credit.

The cached aggregate now passes **835 of 835 transitive axiom reports**, including `safe_fourteen_of_thirteen_high_remaining_shapes` and `transversal_of_thirteen_high_remaining_shapes`. Each theorem assumes the three remaining original-graph exclusions at independence ten, eleven and twelve. The unconditional at-most-thirteen-high theorem remains open. Run the pinned compiler via `.local/order67-thirteen-high/round4-lead/recheck-mod.ps1`, then `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py three-shapes-width-eleven`. The latter returned `expected 835 present 835 missing [] bad [] errors []`. The complete output is in [the compressed audit](Order67ThirteenHighRound4AxiomAudit.txt.gz). The supplemental and full project-source builds were still running at publication.

**Subsequent checks in the working tree.** The lead checked `positive_maximum_width_and_marks` and `marked_maximum_contact_bounds`. With positive marks every maximum selects at least six highs, at least two marks are selected if there are three, and at least seven highs are selected when there are two or more marks and a mark is omitted. Under one or two marks no marked bare-row endpoint reaches twelve. In the regular three-mark branch Terra checked `three_marks_regular_seventeen_low_envelope`, with three genuine root endpoints on the same eight-high support and at least seventeen ordinarily missed lows. Terra also checked `ten_private_triples_simultaneous`, giving thirty distinct lows in ten private triples, with a bare cross-edge and an ordinary two-edge matching for every compatible pair. A bounded simultaneous SAT search was inconclusive. A separately checked high-incidence-only model realizes support sizes 17, 17, 17, 16, so those incidence conditions alone cannot force eighteen on a split-cycle support. At rank eleven Luna checked `rank_eleven_exactly_four_nine_six_hubs_impossible` under the all-nine and six-spoke caps. At rank ten Luna checked `actual_grade_ten_rooted_cut_projection`, using the high bare neighbours of a genuine grade-ten vertex as the independent side. These working results are outside the 835-report aggregate.

## Working frontier after publication 2d6e7a690

The remote branch matched `2d6e7a69010325eafe3ff881f93842cec60cd49a` after the push. Its 835-entry aggregate has a complete local source-import closure in Git. The isolated clean rebuild remains outstanding.

At rank twelve without marks, `RankTwelveSupport.rank_twelve_three_omitted_highs_have_no_bare_edges` now lifts the two positive-edge three-core replays to the original omitted highs of every maximum twelve. The edgeless three-core numeric list checks 1,272 traces. Its total coverage and consuming width-ten exclusion are being assembled. The five-core edgeless graph is independently excluded by `five_empty_core_impossible` from the actual admission predicate: counting all five columns contradicts the grade-ten root's floor. At positive marks, `positive_cut_of_given_maximum` gives an honest 13-high reconstruction from a triangle-free core on at most seven omitted highs. `positive_bare_window_of_original` and `positive_maximum_window_of_original` transfer real endpoint and maximum constraints to arbitrary correct high labels. `exists_maximum_with_two_contacts_per_omitted_mark` chooses an actual maximum by maximizing its selected marks and gives two bare low contacts at each omitted mark. With three marks `three_mark_maximum_width_at_least_seven` gives at least seven selected highs at every maximum; the improved inequality is `2 raw + 2 selectedMarks ≤ 10 |I| + 8 width + deficit`.

A diagnostic three-mark screen rejected grade ten on all 12,172 unmarked high-graph atlas shapes. An independent rooted reconstruction with the central vertex fixed and three marked rows set to zero produced 28,256 candidate presentations and a proposed rejection trace of length at most ten for every one. A control with both endpoint inequalities removed admitted all 12,172 shapes and allowed grade ten on 4,689. These enumerations do not close grade ten; the positive-window kernel bridge and complete rooted coverage are in progress.

Terra proved `marked_bare_row_dominates_all` and `marked_row_thirty_double_low_contacts`: every marked row dominates all vertices outside it, and among the 46 outside lows at least 30 have at least two ordinary contacts to the row. Total outside-low contacts to that row are at least 76. The latter uses the pointwise grade inequality already established on the original graph. In the regular three-mark case `three_marks_two_common_lows` gives two marks sharing two distinct bare low neighbours. A high-incidence-only witness has exactly five repeated mark incidences, with pair intersections 1, 2, 2 and no triple intersection; it omits all low–low constraints. At rank eleven the five-vertex triangle-free profile obstruction is checked. Luna is transporting it to the five actual (9,6) hubs. At rank ten Luna is testing highest-contact buckets under the genuine seven-spoke cap. The isolated and clean rebuilds and both numerical proof queues continue.


## Width ten and exact five hubs excluded, 13 December

With the original hypotheses of K₄-freeness, exactly thirteen highs, no safe fourteen and independence twelve, and with every high having at most seven spokes, `RankTwelveSupport.rank_twelve_zero_mark_maximum_omits_four_highs` holds for every independent twelve-set. Each such set leaves at least four highs outside and selects at most nine. The previous lower bound of eight still applies. `RankTwelveSupport.three_core_actual_impossible` closes the three-vertex omitted core including its edgeless representative. Its three certified groups cover 1,272, 592 and 385 row lists. `four_to_five_cut_of_original` supplies a genuinely labelled cut on four or five omitted highs. Some four- and five-core groups also pass. The zero-mark branch as a whole is open.

Under the original independence-eleven context with thirteen highs, every high of bare grade nine and at most six spokes, `rank_eleven_exactly_five_nine_six_hubs_impossible` and the exact-four exclusion imply `rank_eleven_all_grade_nine_six_spoke_hubs_at_least_six`. The degree-one-or-two graph on six possible hubs has another verified restriction. If an independent four omits a specified hub, the graph consists of two three-vertex paths, and that hub is a centre. At most two vertices can each have such an independent four omitting itself. Application to every three-spoke exception on the original six-hub face is underway. Mixed-grade, grade-ten and other all-nine profiles at independence eleven remain open.

At independence ten, `RankTenJoint.actual_grade_ten_rooted_cut_projection` projects the bare neighbours of an actual grade-ten vertex onto a rooted cut. `top_high_contact_root_row_profile` and `next_high_contact_root_row_profile` treat roots with ten and nine high bare contacts respectively. In the first case the ten independent high neighbours have at least 57 low spokes in total and every grade-nine neighbour is pure. In the second case the nine high neighbours have at least 50 low spokes in total. Both conclusions use the original graph, and the bare grade of each of those neighbours is at most nine. The combinatorial domain size 807,069,554 in `rooted_atlas_reduced_domain_size` counts presentations. The maximum-nine branch and the remaining maximum-ten graphs require exclusions.

For the rank-twelve regular three-mark case with all ten unmarked highs of type (9,7), `AfterIsolation.three_marks_regular_seventeen_low_envelope` gives three actual endpoints sharing the same independent eight-high support. At least seventeen lows miss this entire support ordinarily, and independent and safe subsets of those lows have sizes at most four and five. Terra's additional checked private-fibre results involve the same thirty lows in ten disjoint triples. For each mark, at least fourteen of these lows meet its marked row at least twice ordinarily. Two marks share at least four of these double-contact lows. This does not identify that pair with the previously established pair sharing two bare spokes. The common-support and low–low investigations continue.

`rank_eleven_original_residual_hubs` and `rank_twelve_original_residual_cuts` obtain their full profiles from just the four original counterexample hypotheses at the indicated independence. Their consumers are `safe_fourteen_of_thirteen_high_remaining_cuts_and_hubs` and `transversal_of_thirteen_high_remaining_cuts_and_hubs`. Both require the three uniformly quantified contradictions for `RankTenRemainingShapes`, `RankElevenResidualHubs` and `RankTwelveResidualCuts` respectively. They conclude a safe set of size at least fourteen and transversal number at most 53 for any order-67 K₄-free graph with at most thirteen highs.

The three live worker contexts are preserved. Luna is investigating the six-hub exception cover and the grade-ten high-contact buckets in separate contexts. Terra is extracting constraints on an actual common low reservoir for three regular roots. The lead is checking the remaining zero-mark omitted cores and the three-mark grade-ten windows. `RankTwelveSupport.positive_trace_sound` has passed Lean on the original graph, including both the actual cap vector and the actual mark labels. It says every proposed cap-lowering trace preserves a genuine grade-ten root. Finite reconstruction and complete rejection must also be established before using it to exclude grade ten. For comparison, an independent attachment of a grade-ten high to a nine-vertex triangle-free core gives only 10,575 proposed rooted masks of size five to nine across the 1,897 existing atlas entries. This count is a diagnostic.


The pinned cached build compiled both new consumers and passed 911 of 911 named reports, up from 835. `Order67ThirteenHighRound4AxiomAudit.txt.gz` retains this complete report. `Order67ThirteenHighRound4ModuleAudit.txt.gz` lists all 15,762 constants in the 1,236 changed project modules since `5b657996`, including generated declarations and private helpers, with their complete transitive axiom sets. Only `propext`, `Classical.choice` and `Quot.sound` occurred. Verification commands were `round4-lead/recheck-mod.ps1`, `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py six-hubs` and `python -B Order67ThirteenHighRound4ModuleAudit.py` with the audited import paths. Before committing, the last command additionally included the 68 newly verified modules via `--include`. At this commit, a revision-to-baseline Git diff alone selects the same modules. The isolated project-source rebuilds are still underway. No clean build of the unconditional cutoff exists.

Subsequent working result, 06:48 NZDT. `RankTwelveSupport.three_marks_no_grade_ten_one_spoke` passed its graph-level Lean caller and direct transitive audit. At independence twelve with three marks, a high of type (10,1) is excluded. This theorem uses the original grade-ten root and the three genuine mark labels, with caps and isolation derived in the preceding reductions. The associated one-vertex omitted-core replay is checked by the kernel. This result is queued for the next aggregate. A separate placement of the three marks after a nine-vertex atlas core reduced the longest native rejection trace to four operations across 10,575 candidate attachments; its new graph-to-replay bridge is still being built.


## Working frontier after 80d20c7c8

The remote branch matched `80d20c7c8c7b2b5fdf7fe3bf502423be5c882ca7`. At rank twelve, `rank_twelve_original_grade_nine_population` now certifies that a counterexample with every high of bare grade at most nine has at least one mark and at least two grade-nine highs. If it has one or two marks there are at least four grade-nine highs. `rank_twelve_original_maximum_grade_at_least_nine` follows without a mark hypothesis. For the narrow three-mark endpoint of raw degree sum 86, `AfterIsolation.narrow_marked_endpoint_incidence` proves all five selected lows have bare degree five, all five selected unmarked highs are (9,7), and each of the five off-root omitted highs has exactly two bare contacts into the selected highs and none into the selected lows.

The independent nine-core attachment replay now has kernel-checked numerical examples including multi-step traces. Of its 10,575 proposed attachments, 9,935 have a one-step native rejection, 552 need two steps, 70 need three and 18 need four in the current trace table. Complete Lean coverage and a consuming graph theorem are outstanding. At one and two marks a separate grade-eleven diagnostic rejected all 508 fixed-centre presentations tested on cores of orders one to three. The larger cores are still to be tested.

At 07:18 NZDT the independent one- and two-mark grade-eleven screen finished. With the central vertex fixed, the counts for one mark on cores of orders one through five were 1, 11, 275, 8,217 and 231,826. For two marks the counts on orders one through four were 1, 10, 210 and 4,554. All 245,105 presentations had a native rejection. A kernel proof still requires a degree-eleven initial cap and floor, the genuine marked graph projection and complete trace coverage. The existing three-mark degree-ten theorem does not supply these.

Luna’s rank-ten edge-core proof gives a selected grade-nine neighbour exactly two high bare contacts, seven spokes and purity when the original ten-high-contact root has an edge between its two omitted highs. With nine high contacts and an edge among the three omitted highs, a selected grade-nine neighbour is pure and has at least six spokes. At rank eleven exactly six (9,6) hubs permit at most two hubs served by a three-spoke high. Terra has checked ten distinct outside bare hits from each realized independent four on the common seventeen-low reservoir and a simultaneous cross-contact statement for an actual disjoint private triple and two realized rows. The comparison with a second support and its union bound are under construction. These working results have direct audits where indicated by their module logs. The 911-report aggregate remains the last published audit.

At 07:30 NZDT, the two large highs can be chosen simultaneously. Under the original four rank-twelve counterexample hypotheses and a positive mark count, `AfterIsolation.original_positive_marks_independent_large_pair` produces distinct nonadjacent original highs x,y, each of bare grade at least nine. Its stronger local form, `marked_row_two_large_highs`, puts two such highs in each actual endpoint grown from a marked bare row. The proof uses the raw floor and the disjointness of a selected high's high contacts from both the selected highs and the omitted mark. On the regular three-mark branch, Terra's independently compiled `three_marks_two_distinct_realized_reservoirs` gives two genuinely distinct independent eight-high supports, one shared by three roots and missing at least 17 lows, the other shared by two different roots and missing at least 16. The two latter roots belong to the first support. Luna's `rank_eleven_exact_six_c4_terminal_hub_neighbors` gives a set of three or four other bare-independent hubs containing every bare hub neighbour of each four-spoke-served hub. Luna's `top_high_contact_grade_nine_reaches_omitted_high` gives an actual incidence into the two omitted highs for each grade-nine neighbour in the ten-high-contact bucket. All four working callers report only the permitted axioms.

A new diagnostic tests large all-high independent sets at positive marks. With eleven selected highs containing all marks, the two-vertex omitted cores yield 352, 275 and 210 presentations at one, two and three marks. Every presentation hits a grade floor using just the isolated endpoint budget. With ten selected highs the analogous counts were 14,157, 8,217 and 4,554, again with zero survivors. This test permits unmarked zero rows. To certify it one must place the genuine marks first among all zero rows and replay the arithmetic coverage. The experiment alone does not change the width bounds in the cutoff.

The full project-source rebuild encountered a failed read of a pinned mathlib object while compiling `Order67ThirteenHighTwelveElevenTwo`. The file exists. The build resumed from its isolated products with transient-read retries, staged output, and additional memory headroom. The separate consumer-source rebuild is still in progress.

At 07:42 NZDT, the original positive-width result also passed. `AfterIsolation.original_positive_high_width_and_spokes` says any independent set selects at most eleven highs and every high x satisfies b(x)+m ≤ 11+c(x). Hence grade eleven needs at least m spokes, and grade ten needs at least m−1 spokes. The bound on each vertex comes from the actual independent union of its high bare neighbours with all marks. `AfterIsolation.few_marks_grade_nine_row_has_nine_seven` shows that when the high-grade cap is nine and m≤2, every marked-row endpoint has order eleven, width six, and contains an actual (9,7) high, or at least two if m=1. `AfterIsolation.narrow_near_marked_four_private_lows` also checks four genuine private lows and a fifth low with no high bare contact in the narrow endpoint.

At independence ten, Luna's independent translation of the full joint replay rejects all 352 rooted masks in the ten-high-contact bucket even though 316 survive the first cap test. The corrected stage partition is two initial degree-eleven violations, one immediate root lowering, 179 losses of grade-ten support after the first cap update, and 170 root lowerings at that subsequent stage. Luna has now lifted the first two to the original graph in `top_high_contact_uniform_edge_endpoint_impossible`. In each case ten selected highs attach to the same endpoint of the omitted edge, forcing eleven bare high contacts at that endpoint. The other 350 remain diagnostic. At independence eleven the c4 terminal occupies three or four hubs. At independence twelve `AfterIsolation.three_marks_two_reservoirs_twenty_four_union` gives actual directed differences of at least six and seven and a union of size at least 24. The C₁₀ refinements and the terminal low–low contradiction are still open.

Using the more permissive eleven-grade cap even for three marks, a second native run still rejects all 837 two-core and 26,928 three-core presentations of wide positive independent high sets. In the two-core screen 776 rejections need one cap lowering; the longest trace uses ten. In the three-core screen 23,992 need one and the longest uses eleven. The Lean bridges must retain genuine isolated marks even when other zero incidence rows exist. The separate nine-core grade-ten construction now has checked graph-row correspondence and checked concatenation of covered atlas intervals. Its full atlas and original caller remain pending.

At 07:57 NZDT, `rank_twelve_original_grade_eleven_pure` passed with only the original four counterexample hypotheses and b(x)=11. There are one or two marks, m≤c(x)≤4, every ordinary edge incident to x is bare, and its ordinary degree is exactly eleven. `rank_twelve_original_large_grade_cuts` now consumes this fact along with the independent large pair, width and spoke bounds, the (10,1) exclusion and the simultaneous regular three-mark profile. The four original graph hypotheses also imply `rank_twelve_original_few_marks_nine_seven`: with grade cap nine and at most two marks there is at least one (9,7) high, and with one mark there are at least two.

Terra checked `three_marks_actual_cycle_ten_thirty_six_low_union`, including construction of the two actual eight-high supports. Their missed-low reservoirs have union of size at least 36; the marked rows have at least six repeated low incidences. The generic graph theorem `independent_four_reservoir_high_contact_budget` bounds |D| plus the number of high bare contacts from an independent four T in D by 27 when D consists of lows and every safe subset has size at most five. The earlier seventeen-low SAT incidence witness violates the full meaning of a bare edge 106 times. In its labels, (0,5) is called bare although 9 is an ordinary common neighbour. That witness realizes only the earlier counting abstraction. Terra is checking a new bounded instance with the full local implication for bare edges.

## Original large-grade cutoff and audit, 08:05 NZDT

The original graph callers `rank_ten_original_edge_core_rows`, `rank_eleven_original_six_hub_rows` and `rank_twelve_original_large_grade_cuts` all passed. They assume K₄-freeness on 67 vertices, thirteen actual highs, every safe set of size at most thirteen, and the specified independence number. The safe-fourteen and transversal consumers `safe_fourteen_of_thirteen_high_remaining_large_grade_cuts` and `transversal_of_thirteen_high_remaining_large_grade_cuts` compile with one remaining universally quantified contradiction for each of ranks ten, eleven and twelve. The rank-twelve caller includes grade-eleven purity and ordinary degree eleven, an independent pair of large-grade highs, the positive-mark width and spoke bounds, the three-mark (10,1) exclusion and the simultaneous private triples on the regular three-mark face.

The named aggregate advanced from 911 to 984 reports. The independent transitive pass covered all 16,409 constants, including private and generated declarations, in the 1,286 changed modules since 5b657996. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The pinned project compiler checked the three callers and both consumers. The checkpoint was built incrementally. The isolated source rebuild of the project and the downstream consumer rebuild are still in progress. The two attached audit archives preserve the output.

Reproduction commands, from the project root, were `.local/order67-thirteen-high/round4-lead/large-grade-release.ps1`, `.local/order67-thirteen-high/round4-lead/recheck-mod.ps1`, `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py large-grade-cuts` and `.local/order67-thirteen-high/round4-lead/large-grade-module-audit.ps1`. The checked-in module audit driver can reproduce the final pass for this revision against its compiled Mod import closure using `python -B Order67ThirteenHighRound4ModuleAudit.py`.

Work beyond this frozen audit includes a checked original graph projection `three_marks_grade_ten_nine_core_survivor`. Any grade-ten high at three marks determines a genuine nine-vertex core among the 1,897 covered cores and an independent attachment mask, and its true grades survive every admissible lowering trace. Numerical coverage of the masks is partial in Lean. No full grade-ten exclusion follows yet. Terra's physical seventeen-low equality search has two ownership profiles. Both searches remain inconclusive with ordinary/bare matching and local bare-edge semantics. With the full safe-six constraints removed one physical local model survives, but it has 2,355 safe six-sets. The equality case remains open.

## Working frontier after c330b0d5f

The remote research branch was read back at `c330b0d5fa84f6452d05f8f264372ec775ac37ef`. At 08:17 NZDT the grade-eleven and unrooted positive-mark trace-soundness proofs had passed. `wide_marked_incidence_cut` independently constructs a correctly ordered cut containing all true marks even when other zero rows occur. `nine_direct_correct` identifies the fast and full nine-core incidence arrays. The nine-core blocks for atlas parents zero and one now pass by kernel reduction, including the 256 attachment masks on the edgeless parent. `few_marks_grade_nine_independent_high_width_le_ten` rules out an independent eleven highs with positive mark count at most two and global high grade at most nine.

Luna's `rank_eleven_degree_one_hub_leaf_row_profile` has passed in the all-nine, six-spoke, exact-six-hub case. Each degree-one hub contacts one hub, one four-spoke exception and one five-spoke exception. Its four-spoke terminal selects three hubs. Luna is testing whether exception degrees rule out a six-cycle on the hubs. The other Luna has checked `top_high_contact_rooted_joint_score` for the actual independent ten of high bare neighbours and is lifting the first cap rejections. Terra's `three_marks_seventeen_low_reservoir_upper_and_unowned` has passed in the independent worker build on the regular three-mark face. One real reservoir has size 17 through 23, with at least 17 lows having an omitted-high bare owner. At most six lows globally have no high bare neighbour. A double owner in a realized row sharpens the reservoir ceiling to 22. The worker froze all 21 source dependencies, products and logs for integration.

The lead is checking an analytic two-column argument. With eleven independent highs, the two remaining highs must be ordinarily independent. If a marked endpoint omits both, every selected-high bare contact is charged to one of the two omitted columns. Comparing their total contribution to their excess can cost at most four. The resulting endpoint budget appears inconsistent at each order 9 through 12. If both omitted highs are selected, all other selected highs have zero high contacts. The proposed lower bound on their grade sum is 21, or 22 with at most two marks. This would exclude width eleven at three marks and require two pure grade-eleven highs at smaller positive counts. These stronger statements are pending Lean checks.

At 08:28 NZDT the original-graph ten-cycle exclusion passed. `safe_five_independent_four_reservoir_card_le_seventeen` transfers the existing 48-edge floor to any 18 vertices of a K₄-free reservoir with independence at most four. Every ordinary neighbourhood in the reservoir is ambient-safe, so safe number at most five bounds that same 18-set by 45 edges. `AfterIsolation.rank_twelve_original_regular_split_seventeen` therefore leaves only C₄+C₆ on the ten unmarked highs and gives a 17-low reservoir with 41 or 42 edges. The independent source module and its original caller each reported only the standard three axioms. The analogous 33-edge floor on 13 vertices also checks `safe_five_independent_three_reservoir_card_le_twelve` and `safe_five_seventeen_all_degrees_four_or_five`. The latter makes every reservoir degree four or five. At rank ten `top_high_contact_all_mask_three_impossible` passed on the actual ten-set, eliminating the third rooted presentation. At rank twelve `three_marks_no_grade_ten_two_spokes` passed, leaving only three, four or five spokes at a three-mark grade-ten root.

At 08:33 NZDT both 17-low edge counts have candidate contradictions. Neither is accepted. Two nonadjacent vertices should have at least three distinct bare neighbours between them, since otherwise an independent four among the remaining thirteen yields an ambient-safe six. The 12-vertex nonneighbour floor of 26 edges implies that the degree-four vertices have no bare neighbour in the reservoir. In the 41-edge case, the three degree-four vertices then form a triangle and every other vertex belongs to exactly one ordinary triangle. If k counts triangles with exactly two degree-four vertices, the fourteen remaining vertices and the six ordinary edges from the three to the rest give k ≡ 1 modulo 3 and k ≤ 3. But the two outgoing edges at each degree-four vertex are used either in one triangle with two exterior vertices or in two separate triangles with another degree-four vertex. This excludes k = 1. The lead owns this proof.

At 42 edges the unique degree-four vertex has a four-cycle neighbourhood. Its twelve nonneighbours each belong to one ordinary triangle. The opposite ring vertices require at least six distinct incidences of bare ring-to-exterior edges, leaving at most two nonbare ring-to-exterior edges. A single mixed triangle uses one or two exterior vertices, inconsistent with partitioning the others into triangles. The exterior therefore partitions into four triangles with matchings between them. The exterior has 26 edges, so only 14 run between triangles. An unmatched vertex from one triangle permits an independent transversal through all four by choosing in the opposite triangle last. Adjoining the centre would give an independent five. Terra owns the formalisation of this case. The degree, triangle, parity and transversal implications must all pass in Lean before the regular three-mark face can be closed.

## Split reservoir and rooted cuts after c330b0d5

The next pinned-toolchain checkpoint includes 48 further project modules. The original graph callers `rank_ten_original_joint_root_cuts`, `rank_eleven_original_leaf_cuts` and `rank_twelve_original_split_reservoir_cuts` require K4-freeness, exactly thirteen highs, the safe-set cap of thirteen, and the indicated ordinary independence number on 67 vertices. They are consumed by `safe_fourteen_of_thirteen_high_remaining_split_reservoir_cuts` and `transversal_of_thirteen_high_remaining_split_reservoir_cuts`. Each consumer still requires separate contradictions for independence ten, eleven and twelve.

At ten, the additional original contact score excludes the all-mask-three presentation. Three of 352 rooted presentations have now been excluded. At eleven, a hub with one hub neighbour under the all-nine, six-spoke hypotheses yields an actual ordinary local ten-set with its old contacts, one selected five-spoke high and the specified exceptional contact. At twelve, on the three-mark face where the ten unmarked vertices all have nine bare neighbours and seven low spokes, their high graph must be a four-cycle and a six-cycle. The ten-cycle is excluded. The associated seventeen missed lows induce 41 or 42 ordinary edges, with independent sets of size at most four and safe sets of size at most five. The forty-one and forty-two edge contradictions are still being constructed. At three marks a grade-ten root must have three, four or five low spokes.

The pinned incremental Mod compilation passed all 1,051 named transitive reports. The independent module audit passed for all 17,159 constants in 1,334 modules changed since 5b657996, with only `propext`, `Classical.choice` and `Quot.sound`. The gzip files preserve both outputs. The exact reproduction commands were `round4-lead/recheck-mod.ps1`, `python -B .local/order67-thirteen-high/round4-lead/verify-aggregate.py split-reservoir` and `round4-lead/split-reservoir-module-audit.ps1` under the existing local research directory. The independent clean rebuild continues separately.

Generalisation 05 targets the entire independence-eleven branch from c330b0d5. Its 43 manifest entries were verified. The proposed rank-eleven elimination uses the actual 54 lows across independently chosen local terminals. The finite catalogue, grade-lowering rules, signed low-incidence bounds and correspondence of labelled rooted profiles require kernel verification. Luna's two live contexts are pursuing the all-nine/six-spoke and rooted (9,7) routes. Terra retains the 42-edge reservoir proof and is independently replaying Batch 5. The lead owns graph-level low incidence and the 41-edge route. No Batch 5 rank-eleven exclusion is claimed at this checkpoint.

## Generalisation 05 and the 17-vertex obstruction, 09:00 NZDT

The frozen split-reservoir checkpoint was pushed and independently read back at `e4e69722d233521320f2ea0e9493e86d1bf5c7d8`. Its two archived reports cover 1,051 named results and every one of 17,159 declarations in the changed 1,334 modules. The following results are subsequent local work.

At independence eleven, `RankElevenLowIncidence.actual_grade_nine_probe` was compiled on the pinned toolchain. It assumes a project counterexample context, ordinary independence eleven and a specified vertex of bare degree nine. It constructs an actual ordinary-local endpoint from its nine bare neighbours, of size 9, 10 or 11, and gives the exact effective floor, the excluded centre, both high-retention bounds and the retained-low bound. In particular the raw sum pays for the centre, the excess at each other omitted high, and the extra contacts of the actual retained lows beyond the free slots at those same highs. `actual_low_mask` and `retained_mask_contains_root` check ordinary independence, the five-contact cap, disjointness from the actual selected highs and incidence to the centre. All four declarations reported only the permitted axioms. The signed row and multi-root arithmetic passed separately. The inequality for all 54 physical lows is under compilation. A finite profile elimination also needs complete row and mask coverage and exact integer scores.

The two independent integer checks reproduced 130 profiles on 79 graphs, 6,571 probe rows and 60,507 mask choices. At graph 101, exact grade mask 8191, the numbers are 379 and 378. Terra reproduced all 1,249 rooted profiles, their isomorphisms to 119 refuted targets, and the full 20,797,002-entry catalogue digest. The remaining full replay stages are running. WSL was unavailable on this host; Terra compiled the same sources with GNU 15.2 and reproduced the three-program rooted pipeline with native binary pipes. These replay checks do not discharge a Lean graph premise. The existing checked `RankTenJoint.admissible_minimum_degree_extension` and `triangle_free_atlas_coverage_step_of_minimum_degree` already supply the general minimum-degree insertion arguments. Completeness of the actual tables through order thirteen and preservation of each candidate-grade update are still needed for the full catalogue route.

Luna's `rank_eleven_exact_six_hub_cycle_impossible` compiled in isolation with a direct transitive audit. It requires every high to have grade nine and at most six low spokes, exactly six hubs, two bare hub contacts at each hub, and an independence cap of three on the hubs. It excludes the hub six-cycle. Luna retains that source and is working on existence of a leaf and the 216-array completion check. The second Luna context retains the rank-ten contact certificates and is developing the actual (9,7) root projection. At rank twelve the lead checked `safe_five_seventeen_model_of_reservoir`, the lower bound of three on a nonadjacent pair's union of bare neighbours, and `SafeFiveSeventeen.degree_four_has_no_bare_edges`. Under 42 edges, `SafeFiveSeventeen.forty_two_degree_four_ring` produces an actual labelled four-cycle about the unique degree-four vertex, precisely 26 exterior edges, and eight crossing edges. Both 17-vertex edge cases still have pending proofs. Another checked consequence, `AfterIsolation.positive_wide_pair_in_every_marked_terminal`, forces the omitted pair of an independent eleven-high support into each marked terminal under the known original row profile.

At 09:10 NZDT the Batch 5 graph transfer passed. `RankElevenLowIncidence.original_weighted_low_budget` takes K4-freeness on 67 vertices, exactly thirteen highs, the safe-set cap, ordinary independence eleven, and maximum high grade at most nine. For every weight record satisfying its finite mask and feasible-row tests, it bounds the signed lower score by 54 times the per-low cap. The root chooses its own ordinary-local probe and a physical low can be retained by multiple roots. `original_strict_low_certificate_impossible` consumes the strict inequality. Both reported only the permitted axioms. On the supplied graph 101, full grade-nine mask 8191, `RankElevenLowWord.graph101_scores` checked the 379-versus-378 arithmetic and the supplied row costs in the kernel. Exhaustive feasible-row coverage, the mask cap and graph-to-word transport are separate obligations.

At rank twelve, `AfterIsolation.original_few_marks_eleven_highs_omit_two_pure_elevens` passed. With one or two marks and eleven ordinarily independent highs, the two omitted highs are ordinarily independent, both pure, and both have ordinary and bare degree eleven. Under the 41-edge reservoir hypotheses the degree-four triangle, uniqueness of the exterior triangles and closure of the exterior vertices with zero low-degree neighbours have all passed Lean. Terra's finite coherent-triple divisibility lemma is checked. The final parity and 42-edge exterior proofs remain in progress.

Batch 6 was read after it arrived. Its direct private-fibre bound applies to the same missed-low set in the checked split theorem: the independence cap and the safe cap are both over subsets of that set in the original graph. The lead is compiling the general bound and its original caller. The existing two edge-case proofs continue independently. The independent vertex-set verifier reproduced all 134 proposed profiles, 159 leaves, 25 splits, 50,537 rows and 108,586 masks. The zero-mark shortlist check rejected 271 of 288 on round two and the other 17 on round three. These figures do not establish the original rank-twelve exclusion. Of the eleven positive-mark profiles requiring splits, ten have one unmarked high of grade eight and need separate treatment even if the regular three-mark case is closed.

### Original regular three-mark exclusion, 09:25 NZDT, 13 December

On the worktree based on `e4e69722`, `Reservoir.pool_bound` now proves on any `Fin n` that a K₄-free graph and a vertex set D with independent subsets of size at most a and ambient-safe subsets of size at most a+1 satisfy 2|D| ≤ a²+4a+1. The two caps quantify over subsets of the same D. A maximum independent set in D has private fibres of size at most two. When its size is a, both members of a double fibre have no bare contact into the independent set. Any two such vertices from the private fibres must be adjacent, so K₄-freeness permits at most one double fibre.

`Reservoir.no_regular_marks_from_split` applies that bound to the actual D from `AfterIsolation.rank_twelve_original_regular_split_seventeen`. Its graph hypotheses are K₄-freeness on 67 vertices, exactly thirteen highs, all safe sets of size at most thirteen, ordinary independence twelve, exactly three eight-spoke highs, and every other high of bare degree nine with seven low bare spokes. The earlier theorem forces |D|=17, whereas the new inequality gives 34≤33. The older shared-reservoir input is also closed by `Reservoir.no_shared_seventeen` and `Reservoir.no_regular_three_marks`. Direct pinned-toolchain builds of both files passed. All four named transitive reports contain only propext, Classical.choice and Quot.sound. The combined cutoff consumer and the separate clean source rebuild were still running at this entry. Ten proposed split profiles with one unmarked grade-eight high remain outside this exclusion.

Two further positive-mark restrictions passed. `rank_twelve_original_three_marks_high_width_le_ten` rules out eleven ordinarily independent highs under the original three-mark hypotheses. `RankTwelveSupport.three_marks_no_grade_ten_three_spokes` excludes a grade-ten high with three low spokes under the checked after-isolation conclusions, leaving four or five. The independent 41-edge investigation now proves `SafeFiveSeventeen.forty_one_cannot_have_one_double`. Terra retains the finite triple partition and the independent 42-edge proof. Luna's two contexts retain the six-hub proof and rooted (9,7) projection. The graph-101 benchmark's first three 128-mask blocks passed Lean. The full 8,192-mask coverage and its original-graph transport remain outstanding.

### Integrated private-pool and signed low-incidence cuts

This checkpoint adds 57 project modules to `e4e69722d233521320f2ea0e9493e86d1bf5c7d8`. The original-graph declarations `rank_eleven_original_physical_low_cuts` and `rank_twelve_original_private_pool_cuts` both compiled. They assume K₄-freeness on 67 vertices, thirteen highs, a safe-set cap of thirteen, and the indicated independence number. The rank-eleven caller consumes the signed budget on the 54 physical lows, the ordinary-local grade-ten bound of five pure grade-nine neighbours, and Luna’s exact-six-hub cycle exclusion. The rank-twelve caller consumes the regular three-mark contradiction, the width bound of ten at three marks, and the new four-or-five-spoke restriction on every grade-ten high at three marks. With one or two marks, any independent eleven highs omit an independent pair of pure highs of bare and ordinary degree eleven.

The safe-fourteen and transversal consumers are `safe_fourteen_of_thirteen_high_remaining_private_pool_cuts` and `transversal_of_thirteen_high_remaining_private_pool_cuts`. Both retain exactly three universal contradiction premises for ranks ten, eleven, and twelve. Each passed the pinned incremental build and its direct transitive axiom report. The aggregate `Mod.lean` reported 1,146 of 1,146 named declarations. The module audit visited all 18,429 constants across 1,391 changed project modules since `5b657996285b5811cb51332d53d73f34ed164f16`, including private and generated declarations. Only `propext`, `Classical.choice`, and `Quot.sound` occurred. Both full logs are in the tracked compressed audit files.

Build invocations were `generalisation06-lead/compile.ps1 -Modules …` for the two original callers and their consumers, `round4-lead/recheck-mod.ps1` for the aggregate, `python -B round4-lead/verify-aggregate.py private-pool`, and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/private-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/all-constants`. Script paths in the first three commands are relative to `.local/order67-thirteen-high`. The source-only dependency rebuild has a separate output tree. No clean completion or unconditional cutoff is claimed in this checkpoint.

### Local continuation after 42a0dad84, 09:45 NZDT

The remote research branch was read back at `42a0dad84eaba12a79a4f0b4ff108ea78449cfc9`. The published aggregate and all-constants reports are incremental. A separate fresh build of the general private-pool theorem, including the pinned OMAReductions sources, is running in an empty output tree. The full source build is advancing through the rank-twelve eleven-A dependencies.

The independent 41-edge route has now reached `SafeFiveSeventeen.no_forty_one_edges`. Its hypotheses are the actual seventeen-vertex reservoir model and 41 ordinary edges. The six exterior contacts give |Z|=8+|K| and |K|≤3. Coherent triples partition Z, forcing |K|=1, which the ordinary triangle constraints exclude. Terra has separately checked partition into four triple fibres on twelve vertices for the 42-edge route. Both results have transitive reports within the allowed axioms.

Luna's `rooted_nine_seven_crossing_projection` passed under the actual ManyHigh context, thirteen highs, independence eleven, maximum high grade nine, seven-spoke cap and a (9,7) root. It returns the original local eleven-set, six selected grade-nine highs, retained old high neighbours, five retained lows, seven root contacts, the other omitted high columns bounded by two, and an explicit sorted six-by-seven incidence representation of the same graph. The 122-array caller is in progress. The other Luna context is checking the 216-array six-hub leaf route in smaller groups. Terra's Batch 5 native first scan reproduced 7,537 survivors out of 20,797,002 graphs; the independent second scan continues.

At independence twelve `AfterIsolation.original_three_marks_max_nine_nine_seven_pure` proves purity of every (9,7) high with three marks and maximum grade nine, including mixed grades on the other unmarked highs. `AfterIsolation.three_marks_max_nine_nine_seven_endpoint` forces a local twelve-set of width eight containing all marks, both old high neighbours and four retained low neighbours; the total low excess plus spoke deficit is at most one. Under two bare high neighbours at every unmarked vertex, `AfterIsolation.three_marks_two_regular_nine_seven_root_incidence` charges at most one off-root retained-low contact or unit of low excess. The new general transfer `RankTwelveMask.actual_root_row` handles both ordinary starting rows and starts enlarged by low neighbours, using the actual number of ordinary enlargements and floors 52, 63, 74 and 84. `RankTwelveMask.common_support_low_excess` and `physical_probe_budget` include the ambient low masks and the separate charges for contacts beyond free slots. Each of these declarations passed in isolation. The numerical experiment adding domination of pure eight-high supports to the unsplit positive LP still had zero strict margin on all ten exceptional grade-eight assignments. This records a stalled relaxation and supplies no formal exclusion.
### Local continuation after 42a0dad84, 10:00 NZDT

The generic `Reservoir.pool_bound` passed a fresh compilation of its eight project and reduction source modules with the pinned compiler. The full cutoff dependency rebuild is still running. The independent 41-edge exclusion and the regular three-mark graph exclusion now both have direct kernel checks. At rank twelve `rank_twelve_original_mixed_nine_seven_cuts` recovers purity and the width-eight local twelve-set from the actual graph. With two bare high neighbours at every unmarked high, each (9,7) root has at least three private lows. `Reservoir.large_high_support_low_domination` requires at least 38, 43, 48 and 51 ordinary low neighbours of independent high sets of sizes 8, 9, 10 and 11 respectively. The assumptions are K₄-freeness, thirteen highs, the safe cap of thirteen and independence at most twelve. The stronger mixed-cut consumers are compiling separately.

Luna has verified the first four of the 216 six-hub leaf arrays under the exact finite test. The next group exceeded available memory under concurrent compilation. The verified group and source remain available for smaller resumable groups. The other Luna context is checking the literal bit masks and row and column bounds of the rank-eleven (9,7) probe. Terra is pursuing the 42-edge endpoint and independently rechecking the numerical catalogue. Eleven of the 64 graph-101 row/mask blocks have compiled. Their coverage and the label-to-physical-score transfer are open. Rank-ten maximum grades nine and ten, rank-eleven mixed or surviving six-hub cases, and rank-twelve zero or surviving positive-mark profiles remain.

### Local continuation at 10:13 NZDT

Terra proved `SafeFiveSeventeen.forty_two_edges_impossible` from the actual seventeen-vertex model and exactly 42 edges, with only the three allowed axioms. With the earlier 41-edge exclusion this supplies a second proof route for the regular three-mark face. The canonical imports and the independent original-graph consumer are being rebuilt. The short original private-pool caller for this face is already published and independently audited.

Luna's `rooted_nine_seven_array_profile` now produces the actual two selected neighbours of the specified (9,7) root, row sizes at most two at the remaining six omitted vertices, and column sizes from two to four at all six selected vertices. `normalize_rooted_row_profile` sends those two neighbours to positions zero and one and transports every column count. Both passed. The exact 122-array coverage is open. In the separate 216-array computation, rows zero through five have passed. `RankElevenLastShape.centre_local_and_three_nines` proves locality of the bare ten, total selected high grade at least 51 and at least three grade-nine neighbours if its six high neighbours have grade at most nine and each other outside high meets at least two of them ordinarily.

The Batch 5 label transfer now checks `original_row_allowed`, `physical_mask_word`, `original_low_score` and `original_lower_score`. While proving the final payment implication, Lean exposed signed subtraction in the old definition of `costValid`: a row entry with three selected high contacts contributed minus one free slot. Its physical free-slot count is zero. The working correction annotates the weighted free-slot sum as a natural number before subtracting it from the signed credit. All 64 graph-101 rows survive the corrected integer check, with twelve previously overstated credit bounds. The corrected Lean checker and `graph101_scores` have also recompiled in an isolated output tree. Full row/mask coverage and the original graph-101 exclusion are still pending. The current type-correct physical budget on the 54 lows is independent of this correction.

### Integrated mixed-profile and labelled crossing reductions

Based on `42a0dad84eaba12a79a4f0b4ff108ea78449cfc9`, this checkpoint adds 27 checked project modules. The original callers `rank_eleven_original_labeled_low_cuts` and `rank_twelve_original_mixed_pool_cuts` assume the original K₄-free order-67 graph, exactly thirteen highs, every safe set of size at most thirteen, and independence eleven or twelve respectively. The rank-eleven caller obtains the seven-spoke cap from the counterexample and consumes the six-by-seven crossing projection at every (9,7) root under maximum grade nine. The rank-twelve caller consumes the ordinary low domination bounds and the three-mark purity, local support, and private-low constraints. The latter three-private-low bound assumes two bare high neighbours per unmarked high. Neither caller assumes a classified high graph.

The consuming statements are `safe_fourteen_of_thirteen_high_remaining_mixed_pool_cuts` and `transversal_of_thirteen_high_remaining_mixed_pool_cuts`. They still require one universal contradiction each for independence ten, eleven and twelve. The incremental aggregate passed 1,188 direct transitive reports and the all-constants check passed 18,891 constants in all 1,418 project modules changed since `5b657996285b5811cb51332d53d73f34ed164f16`. Only `propext`, `Classical.choice` and `Quot.sound` occur. The compressed reports alongside this checkpoint are the complete audit outputs. The eight-source clean private-pool proof is separate. The full cutoff dependency rebuild remains in progress.

Commands were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py mixed-pool`, and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/mixed-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/mixed-all-constants`. The first two script paths are relative to `.local/order67-thirteen-high`.

### Local continuation after 58ea0a839, 10:28 NZDT

The remote was read back at `58ea0a839dacb8573f3fe6ffb138b2867684c642`. In the isolated corrected-checker tree, all six sources passed, including `word_row_payments`, `graph101_scores` and `graph101_distinct_costs`. The natural free-slot change affects twelve row bounds and all sixty-four meet their required credit. The three independent kernel reports are in `.local/order67-thirteen-high/generalisation06-lead/natural-slot`. The physical-mask degree, singleton, marked-pair and retained compatibility statements passed, as did `physical_envelope_budget`, which subtracts the selected-high contribution to the centre's excess before charging retained lows. At independence eleven `spoke_forces_nine_nonneighbour` now forces a grade-nine high away from a grade-ten centre when the initial grade-nine spoke has three high neighbours including the centre and all other highs have grade at most nine. The rank-eleven Luna context has this caller and is pursuing propagation to the six pure spokes.

For the one-mark twelve-high two-regular case, the following direct graph argument is being formalised. An independent set contains at most six unmarked highs, by counting its edges in the two-regular graph. For a grade-nine root the local orders nine, ten and twelve miss their floors. At order eleven the six selected highs must all be unmarked and grade nine, and both old high neighbours survive. Equality of the crossing count gives two selected neighbours at every omitted unmarked vertex. The endpoint has at least five retained lows and zero extra contact budget, so each of those lows is exclusive to the root among the unmarked highs. Applying the same terminal statement to each selected grade-nine neighbour propagates grade nine to the entire unmarked graph, including disconnected components. Twelve roots then require sixty distinct lows, above fifty-four. At two marks the unmarked independent set has size at most five, which prevents even the order-eleven equality. Terra reviewed the counting argument. The sources are `Order67ThirteenHighTwelveRegularSupportCount`, `Order67ThirteenHighTwelveFewRegularEndpoint`, and `Order67ThirteenHighTwelveFewRegularExcluded`. The proposed exclusion requires the original caller to compile. It would exclude all four one-mark records in the supplied numerical shortlist; coverage of that shortlist by every actual one-mark graph remains a separate obligation.

### Integrated positive-mark width and corrected signed certificate

This checkpoint adds 109 project modules to `58ea0a839dacb8573f3fe6ffb138b2867684c642` and corrects the numerical free-slot term in `RankElevenLowWord.costValid`. Free slots are computed in the natural numbers and their weighted sum is converted to an integer before subtraction from credit. All 64 sparse rows in the graph-101 certificate passed this stronger test. Twelve row bounds changed. Its kernel proof of score 379 against 378 and its sparse-list distinctness proof both passed.

`rank_eleven_original_checked_word_cuts` consumes the actual low masks and the corrected sparse row payments on the graph of the thirteen highs. Its numeric certificate must label that bare graph and its actual grade-nine vertices, bound every relevant physical mask and cover every feasible root row. Each root retains its own original probe. `rank_twelve_original_positive_width_cuts` consumes `rank_twelve_original_positive_high_width_le_ten`: under at least one eight-spoke mark, every ordinary independent set meets the highs in at most ten vertices. No grade ceiling or candidate high shape is supplied to this original caller. For one or two marks the two omitted columns both have at least seven high neighbours. The complete table for these columns covers thirty edgeless-core presentations at one mark and fourteen at two marks, and rejects the adjacent-core possibilities. The published three-mark bound completes the positive range.

The actual consumers `safe_fourteen_of_thirteen_high_remaining_positive_width_cuts` and `transversal_of_thirteen_high_remaining_positive_width_cuts` require contradictions at independence ten, eleven and twelve. The pinned incremental aggregate passed 1,321 named reports. The all-constants audit checked 19,439 declarations in all 1,527 changed project modules since `5b657996285b5811cb51332d53d73f34ed164f16`, with only `propext`, `Classical.choice` and `Quot.sound`. The compressed logs contain the full outputs. Commands were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py positive-width`, and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/width-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/width-all-constants`. The first two scripts are relative to `.local/order67-thirteen-high`.

The same reduction consumes `RankElevenLowWord.rank_eleven_original_all_nine_graph101_impossible`. At independence eleven, if each high has grade nine, its actual bare graph on the thirteen highs cannot admit the specified graph-101 labelling. All 8,192 label words passed the kernel row-coverage and mask checks. The corrected sparse-payment theorem and numerical score also passed a separate seven-project-source build in an initially empty output directory.

At one or two marks, `AfterIsolation.rank_twelve_original_few_marks_not_two_regular` forces an unmarked high with a number of bare high neighbours different from two. If all unmarked highs had two, a grade-nine probe would force twelve unmarked roots and at least five mutually private lows at each root. Their sixty distinct lows exceed the available fifty-four. This excludes the four supplied one-mark two-regular records on the original graph; the general one-mark case still requires certified coverage or an independent argument.

`RankTwelveSupport.rank_twelve_original_grade_eleven_spoke_gap` applies to any grade-eleven vertex under the original rank-twelve counterexample hypotheses. The number of marks is one or two. The vertex is pure and has ordinary degree eleven, and its number of low spokes is strictly greater than the number of marks and at most four.

### Integrated mixed-grade certificates and three-mark exclusions

This release adds 124 checked project modules to `e31bf3cb1e6e55cdda6c5a6ccb49cc467328afd7`. `rank_eleven_original_proof_catalogue_cuts` excludes sixteen exact graph and grade assignments with their physical low masks, plus the separate graph-43 mixed assignment and the published all-nine graph-101 assignment. The ten fixed grade-nine labels of shape 65 suffice regardless of the first three grades under the grade-nine ceiling. The rank-ten caller also bounds combined bare contacts from ten high neighbours of a root to the two other highs by sixteen, through weight five in the actual rooted joint scores. The rank-ten declaration is `RankTenJoint.rank_ten_original_ten_neighbours_omitted_contacts_le_sixteen`. The rank-eleven shape theorem is `RankElevenLowWord.rank_eleven_original_graph65_mixed_impossible`. Universal coverage of the native rank-eleven shortlist remains open.

At rank twelve `rank_twelve_original_proof_catalogue_cuts` obtains the physical nine-core atlas presentation at every positive mark count. With three marks it forces an unmarked high with at least six low spokes and at most three bare high neighbours. If every unmarked high has two bare high neighbours, all highs have grade eight or nine and some unmarked high has type (8,6). Under a grade-nine ceiling and a six-spoke ceiling off the marks, the case in which every grade-nine high has six spokes is impossible. The individual original callers are `HighCut.rank_twelve_original_positive_nine_core`, `AfterIsolation.rank_twelve_original_three_marks_small_unmarked_degree`, `AfterIsolation.rank_twelve_original_two_regular_grades_eight_nine` and `AfterIsolation.rank_twelve_original_three_marks_six_spokes_impossible`.

The marked probe in the last case forces five private lows for each mark. The remaining three spokes cannot serve the actual selected highs in either possible probe at a grade-nine root. The three-mark minimum-degree argument also treats grade ten. Five or fewer spokes at every unmarked high would force an impossible grade-ten terminal, after which probing any mark under the grade-nine ceiling gives a contradiction. Both proofs operate on the same thirteen highs throughout.

The safe-set and transversal consumers are `safe_fourteen_of_thirteen_high_remaining_proof_catalogue_cuts` and `transversal_of_thirteen_high_remaining_proof_catalogue_cuts`. Each still takes one original-graph contradiction hypothesis at each of ranks ten, eleven and twelve. The pinned incremental aggregate passed 1,474 named transitive reports. The full changed-module audit checked 29,104 declarations in 1,651 modules since `5b657996285b5811cb51332d53d73f34ed164f16`, with only `propext`, `Classical.choice` and `Quot.sound`. The two compressed audit files contain the full output. Commands were `round4-lead/recheck-mod.ps1`, `python -B round4-lead/verify-aggregate.py proof-catalogue`, and `python -B Order67ThirteenHighRound4ModuleAudit.py --include .local/order67-thirteen-high/generalisation06-lead/catalogue-modules.txt --output-dir .local/order67-thirteen-high/generalisation06-lead/catalogue-all-constants`. The first two paths are relative to `.local/order67-thirteen-high`.
