# Reviewed sources and join rules

This snapshot is based on `17190a5734f3d2243a466d12a67929f388c43ec3` on the fork's research branch. [Inputs.sha256](Inputs.sha256) pins inputs including all five source directories and the reconciliation. [Outputs.sha256](Outputs.sha256) pins the eleven result files. The [comparison ledger](../Dependencies.md) applies to the historical inputs. That frozen snapshot deliberately has no accepted round-five streams. The importer here replaces its pending inventory for this version alone.

| Stream | Revisions in order | Transfer and independent check |
|---|---|---|
| Baseline | `96ac27ea986b23e75eeb0a1afb66978af37bc26c`, `a8771a7acce99e79ac9a86644ead35d28e379d36` | [Reconciliation](../README.md), [fixed-X layers](../Wide.md), [paired assignments](../Signed.md) |
| 1 | `d2213e117e1298cd1cc52160a3097e5f490f2f05`, `f514a2ff7ab18fec4cc0890a576d5fc1e8fa1927` | [Original, path and greedy audit](A1.md). [A1.py](A1.py) checks all 92 remaining original IDs and the greedy deletion bounds. |
| 2 | `6e32efd4adb9d028bf843a23527b46c7dc388856`, `30b028ddf5c6c2b071335c4d31674e16b978a89a`, `17190a5734f3d2243a466d12a67929f388c43ec3` | [Restoration audit](A2.md). [A2.py](A2.py) checks the [14 replacement prices](../../../by_high/H34/CollisionFree.md) for H = 34 and reconstructs the 35-high placements in reverse enumeration order. |
| 3 | `0c8d3498e20f059bcc1e5f05986b1e0ebb9a6060`, `97b94a3cf721b8a4204490accd63d79a10685511` | [One to eight inactive lows](A3.md). [A3.py](A3.py) checks independent Hall intersections, link prescriptions and all support rows. |
| 4 | `9a2465aff04ac32228340ddceea796bad216accf` | [Order 26](A4.md). [A4.py](A4.py) independently checks links, prices, the extra position and spanning. |
| 5 | `72c35a329a102fbc4c3d698abd3c0019fcaa25df` | [Shared pure neighbours](A5.md). [A5.py](A5.py) evaluates the integer prices at every covered refinement. |

All five streams have been incorporated. The original 34-high extension also uses the [embedded ceiling](../../../critical_transfer/round3/README.md) at `cd64c057e23318c2c8f2a463bd1a910a46d6cfbb` and the [three-bare search](../../../hall/edge110/round4/three_bare/README.md) at `da75556890b7bf1933168f7baf8892a980356746`. [Original.md](Original.md) details the added transfer hypotheses. Older graph and computer-assisted dependencies remain as linked in the audit notes. No timeout, optimiser status or missing external result contributes a cut. No new 109-edge search enters the calculation. Every H = 42 record and bit is checked unchanged.

## Reduced data

In [Decisions.csv.gz](Decisions.csv.gz) the first six fields are (H,a,E,D,e,j), followed by the reconciled retained mask, one mask per rule, the intersection before finer tests, the final mask and references. All masks are decimal, with **bit X** denoting X. Each test mask refers to the same input. Any absent key in a partial rule is unchanged. The field `certificates` gives applicable references prefixed by the rule and separated by a vertical bar. Duplicated reasons have no extra effect. Read the following files relative to the indicated source directory.

* A1 uses [GreedyCuts](../../../simultaneous_selection/round5/GreedyCuts.csv), which includes the initial RecordCuts. A1+A4 uses [Greedy26](../../../simultaneous_selection/round5/Greedy26.csv) only in conjunction with both verified streams. The standalone count for that table measures its overlap. It is not a result independent of Agent 4.
* A2 uses [Records](../../../inactive_recurrence/round5/Records.csv) at 34 and 35. A3 uses [Intake](../../../hall/edge110/round5/one_inactive/Intake.csv) on a = 25. A4 matches [Records](../../../critical_transfer/round5/Records.csv) with all 6,480 keys and their old extrema and near bits before using the structural rule. At order 26 require E ≥ 20 and j = 1 at every X. A5 uses [Intake](../../../active_contacts/round5/Intake.csv) with the full input masks.
* [Integrate.py](Integrate.py) checks uniqueness, inclusion and scopes. [Cross.py](Cross.py) reconstructs the coarse projection using sets. [Effects.csv](Effects.csv) reports standalone, incremental and cumulative losses. Overlap counts only records or bits lost on both sides. Complementary losses count records with nonempty marginal masks and empty intersection. For example (35,32,46,48,46,2) permits 81–84. A2 keeps 81 and 82 while A5 keeps 83 and 84. There are nine such complementary records at that step. Project states and groups again after each intersection.

## Why 573 further record/X pairs disappear

A graph supplies the same placement to each test. In [Refinements.csv.gz](Refinements.csv.gz) append the marked cut c, active deficit u, mixed count m, inactive marked sum S, mixed marked counts f,g,h at degrees five through seven and edge counts AI, AM, II, IM, MM to the six-field key. The edge counts use the active, inactive and mixed classes in that order. The identities include

    c = D−e−u = AI+AM
    m = f+g+h
    S = AI+2II+IM
    5f+6g+7h = AM+2MM+IM.

Two different row types are distinguished by S.

* For S ≥ 0, [Refine.py](Refine.py) enumerates the entire surviving A2 placement table at H = 35. The input mask is the repriced assignment mask. An absent placement cannot pass the exhaustive A2 test here. [A2.py](A2.py) independently reproduces all 11,459 entries with 54,402 bits and all 4,361 projected (key,c,m) entries.
* S = −1 and the remaining placement fields −1 denote a query fixed only through c,u,m, with input equal to the baseline mask. These rows cover the complete small-cut domain of A5. The historical fixed-X results OR back to the input for every one of the 16,059 keys. No such restriction is inferred on keys outside this domain.

For each assignment and each input bit, rerun [the joint integer test](../../JointProof.md) and [the fixed-X search](../Wide.py). Set the active slack mask to its intersection with the bit at u and force m. For full placements force S,f,g,h and AI before dominance. The old mixed-to-low incidence upper endpoint must admit the actual AM+IM with the correct parity. Substitute this actual number, still enforcing the lower bound and the mixed rank tests. In particular no favourable placement with larger incidence can replace it. The rest of the mixed tuple is determined. Both caches depending on those restrictions are cleared between queries. Other historical optimisations remain valid because the new tests have no further dependence on the dominated variables, including the inactive defect at fixed parity. [Alternate.py](Alternate.py) instead reconstructs the mixed incidence conditions directly with a minimum surcharge over all assignment counts and supplies one exact population to the original cache. For partial placements it uses the original mixed enumerator. Both checkers agree on every fixed mask.

The last column is the result after the shared contact price at this same c,m,u. Outside its price domain only the universal stopping condition can apply. The three final rows of Effects have the following meanings.

1. **placements35** requires a full A2 placement passing the historical integer test. It costs 35 further records and 145 bits.
2. **contacts** requires a common small-cut choice passing the historical test and A5. It costs 22 further records and 357 bits.
3. **common35** requires both tests on the same full placement. It costs 10 further records and 71 bits.

As a check, (35,32,18,35,24,1) retains 89–92 before step 3. Its full placements compatible with the historical test all have one mixed high, with c in {5,6,7}. The contact test on historical choices permits only two mixed highs, with c in {9,10,11}. No choice passes both. The 59,718 query rows, including rejected rows, retain the evidence needed to inspect these decisions. The complementary checker recomputes the final retained masks directly from the coarse masks and these assignments.

## Paired routes

[Routes.py](Routes.py) checks the original transport ID, parent ID, support ID, edited incidences, common retained marked graph parameters and both completed keys against [RouteInput](../../round3/v3/RouteInput.csv.gz) and [Pairs5](../../../simultaneous_selection/round5/Pairs5.csv.gz). The [historical signed rebuild](../Signed.py) is instrumented at each successful pair calculation. If that assignment supplies masks L, R and sum mask S, the possible partners of x in L are the bits of R intersected with S shifted down by x. Only now union over common assignments. Thus the original defect, original internal bare count, support entry and sum condition cannot be chosen separately for the two signs. On this dataset the resulting 58,318,087 pairs happen to match the number from imposing the sum mask on the marginal product. The check does not assume equality.

At each sign use m = n−(67−H−a) with the actual c, retained support size n and that sign's own H and D. Join full A2 placements and A5 prices at the same completed key and c,m. Their residuals are necessary restrictions. Correlations with unrecorded degrees and the positions of the inactive vertices are relaxed. Check the A5 standalone marginal changes against [LiveSigned](../../../active_contacts/round5/LiveSigned.csv.gz) separately before using the finer restrictions. For the intermediate A1 joint test read the compatible reverse mask at each X from [Relations](../../../simultaneous_selection/round5/Relations.csv.gz) and verify containment in the common assignment relation before intersecting.

[SignedEffects.csv](SignedEffects.csv) starts with A2, A3, A4, A5 to expose effects otherwise hidden by A1. Only A4 removes whole routes among those four. A5 loses 599,923 pairs by itself, including 329,260 already lost. A2 removes 77 pairs, all on positive cuts. A1 independently removes every original-33 parent. [Routes.csv.gz](Routes.csv.gz) gives the exact first parent reason from [the alternative proof](A1.md). [Signed.csv](Signed.csv) also shows the separate A1 joint refinement, the external intersection and the path-first stages. These are overlapping comparisons. A failed origin is never used to delete an unrelated reduced record.

## Proof boundary

All five deductions and the new joint and original transfers are conditional mathematical and integer-enumeration results. Historical restoration classifications, comparison bounds, reduction and pricing-column hypotheses are imported as documented. The five older [Lean arithmetic lemmas](../Transfer.lean) retain their limited scope. There is no new Lean certification of these graph results, enumerations or joins. Realisability of the survivors remains open. For a later branch tip verify the pinned inputs, inspect changes to each of the five directories and review any additional proof before refreshing the projection. The checksums validate the frozen inputs and results, without approving a subsequent change.
